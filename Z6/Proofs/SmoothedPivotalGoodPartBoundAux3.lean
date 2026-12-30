module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# The cut Russo integral by Cauchy–Schwarz

`∫_(v ∈ K_u^U, pv ≤ cH) √(|K|/ζ) pv ≤ cH/√ζ · √(τ^U(u,v) h(v-u))`, with `h` the volume-marked
two-point function, by Cauchy–Schwarz and restoration `K_u^U ⊆ K_u`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary426

lemma measurable_clusterOff' (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => clusterOff U ω x := by
  by_cases hx : x ∈ U
  · have heq : (fun ω : Bond → Bool => clusterOff U ω x) = fun _ => ∅ := by
      funext ω
      exact clusterOff_of_mem hx ω
    rw [heq]
    exact measurable_const
  · have heq : (fun ω : Bond → Bool => clusterOff U ω x) =
        fun ω => cluster (closeAt U ω) x := by
      funext ω
      exact clusterOff_of_notMem hx ω
    rw [heq]
    exact measurable_clusterOff U x

/-- Translation: `𝔼[|K_u| 1(v ∈ K_u)] = h(v - u)`. -/
lemma marked_translate (L : ℕ) (β : ℝ≥0) (u v : Fin 6 → ℤ) :
    ∫⁻ ω in {ω | v ∈ cluster ω u}, ((cluster ω u).encard : ℝ≥0∞) ∂percolationMeasure L β =
      volumeMarkedTwoPoint L β (v - u) := by
  classical
  have hi (y z : Fin 6 → ℤ) : ∫⁻ ω in {ω | y ∈ cluster ω z}, ((cluster ω z).encard : ℝ≥0∞)
      ∂percolationMeasure L β =
      ∫⁻ ω, (if y ∈ cluster ω z then ((cluster ω z).encard : ℝ≥0∞) else 0)
        ∂percolationMeasure L β := by
    have hm : MeasurableSet {ω : Bond → Bool | y ∈ cluster ω z} :=
      Bridge.measurable_cluster z (measurableSet_mem y)
    rw [← lintegral_indicator hm]
    rfl
  have h := lintegral_cluster_add L β 0 u
    (fun A => if v ∈ A then (A.encard : ℝ≥0∞) else 0)
  rw [zero_add] at h
  rw [hi, volumeMarkedTwoPoint, hi (v - u) 0, h]
  apply lintegral_congr
  intro ω
  have hm : v ∈ (· + u) '' cluster ω 0 ↔ v - u ∈ cluster ω 0 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨v - u, hz, by simp⟩
  simp only [hm, (add_left_injective u).encard_image]

lemma sq_le_ofReal {I : ℝ≥0∞} {X : ℝ} (h : I ^ 2 ≤ ENNReal.ofReal X) :
    I ≤ ENNReal.ofReal (Real.sqrt X) := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · exfalso
    simp at h
  · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ I = ENNReal.ofReal r :=
      ⟨I.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hI).symm⟩
    rw [← ENNReal.ofReal_pow hr] at h
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hX : 0 ≤ X
    · exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff hX).1 h)
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 hX).le] at h
      have : ENNReal.ofReal (r ^ 2) = 0 := le_antisymm h zero_le
      rw [ENNReal.ofReal_eq_zero] at this
      have hr0 : r = 0 := by nlinarith [sq_nonneg r]
      rw [hr0, Real.sqrt_eq_zero_of_nonpos (not_le.1 hX).le]

/-- The cut Russo integral, by Cauchy–Schwarz and restoration. -/
theorem good_integral_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) {ζ cH : ℝ} (hζ : 0 < ζ) (hcH : 0 ≤ cH)
    (pv : (Bond → Bool) → ℝ) (hpv : Measurable pv) :
    ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ pv ω ≤ cH},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal / ζ) * pv ω)
          ∂percolationMeasure L β ≤
      ENNReal.ofReal (cH / Real.sqrt ζ * Real.sqrt ((twoPointOff L β U u v).toReal *
        (volumeMarkedTwoPoint L β (v - u)).toReal)) := by
  classical
  set μ := percolationMeasure L β with hμ
  set A : Set (Bond → Bool) := {ω | v ∈ clusterOff U ω u} with hAdef
  have hA : MeasurableSet A := (measurable_clusterOff' U u) (measurableSet_mem v)
  have hk : Measurable fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (measurable_clusterOff' U u)
  have hkr : Measurable fun ω => ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal)) :=
    ENNReal.measurable_ofReal.comp (hk.ennreal_toReal.sqrt)
  set S : Set (Bond → Bool) := {ω | v ∈ clusterOff U ω u ∧ pv ω ≤ cH} with hSdef
  have hS : MeasurableSet S := hA.inter (measurableSet_le hpv measurable_const)
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.2 hζ
  -- step 1: pointwise bound
  have h1 : ∫⁻ ω in S, ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal / ζ)
        * pv ω) ∂μ ≤
      ∫⁻ ω in A, ENNReal.ofReal (cH / Real.sqrt ζ) *
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal)) ∂μ := by
    refine (setLIntegral_mono' hS (fun ω hω => ?_)).trans (lintegral_mono_set (fun ω hω => hω.1))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_div' _ hζ.le]
    have := hω.2
    have hs0 : 0 ≤ Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal) / Real.sqrt ζ := by positivity
    calc _ ≤ Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal) / Real.sqrt ζ * cH :=
          mul_le_mul_of_nonneg_left this hs0
      _ = _ := by ring
  -- step 2: Cauchy-Schwarz
  set Iv := ∫⁻ ω in A, ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal)) ∂μ
    with hIv
  have hh_le : (∫⁻ ω in A, ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal)) ^ 2 ∂μ)
      ≤ volumeMarkedTwoPoint L β (v - u) := by
    rw [← marked_translate L β u v]
    refine (setLIntegral_mono' hA (fun ω hω => ?_)).trans (lintegral_mono_set
      (fun ω hω => Auxiliary214.clusterOff_subset U ω u hω))
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_toReal_le).trans ?_
    exact_mod_cast (Set.encard_le_encard (Auxiliary214.clusterOff_subset U ω u))
  have hcs := cs_two μ (f := A.indicator 1)
    (g := A.indicator (fun ω => ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal))))
    (measurable_const.indicator hA).aemeasurable (hkr.indicator hA).aemeasurable
  have e1 : ∫⁻ ω, A.indicator (1 : (Bond → Bool) → ℝ≥0∞) ω *
      A.indicator (fun ω => ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal))) ω ∂μ
      = Iv := by
    rw [hIv, ← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : ∫⁻ ω, A.indicator (1 : (Bond → Bool) → ℝ≥0∞) ω ^ 2 ∂μ = twoPointOff L β U u v := by
    have : ∀ ω, A.indicator (1 : (Bond → Bool) → ℝ≥0∞) ω ^ 2 = A.indicator 1 ω := by
      intro ω; by_cases hω : ω ∈ A <;> simp [hω]
    simp_rw [this]
    rw [lintegral_indicator_one hA]
    rfl
  have e3 : ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal))) ω ^ 2 ∂μ
      = ∫⁻ ω in A, ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal)) ^ 2 ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e1, e2, e3] at hcs
  have hτ : twoPointOff L β U u v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hhtop : volumeMarkedTwoPoint L β (v - u) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (volumeMoment_lt_top hβ 2).ne ?_
    rw [← Auxiliary75.volumeMarked_sum]
    exact le_tsum (volumeMarkedTwoPoint L β) (v - u)
  have hIv2 : Iv ^ 2 ≤ ENNReal.ofReal ((twoPointOff L β U u v).toReal *
      (volumeMarkedTwoPoint L β (v - u)).toReal) := by
    refine hcs.trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hτ,
      ENNReal.ofReal_toReal hhtop]
    exact mul_le_mul' le_rfl hh_le
  have hIv3 := sq_le_ofReal hIv2
  calc _ ≤ _ := h1
    _ = ENNReal.ofReal (cH / Real.sqrt ζ) * Iv := by
        rw [hIv]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (cH / Real.sqrt ζ) * ENNReal.ofReal (Real.sqrt ((twoPointOff L β U u v).toReal *
        (volumeMarkedTwoPoint L β (v - u)).toReal)) := mul_le_mul' le_rfl hIv3
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

end Auxiliary426
end Z6
