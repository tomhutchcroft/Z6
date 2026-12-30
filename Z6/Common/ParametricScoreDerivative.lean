module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Bridge.Sharpness
import Z6.Foundations.Brackets
import Z6.Foundations.UniformIntegrability

/-!
# Derivative of a parameter-dependent root-cluster score

The latter is controlled on finitely many cluster shapes by pointwise differentiation and on their
complement by the uniform subcritical tails.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary926

private theorem finite_cluster_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
  (ae_encard_cluster_ne_top hβ).mono fun ω hω =>
    Set.encard_ne_top_iff.mp fun h => hω (by rw [h]; rfl)

private theorem integrable_score {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) (C : ℝ)
    (G : Set (Fin 6 → ℤ) → ℝ)
    (hG : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖G A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p) :
    Integrable (fun ω => G (cluster ω 0)) (percolationMeasure L β) := by
  have hm : AEMeasurable (fun ω => G (cluster ω 0)) (percolationMeasure L β) := by
    have hp := (aemeasurable_comp_cluster' hβ (fun A => ENNReal.ofReal (G A))).ennreal_toReal
    have hn := (aemeasurable_comp_cluster' hβ (fun A => ENNReal.ofReal (-G A))).ennreal_toReal
    refine (hp.sub hn).congr (Eventually.of_forall fun ω => ?_)
    dsimp
    by_cases h : 0 ≤ G (cluster ω 0)
    · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
    · have h' : G (cluster ω 0) ≤ 0 := le_of_not_ge h
      simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h'), ENNReal.ofReal_eq_zero.mpr h']
  have hmoment := integrable_toReal_of_lintegral_ne_top
    (measurable_encard_cluster.pow_const p).aemeasurable (volumeMoment_lt_top hβ p).ne
  refine (hmoment.const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [finite_cluster_ae hβ] with ω hω
  simpa only [Pi.mul_apply, ENNReal.toReal_pow] using
    hG (cluster ω 0) hω ⟨0, Relation.ReflTransGen.refl⟩

/-- Uniform control of the integral outside a finite family of cluster shapes.
The large-volume and large-radius estimates are used at separate cutoffs. -/
private theorem tendsto_score_zero {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) (C : ℝ)
    {ι : Type*} {l : Filter ι} (intensity : ι → ℝ≥0)
    (G : ι → Set (Fin 6 → ℤ) → ℝ)
    (hIntensity : ∀ᶠ i in l, intensity i ≤ b)
    (hG : ∀ᶠ i in l, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖G i A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hpoint : ∀ A : Finset (Fin 6 → ℤ), Tendsto (fun i => G i A) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, G i (cluster ω 0) ∂percolationMeasure L (intensity i)) l (𝓝 0) := by
  classical
  obtain ⟨⟨c, hc, K, hrad⟩, hvol, _⟩ := subcritical_uniform_integrability hL hb
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let q := ENNReal.ofReal (ε / 4)
  have hq : 0 < q := ENNReal.ofReal_pos.2 (by positivity)
  let D := ENNReal.ofReal C
  let vol := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ p
  have hmvol : Measurable vol := measurable_encard_cluster.pow_const _
  let big := fun M : ℕ => {ω | (M : ℝ≥0∞) ≤ vol ω}
  have hmbig (M : ℕ) : MeasurableSet (big M) := measurableSet_le measurable_const hmvol
  have hvol' : Tendsto (fun M : ℕ => D * ⨆ (t : ℝ≥0) (_ : t ≤ b),
      ∫⁻ ω in big M, vol ω ∂percolationMeasure L t) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (hvol p) (a := D) (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := (hvol'.eventually_lt_const hq).exists
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(c * n))) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, neg_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).tendsto_atTop_zero
  have hrad' : Tendsto (fun n : ℕ =>
      (D * (M : ℝ≥0∞)) * ENNReal.ofReal (K * Real.exp (-(c * n)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => K * Real.exp (-(c * n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul K
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ht) (a := D * (M : ℝ≥0∞))
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top M)))
  obtain ⟨n, hn⟩ := (hrad'.eventually_lt_const hq).exists
  let box := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
  have hsmall : ∀ᶠ i in l, ∀ A ∈ box.powerset, ‖G i (A : Set (Fin 6 → ℤ))‖ < ε / 4 := by
    refine box.powerset.eventually_all.2 fun A _ => ?_
    simpa only [dist_zero_right] using Metric.tendsto_nhds.1 (hpoint A) (ε / 4) (by positivity)
  filter_upwards [hIntensity, hG, hsmall] with i hi hiG hiSmall
  have hicrit : (intensity i : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 hi).trans_lt hb
  let μ := percolationMeasure L (intensity i)
  let largeVol := fun ω => D * (big M).indicator vol ω
  let far := Foundations.reachEvent n
  let largeRad := far.indicator (fun _ => D * (M : ℝ≥0∞))
  have hAe : ∀ᵐ ω ∂μ, ENNReal.ofReal ‖G i (cluster ω 0)‖ ≤ q + largeVol ω + largeRad ω := by
    filter_upwards [finite_cluster_ae hicrit] with ω hω
    have hnonempty : (cluster ω 0).Nonempty := ⟨0, Relation.ReflTransGen.refl⟩
    have hbound : ENNReal.ofReal ‖G i (cluster ω 0)‖ ≤ D * vol ω := calc
      _ ≤ ENNReal.ofReal (C * (vol ω).toReal) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [vol, ENNReal.toReal_pow] using hiG _ hω hnonempty
      _ = D * vol ω := by
        have hfin : vol ω ≠ ⊤ := ENNReal.pow_ne_top (by
          rw [← ENat.toENNReal_top, Ne, ENat.toENNReal_inj]
          exact Set.encard_ne_top_iff.mpr hω)
        rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    by_cases hv : ω ∈ big M
    · dsimp only [largeVol]
      rw [Set.indicator_of_mem hv]
      exact hbound.trans (le_add_of_le_left le_add_self)
    · by_cases hr : ω ∈ far
      · have hv' : vol ω ≤ (M : ℝ≥0∞) := (lt_of_not_ge hv).le
        dsimp only [largeRad]
        rw [Set.indicator_of_mem hr]
        exact (hbound.trans (mul_le_mul_right hv' D)).trans le_add_self
      · have hsubset : hω.toFinset ⊆ box := by
          intro y hy
          have hy' : ‖y‖ < (n : ℝ) + 1 := by
            have hyn : ‖y‖ < (n : ℝ) := lt_of_not_ge fun h =>
              hr ⟨y, hω.mem_toFinset.1 hy, h⟩
            linarith
          rw [← Finset.mem_coe, Finset.coe_Icc, Set.mem_Icc]
          exact ⟨fun j => neg_le_of_abs_le (Foundations.abs_le_of_norm_lt hy' j),
            fun j => le_of_abs_le (Foundations.abs_le_of_norm_lt hy' j)⟩
        have hs := hiSmall hω.toFinset (Finset.mem_powerset.2 hsubset)
        rw [Set.Finite.coe_toFinset] at hs
        exact (ENNReal.ofReal_le_ofReal hs.le).trans (le_add_of_le_left le_self_add)
  have hVolLt : (∫⁻ ω, largeVol ω ∂μ) < q := by
    rw [lintegral_const_mul _ (hmvol.indicator (hmbig M)), lintegral_indicator (hmbig M)]
    have htail := le_iSup₂_of_le
      (f := fun (t : ℝ≥0) (_ : t ≤ b) => ∫⁻ ω in big M, vol ω ∂percolationMeasure L t)
      (intensity i) hi le_rfl
    exact (mul_le_mul_right htail D).trans_lt hM
  have hRadLt : (∫⁻ ω, largeRad ω ∂μ) < q := by
    have hmfar : MeasurableSet far := Bridge.measurableSet_reach n
    dsimp only [largeRad]
    rw [lintegral_indicator_const hmfar]
    exact lt_of_le_of_lt (mul_le_mul_right ((hrad (intensity i) hi).2.2 n) _) hn
  have hlin : (∫⁻ ω, ENNReal.ofReal ‖G i (cluster ω 0)‖ ∂μ) ≤
      ENNReal.ofReal (ε / 4 + ε / 4 + ε / 4) := by
    calc
      _ ≤ ∫⁻ ω, q + largeVol ω + largeRad ω ∂μ := lintegral_mono_ae hAe
      _ = q + (∫⁻ ω, largeVol ω ∂μ) + ∫⁻ ω, largeRad ω ∂μ := by
        have hv : Measurable largeVol := measurable_const.mul (hmvol.indicator (hmbig M))
        have hqv : Measurable (fun ω => q + largeVol ω) := measurable_const.add hv
        rw [lintegral_add_left hqv, lintegral_add_left measurable_const, lintegral_const]
        simp [μ]
      _ ≤ q + q + q := add_le_add (add_le_add_right hVolLt.le q) hRadLt.le
      _ = _ := by simp only [q, ENNReal.ofReal_add (by positivity : 0 ≤ ε / 4)
        (by positivity : 0 ≤ ε / 4), ENNReal.ofReal_add
        (by positivity : 0 ≤ ε / 4 + ε / 4) (by positivity : 0 ≤ ε / 4)]
  rw [dist_zero_right]
  refine (norm_integral_le_lintegral_norm _).trans_lt ?_
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

end Auxiliary926

namespace Common.ParametricScore

set_option linter.unusedVariables false in
/-- Derivative of the root score of a test depending on the intensity. -/
theorem rootScore_param_hasDerivWithinAt_of_inputs
    (h_rootScore_hasDerivWithinAt : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (F : Set (Fin 6 → ℤ) → ℝ) (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    HasDerivWithinAt (fun t : ℝ => ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0))
        ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ))
    (h_rootScoreOff_flux_bound_continuous_integral : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L),
    ∃ C : ℝ, ∀ (K : ℝ) (F : Set (Fin 6 → ℤ) → ℝ),
      (∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
        ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p) →
    ∀ (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ U →
      let score := fun t : ℝ =>
        ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal
      let flux := fun t : ℝ =>
        ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
            (mergeRate L (cluster (closeAt U ω) x) B).toReal *
              (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
          ∂percolationMeasure L t.toNNReal
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * K) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, Integrable (fun ω =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
            (mergeRate L (cluster (closeAt U ω) x) B).toReal *
              (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x)))
          (percolationMeasure L t.toNNReal)) ∧
      ContinuousOn flux (Set.Icc 0 (b : ℝ)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s)
    {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F F' : ℝ → Set (Fin 6 → ℤ) → ℝ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hF' : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F' t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hderiv : ∀ A : Finset (Fin 6 → ℤ), ∀ t ∈ Set.Icc (0 : ℝ) b,
      HasDerivWithinAt (fun s => F s A) (F' t A) (Set.Icc 0 (b : ℝ)) t)
    {β : ℝ≥0} (hβb : β < b) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      ((∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (mergeRate L (cluster ω 0) B).toReal * (F β (cluster ω 0 ∪ B) - F β (cluster ω 0))
          ∂percolationMeasure L β) +
        ∫ ω, F' β (cluster ω 0) ∂percolationMeasure L β)
      (Set.Ici 0) (β : ℝ) := by
  classical
  have hβball : (β : ℝ) ∈ Icc (0 : ℝ) b := ⟨β.coe_nonneg, by exact_mod_cast hβb.le⟩
  have hβcrit : (β : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hβb.le).trans_lt hb
  have hfrozen := h_rootScore_hasDerivWithinAt L hL p hp (F β) C (hF β hβball) β hβcrit
  let base : ℝ := β
  let l := 𝓝[Set.Ici (0 : ℝ) \ {base}] base
  let μ := fun t : ℝ => percolationMeasure L t.toNNReal
  let dfrozen := fun t : ℝ => ∫ ω, F' base (cluster ω 0) ∂μ t
  let q := fun (t : ℝ) (A : Set (Fin 6 → ℤ)) => slope (fun s => F s A) base t
  have hmem : ∀ᶠ t in l, t ∈ Icc (0 : ℝ) b ∧ t ≠ base := by
    have hlo : ∀ᶠ t in l, t ∈ Ici (0 : ℝ) \ {base} := self_mem_nhdsWithin
    have hhi : ∀ᶠ t in l, t ∈ Iio (b : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by exact_mod_cast hβb))
    filter_upwards [hlo, hhi] with t ht htb
    exact ⟨⟨ht.1, htb.le⟩, fun h => ht.2 (Set.mem_singleton_iff.2 h)⟩
  have htoNNReal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : t.toNNReal ≤ b := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht.2
  have hqbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) (hne : t ≠ base)
      (A : Set (Fin 6 → ℤ)) (hAfin : A.Finite) (hAne : A.Nonempty) :
      ‖q t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p := by
    have hAderiv : ∀ u ∈ Icc (0 : ℝ) b,
        HasDerivWithinAt (fun s => F s A) (F' u A) (Icc 0 (b : ℝ)) u := by
      simpa only [Set.Finite.coe_toFinset] using hderiv hAfin.toFinset
    have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hAderiv
      (fun u hu => hF' u hu A hAfin hAne) (convex_Icc (0 : ℝ) (b : ℝ)) hβball ht
    dsimp only [q]
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact hdiff
  have hqerr : Tendsto (fun t => ∫ ω, (q t (cluster ω 0) - F' base (cluster ω 0)) ∂μ t)
      l (𝓝 0) := by
    apply Auxiliary926.tendsto_score_zero hL hb p (2 * C) Real.toNNReal
      (fun t A => q t A - F' base A) (hmem.mono fun t ht => htoNNReal t ht.1)
    · filter_upwards [hmem] with t ht A hAfin hAne
      calc
        _ ≤ ‖q t A‖ + ‖F' base A‖ := norm_sub_le _ _
        _ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p + C * ((A.encard : ℝ≥0∞)).toReal ^ p :=
          add_le_add (hqbound t ht.1 ht.2 A hAfin hAne) (hF' base hβball A hAfin hAne)
        _ = _ := by ring
    · intro A
      have hle : l ≤ 𝓝[Icc (0 : ℝ) b \ {base}] base :=
        nhdsWithin_le_of_mem (hmem.mono fun _ ht => ⟨ht.1, ht.2⟩)
      have hA := (hasDerivWithinAt_iff_tendsto_slope.1 (hderiv A base hβball)).mono_left hle
      simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := F' base A))

  obtain ⟨K, hK⟩ := h_rootScoreOff_flux_bound_continuous_integral L hL p hp b hb
  obtain ⟨hflux, _, _, hint⟩ := hK C (F' base) (hF' base hβball) ∅ 0 (Finset.notMem_empty _)
  have hclose (ω : Bond → Bool) : closeAt ∅ ω = ω := by
    funext e
    simp [closeAt]
  have hinc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) b) (ht : t ∈ Icc (0 : ℝ) b) (hst : s ≤ t) :
      ‖dfrozen t - dfrozen s‖ ≤ K * C * ‖t - s‖ := by
    have h := hint s t hs.1 hst ht.2
    simp only [hclose] at h
    change _ = dfrozen t - dfrozen s at h
    rw [← h, Real.norm_eq_abs (t - s)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le hst] at hu
    exact hflux u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩
  have hdlim : Tendsto dfrozen l (𝓝 (dfrozen base)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hid : Tendsto (fun t : ℝ => t) l (𝓝 base) := nhdsWithin_le_nhds
    have hd : Tendsto (fun t : ℝ => K * C * ‖t - base‖) l (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        ((hid.sub (tendsto_const_nhds (x := base))).norm.const_mul (K * C))
    filter_upwards [hmem, hd.eventually_lt_const hε] with t ht hd'
    rw [dist_eq_norm]
    rcases le_total base t with h | h
    · exact (hinc hβball ht.1 h).trans_lt hd'
    · rw [norm_sub_rev]
      exact (hinc ht.1 hβball h).trans_lt (by rwa [norm_sub_rev t base] at hd')
  have hcrit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : (t.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (htoNNReal t ht)).trans_lt hb
  have hqlim : Tendsto (fun t => ∫ ω, q t (cluster ω 0) ∂μ t) l (𝓝 (dfrozen base)) := by
    refine (by simpa only [zero_add] using hqerr.add hdlim :
      Tendsto (fun t => (∫ ω, (q t (cluster ω 0) - F' base (cluster ω 0)) ∂μ t) + dfrozen t)
        l (𝓝 (dfrozen base))).congr' ?_
    filter_upwards [hmem] with t ht
    dsimp only [dfrozen]
    rw [integral_sub (Auxiliary926.integrable_score (hcrit t ht.1) p C _ (hqbound t ht.1 ht.2))
      (Auxiliary926.integrable_score (hcrit t ht.1) p C _ (hF' base hβball)), sub_add_cancel]
  apply hasDerivWithinAt_iff_tendsto_slope.2
  have hfinal := (hasDerivWithinAt_iff_tendsto_slope.1 hfrozen).add hqlim
  have hbase : base.toNNReal = β := Real.toNNReal_coe
  dsimp only [dfrozen, μ] at hfinal
  rw [hbase] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hmem] with t ht
  have hFt := Auxiliary926.integrable_score (hcrit t ht.1) p C _ (hF t ht.1)
  have hFb := Auxiliary926.integrable_score (hcrit t ht.1) p C _ (hF base hβball)
  simp only [q, slope_def_field]
  rw [integral_div, integral_sub hFt hFb, hbase]
  ring

end Common.ParametricScore
end Z6
