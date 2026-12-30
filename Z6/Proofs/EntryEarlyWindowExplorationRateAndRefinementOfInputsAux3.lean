module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec2
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Assembly.PhiBounds
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.EarlierExplorationTestHypothesesAux

/-!
# Early-window exploration: verification of the test hypotheses

The early tree norm and the early late-Fourier bound give the first three hypotheses through
restoration; the fourth uses the relative pairing.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2622
open Auxiliary2976.EarlierExplorationTestHypotheses

private abbrev Site := Fin 6 → ℤ

private theorem finite_norm {g : Site → ℝ≥0∞} (hg : eLpNorm g 1 Measure.count < ⊤)
    {p : ℝ} (hp : 1 ≤ p) : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤ := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count] at hg
  simp only [eNorm_eq_self] at hg
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp0, lintegral_count]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have h (x : Site) : g x ^ p ≤ g x * (∑' y, g y) ^ (p - 1) := by
    calc
      _ = g x * g x ^ (p - 1) := by
        have he := ENNReal.rpow_add_of_nonneg (x := g x) 1 (p - 1) zero_le_one (sub_nonneg.mpr hp)
        simpa only [add_sub_cancel, ENNReal.rpow_one] using he
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_tsum g x) (sub_nonneg.mpr hp))
  have hs := tsum_le_tsum h
  rw [ENNReal.tsum_mul_right] at hs
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hg.ne
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) hg.ne)) hs

private theorem real_norm {g : Site → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hg : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤) :
    eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal p) Measure.count =
      eLpNorm g (ENNReal.ofReal p) Measure.count := by
  refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (Eventually.of_forall fun x => ?_)
  have hx : g x < ⊤ := (eNorm_le_eLpNorm_count g x (ENNReal.ofReal_pos.mpr hp).ne').trans_lt hg
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne, eNorm_eq_self]

private theorem phi_sq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {q P H : ℝ} (hq : 3 < q)
    (hP : 0 < P) (hH : 1 ≤ H)
    (hi : Integrable (fun θ => phi L β θ ^ q) (nuMeasure L β))
    (hu : (∫ θ, phi L β θ ^ q ∂nuMeasure L β) ≤ P * (1 + H ^ 4)) :
    eLpNorm (phi L β) (ENNReal.ofReal q) (nuMeasure L β) ^ 2 ≤
      ENNReal.ofReal ((1 + 2 * P) * H ^ 4) := by
  have hq0 : 0 < q := by linarith
  have hq' := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hφ (θ : UnitAddTorus (Fin 6)) := (phi_bounds hL hβ θ).1
  have hm : MemLp (phi L β) (ENNReal.ofReal q) (nuMeasure L β) := by
    apply (integrable_norm_rpow_iff (Auxiliary215.continuous_phi hβ).aestronglyMeasurable hq'
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (hφ _), ENNReal.toReal_ofReal hq0.le] using hi
  let X := ∫ θ, phi L β θ ^ q ∂nuMeasure L β
  have hx : 0 ≤ X := integral_nonneg fun θ => Real.rpow_nonneg (hφ θ) _
  have hh : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have h1 : 1 ≤ (1 + 2 * P) * H ^ 4 := one_le_mul_of_one_le_of_one_le (by linarith) hh
  have h2 : X ≤ (1 + 2 * P) * H ^ 4 := hu.trans (by nlinarith)
  rw [hm.eLpNorm_eq_integral_rpow_norm hq' ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hφ _)]
  change ENNReal.ofReal (X ^ q⁻¹) ^ 2 ≤ _
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast (X ^ q⁻¹), ← Real.rpow_mul hx]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow hx h2 (by positivity)).trans ?_
  have he : q⁻¹ * (2 : ℕ) ≤ (1 : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq0]
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq (Real.rpow_one _)

private theorem pairing_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hχ : 0 < chiReal L β)
    (hξ : 0 < corrLength L β) (g : Site → ℝ≥0∞) {N : ℝ≥0∞} (hN : N ≠ ⊤)
    {Λ F : ℝ} (hΛ : 1 ≤ Λ) (hF : 1 ≤ F)
    (hpair : ENNReal.ofReal (corrLength L β ^ 6) *
      (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal Λ * N) :
    ENNReal.ofReal (zetaReal L β) * (∑' v, twoPoint L β v * g v) ≤
      ENNReal.ofReal (Λ * chiReal L β * (F * chiReal L β ^ 2 / corrLength L β ^ 6 * N.toReal)) := by
  let χ := chiReal L β
  let X := corrLength L β ^ 6
  have hx : 0 < X := pow_pos hξ _
  have hχ' : 0 < χ := hχ
  have hl : 0 < Λ := by linarith
  have he (v : Site) : twoPoint L β v * g v =
      ENNReal.ofReal χ * (ENNReal.ofReal (normalizedTwoPoint L β v) * g v) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hχ'.le, normalizedTwoPoint]
    unfold χ
    rw [mul_div_cancel₀ _ hχ.ne', ENNReal.ofReal_toReal (twoPoint_ne_top _ _ _)]
  let I := ∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * g v
  simp_rw [he, ENNReal.tsum_mul_left]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Auxiliary293.zetaReal_le_sq hβ)) le_rfl).trans ?_
  calc
    _ = ENNReal.ofReal (χ ^ 2 * χ / X) * (ENNReal.ofReal X * I) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hx.ne']
    _ ≤ ENNReal.ofReal (χ ^ 2 * χ / X) * (ENNReal.ofReal Λ * N) :=
      mul_le_mul' le_rfl hpair
    _ = ENNReal.ofReal (Λ * χ * (χ ^ 2 / X * N.toReal)) := by
      conv_lhs => rhs; rhs; rw [← ENNReal.ofReal_toReal hN]
      rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change Λ * χ * (χ ^ 2 / X * N.toReal) ≤ Λ * χ * (F * χ ^ 2 / X * N.toReal)
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg _) hF

private theorem tree_coefficient {H T P C χ ξ : ℝ} (hH : 1 ≤ H) (hT : 0 < T)
    (hχ : 0 < χ) (hξ : 0 < ξ) (hc : 4 ≤ C) (hc' : T * (1 + 2 * P) ≤ C)
    {φ : ℝ≥0∞} (hφ : φ ≤ ENNReal.ofReal ((1 + 2 * P) * H ^ 4)) :
    ENNReal.ofReal (T * χ ^ 2 / ξ ^ 6) * φ ≤
      ENNReal.ofReal (C * H ^ C * χ ^ 2 / ξ ^ 6) := by
  refine (mul_le_mul' le_rfl hφ).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : H ^ 4 ≤ H ^ C := by
    rw [← Real.rpow_natCast H]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num; exact hc)
  rw [show T * χ ^ 2 / ξ ^ 6 * ((1 + 2 * P) * H ^ 4) =
    T * (1 + 2 * P) * H ^ 4 * χ ^ 2 / ξ ^ 6 by ring]
  have : 0 < C := by linarith
  gcongr

/-- Early-window verification of the four test hypotheses. -/
theorem test_hypotheses (Klook : ℝ) (hK : 0 ≤ Klook) (hco : CoarseFacts) (hT3 : T3Prop Klook)
    (hT6 : T6Prop Klook) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (m : ℝ) (hm : 1 ≤ m)
    (P' A : ℝ) (hA : 0 < A) :
    ∃ D > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, Win Klook L β →
    ∀ βy : ℝ≥0, βy ≤ β →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
      eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (entryJ L ^ (-A)) →
      ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (entryJ L ^ (-A)) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      ENNReal.ofReal (entryJ L ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      let Mg := C * (Real.log (1 / entryJ L)) ^ C * chiReal L β ^ 2 / corrLength L β ^ 6 *
        (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
      let Λ := entryJ L ^ (-D)
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      0 < Mg ∧ 1 ≤ Λ ∧ ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) := by
  obtain ⟨C3, -, late'⟩ := hT3
  obtain ⟨c, -, Lw, hLw, facts⟩ := window_facts Klook hK hco
  refine ⟨A, hA, ?_⟩
  intro n hn
  let r := (n : ℝ) + 2 * m
  have hr : 1 ≤ r := by unfold r; linarith
  obtain ⟨T₁, hT₁, L₁, -, tree⟩ := hT6 r hr q₀ (by linarith) hq₄
  obtain ⟨P, hP, L₂, -, lateq⟩ := late' q₀ hq₀
  let C := 4 + T₁ * (1 + 2 * P)
  have hC : 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC' : 0 < C := by linarith
  refine ⟨C, hC', max Lw (max L₁ L₂), hLw.trans (le_max_left _ _), ?_⟩
  intro L hL β hw βy hy g hpoly hpair hcut
  obtain ⟨hβ, hs, hT⟩ := hw
  obtain ⟨hL1, hd, hd1, hH, hhalf, -, -, hξ, -⟩ := facts L ((le_max_left _ _).trans hL) β ⟨hβ, hs, hT⟩
  have hχ : 0 < chiReal L β := (Auxiliary269.stopped_facts hL1 hβ hhalf).1
  let H := Real.log (1 / entryJ L)
  let Λ := entryJ L ^ (-A)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hF : 1 ≤ C * H ^ C :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hH hC'.le)
  have hp : 1 ≤ q₀ / 2 := by linarith
  have hp0 : 0 < q₀ / 2 := by linarith
  let p := ENNReal.ofReal (q₀ / 2)
  let N := scaledNorm L β p (fun x => (g x).toReal)
  have hg1 : eLpNorm g 1 Measure.count < ⊤ :=
    lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) hpoly) ENNReal.ofReal_lt_top
  have hg := finite_norm hg1 hp
  have hN : N ≠ ⊤ := by
    unfold N scaledNorm p
    rw [real_norm hp0 hg]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne
  have hN0 : 0 < N.toReal := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hcut).ne' hN
  let a := C * H ^ C * chiReal L β ^ 2 / corrLength L β ^ 6
  have ha : 0 < a := div_pos (mul_pos (by linarith : 0 < C * H ^ C) (by positivity)) (by positivity)
  let Mg := a * N.toReal
  have hMg : 0 < Mg := mul_pos ha hN0
  let B := ENNReal.ofReal a * ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹)))
  have hb : B * eLpNorm g p Measure.count ≤ ENNReal.ofReal Mg := by
    unfold Mg
    rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hN]
    unfold B N scaledNorm p
    rw [real_norm hp0 hg, mul_assoc]
  obtain ⟨-, hi, hu⟩ := lateq L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) β hβ hs hT
  have hφ := phi_sq hL1 hβ hq₀ hP hH hi hu
  have hcoef := tree_coefficient hH hT₁ hχ hξ hC (by unfold C; linarith) hφ
  have htree (f : Site → ℝ≥0∞) (hf : eLpNorm f p Measure.count < ⊤) :
      eLpNorm (fun z : Set Site × Site => testedSum f z.1 z.2) (ENNReal.ofReal r)
        (rootedLaw L β) ≤ B * eLpNorm f p Measure.count := by
    have hfin (x : Site) : f x < ⊤ :=
      (eNorm_le_eLpNorm_count f x (ENNReal.ofReal_pos.mpr hp0).ne').trans_lt hf
    refine (tree L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) β hβ hs hT f
      hfin).trans ?_
    unfold scaledNorm B p
    rw [real_norm hp0 hf, mul_assoc (ENNReal.ofReal a)]
    exact mul_le_mul' hcoef le_rfl
  have hn1 : 1 ≤ n := by exact_mod_cast (hm.trans hn : (1 : ℝ) ≤ n)
  obtain ⟨hfirst, hsecond, hthird⟩ := restored_bounds hL1 hβ hy hp hr
    (m := m) (by unfold r; linarith) hn1 (by unfold r; linarith) g hg
    ENNReal.ofReal_ne_top hb htree
  have hl : 0 < Λ := by linarith
  have hchi : susceptibility L β ≤ ENNReal.ofReal (Λ * chiReal L β) := by
    have he : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    exact he.symm.trans_le (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hχ.le hΛ))
  refine ⟨hMg, hΛ, hfirst, hsecond.trans ?_, hthird.trans ?_,
    pairing_bound hβ hχ hξ g hN hΛ hF hpair⟩
  · change _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n)
    rw [ENNReal.ofReal_mul (mul_pos hl hχ).le, ENNReal.ofReal_pow hMg.le]
    exact mul_le_mul' hchi le_rfl
  · change _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg)
    rw [ENNReal.ofReal_mul (mul_pos hl hχ).le]
    exact mul_le_mul' hchi le_rfl

end Auxiliary2622
end Z6
