module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Assembly.PhiBounds
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.EarlierExplorationTestHypothesesAux
import Z6.Assembly.RootedTestTreeNorm

/-!
# Earlier exploration test hypotheses

Use the terminal Fourier bound for the common tree estimate. Restoration and rerooting give the
first three inequalities.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2385.EarlierExplorationTestHypotheses
open Auxiliary2976.EarlierExplorationTestHypotheses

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

end Auxiliary2385.EarlierExplorationTestHypotheses

open Auxiliary2385.EarlierExplorationTestHypotheses Auxiliary2976.EarlierExplorationTestHypotheses

theorem earlier_exploration_test_hypotheses_of_inputs
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_exploration_kernel_polynomial_bounds : ∀ (W : ℝ) (_hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal
      (C * (Real.log (1 / flowLambda L β)) ^ 4 * (1 + Real.log (corrLength L β ^ 6 * entryJ L)) ^ 2) ∧
    scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-3 : ℝ)) ∧
    Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
    (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤ C * flowLambda L β ^ (-3 : ℝ) ∧
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
      flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
      let f₀ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L βy (x - y))
      let f₁ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, F y * markedKernel L β (x - y))
      ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
        ((∀ x, g x ≤ f₀ x) ∨ (∀ x, g x ≤ f₁ x) ∨ (∀ x, g x ≤ f₀ x * f₁ x)) →
        eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-A)))
    (W : ℝ) (hW : 0 < W) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (m : ℝ) (hm : 1 ≤ m) (P' A : ℝ) (hP' : 0 < P') (hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ D > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
      eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
      ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (flowLambda L β ^ (-A)) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      ENNReal.ofReal (flowLambda L β ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      let Mg := C * (Real.log (1 / flowLambda L β)) ^ C * chiReal L β ^ 2 / corrLength L β ^ 6 *
        (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
      let Λ := flowLambda L β ^ (-D)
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
  have _ := h_exploration_kernel_polynomial_bounds
  have _ := hW
  have _ := hP'
  obtain ⟨τ₀, hτ₀, late⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe ht ht' Klook po co mo to' Re ae radius threshold cut CI Cweak Cop Cprofile
    Cmark Cform cc pc tc pvc sc trc spc ec
  refine ⟨A, hA, ?_⟩
  intro n hn
  let r := (n : ℝ) + 2 * m
  have hr : 1 ≤ r := by unfold r; linarith
  obtain ⟨T₁, hT₁, L₁, tree⟩ := rooted_test_tree_norm r hr q₀ (by linarith)
    hq₄ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, late'⟩ := late τe ht ht' Klook po co mo to' Re ae radius threshold cut CI
    Cweak Cop Cprofile Cmark Cform cc pc tc pvc sc trc spc ec
  obtain ⟨P, hP, L₂, lateq⟩ := late' q₀ hq₀
  obtain ⟨L₃, small⟩ := Auxiliary269.exists_entryJ_small hc₀ (Real.exp_pos (-1))
  let C := 4 + T₁ * (1 + 2 * P)
  have hC : 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC' : 0 < C := by linarith
  refine ⟨C, hC', max 1 (max L₁ (max L₂ L₃)), ?_⟩
  intro L hL T hist β hβ hs hT βy hy _ _ _ g hpoly hpair hcut
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist.1 hβ hs hT
  obtain ⟨hχ, hd, hξ, -⟩ := Auxiliary269.stopped_facts hL1 hβ hhalf
  have hd' := hlam.trans (small L (by omega) hL1)
  let H := Real.log (1 / flowLambda L β)
  have hH : 1 ≤ H := by
    have hh := Real.log_le_log hd hd'
    rw [Real.log_exp] at hh
    unfold H
    rw [one_div, Real.log_inv]
    linarith
  let Λ := flowLambda L β ^ (-A)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd
    (hd'.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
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
  obtain ⟨-, hi, hu⟩ := lateq L (by omega) T hist β hβ hs hT
  have hφ := phi_sq hL1 hβ hq₀ hP hH hi hu
  have hcoef := tree_coefficient hH hT₁ hχ hξ hC (by unfold C; linarith) hφ
  have htree (f : Site → ℝ≥0∞) (hf : eLpNorm f p Measure.count < ⊤) :
      eLpNorm (fun z : Set Site × Site => testedSum f z.1 z.2) (ENNReal.ofReal r)
        (rootedLaw L β) ≤ B * eLpNorm f p Measure.count := by
    have hfin (x : Site) : f x < ⊤ :=
      (eNorm_le_eLpNorm_count f x (ENNReal.ofReal_pos.mpr hp0).ne').trans_lt hf
    refine (tree L (by omega) T hist.1 β hβ hs hT f hfin).trans ?_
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

end Z6
