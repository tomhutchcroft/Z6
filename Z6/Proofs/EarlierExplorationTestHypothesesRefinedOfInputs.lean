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
public import Z6.Proofs.EarlierExplorationTestHypothesesAux
public import Z6.Proofs.EarlierExplorationTestHypothesesRefinedOfInputsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.RootedTestRefinedTreeNorm
import Z6.Assembly.RootedTestTreeNorm
import Z6.Assembly.StoppedScaleWindow

/-!
# Earlier exploration test hypotheses, refined version

The inner moments use the refined tree norm on the test and its translates (radius n R). The
restored majorant has no Fourier support, so the outer step uses the unrefined tree norm at
exponent 1; the one lost factor (V R squared) to the power minus one half is absorbed in the
polynomial Lambda with D = A + 0.287, using the window lower bounds on G and beta.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary2386.EarlierExplorationTestHypothesesRefinedOfInputs Auxiliary2976.EarlierExplorationTestHypotheses

/-- Conditional on the late-Fourier and kernel polynomial bounds. -/
theorem earlier_exploration_test_hypotheses_refined_of_inputs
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
    ∀ ε Cₑ : ℝ, 0 < ε → 0 < Cₑ → 6 < q₀ * (2 - ε) →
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
    ∀ R : ℝ, 1 ≤ R →
    (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
        phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
        (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
      eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
      (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
      ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (flowLambda L β ^ (-A)) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      ENNReal.ofReal (flowLambda L β ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      let Mg := C * (Real.log (1 / flowLambda L β)) ^ C * Real.sqrt (flowV L β * R ^ 2) *
        chiReal L β ^ 2 / corrLength L β ^ 6 *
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
  have _ := hP'
  obtain ⟨τ₀, hτ₀, late⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe ht ht' Klook po co mo to' Re ae radius threshold cut CI Cweak Cop Cprofile
    Cmark Cform cc pc tc pvc sc trc spc ec ε Cₑ hε hCₑ hdecay
  refine ⟨A + 0.287, by linarith, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by exact_mod_cast (hm.trans hn : (1 : ℝ) ≤ n)
  let r := 2 * m
  have hr : 1 ≤ r := by unfold r; linarith
  obtain ⟨Cr, hCr, Lr, refined⟩ := rooted_test_refined_tree_norm n hn1 q₀ ε Cₑ
    (by linarith) hq₄ hε hCₑ hdecay δ M c₀ K K' hc₀ hc₀1
  obtain ⟨T₁, hT₁, L₁, tree⟩ := rooted_test_tree_norm r hr q₀ (by linarith)
    hq₄ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, late'⟩ := late τe ht ht' Klook po co mo to' Re ae radius threshold cut CI
    Cweak Cop Cprofile Cmark Cform cc pc tc pvc sc trc spc ec
  obtain ⟨P, hP, L₂, lateq⟩ := late' q₀ hq₀
  obtain ⟨L₃, small⟩ := Auxiliary269.exists_entryJ_small hc₀ (Real.exp_pos (-1))
  obtain ⟨c, hc, Ct, _, Cw, _, Ca, _, L₄, win⟩ :=
    stopped_scale_window W 1 hW.le one_pos δ M c₀ K K' hc₀ hc₀1
  let C₁ := 4 + T₁ * (1 + 2 * P)
  have hC₁ : 4 ≤ C₁ := le_add_of_nonneg_right (by positivity)
  have hC₁0 : 0 < C₁ := by linarith
  let C := Cr + C₁ + 2 * C₁ / c + 4
  have hC : 4 ≤ C := by unfold C; have : 0 ≤ 2 * C₁ / c := by positivity
                        linarith
  have hC0 : 0 < C := by linarith
  have h2c : 0 ≤ 2 * C₁ / c := by positivity
  have hCC₁ : C₁ ≤ C := by unfold C; linarith
  have hC2 : 2 * C₁ / c ≤ C := by unfold C; linarith
  have hCr' : Cr ≤ C := by unfold C; linarith
  refine ⟨C, hC0, max 1 (max Lr (max L₁ (max L₂ (max L₃ L₄)))), ?_⟩
  intro L hL T hist β hβ hs hT βy hy _ _ _ R hR hRange g hpoly hsupp hpair hcut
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
  have hd1 : flowLambda L β ≤ 1 := hd'.trans (Real.exp_le_one_iff.mpr (by norm_num))
  -- window facts
  have hs2 : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL1
    linarith
  obtain ⟨hb1, -, -, hG, hV, -⟩ := (win L (by omega) T hist.1).2.2 β hβ hs2 hT
  obtain ⟨hVR, hdec⟩ := hRange β hy le_rfl
  let V := flowV L β
  have hl0 : 0 < flowLambda L β ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hd _
  have hG0 : 0 < flowG L β := lt_of_lt_of_le (mul_pos hc hl0) hG
  have hβ0 : (0 : ℝ) < β := by linarith
  let s := Real.sqrt (V * R ^ 2)
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hV1 : V ≤ 1 := (le_mul_of_one_le_right hV0 hR2).trans hVR
  have hVs : V ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    calc V ^ 2 = V * V := sq V
      _ ≤ V * R ^ 2 := mul_le_mul_of_nonneg_left (hV1.trans hR2) hV0
  have hsl : 1 / 2 * (c * flowLambda L β ^ (0.287 : ℝ)) ≤ s := by
    have h1 : (β : ℝ) * flowG L β ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((β : ℝ) * flowG L β) ^ 2 = (β : ℝ) ^ 2 * flowG L β ^ 2 := by ring
        _ ≤ V := hV
        _ ≤ V * R ^ 2 := le_mul_of_one_le_right hV0 hR2
    calc 1 / 2 * (c * flowLambda L β ^ (0.287 : ℝ)) ≤ 1 / 2 * flowG L β := by linarith only [hG]
      _ ≤ (β : ℝ) * flowG L β := mul_le_mul_of_nonneg_right hb1 hG0.le
      _ ≤ s := h1
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsl
  -- the constants
  let Λ := flowLambda L β ^ (-(A + 0.287))
  have hΛA : 1 ≤ flowLambda L β ^ (-A) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hΛ : 1 ≤ Λ :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hΛAΛ : flowLambda L β ^ (-A) ≤ Λ :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have hF : 1 ≤ C * H ^ C :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hH hC0.le)
  have hp : 1 ≤ q₀ / 2 := by linarith
  have hp0 : 0 < q₀ / 2 := by linarith
  let p := ENNReal.ofReal (q₀ / 2)
  let N := scaledNorm L β p (fun x => (g x).toReal)
  have hg1 : eLpNorm g 1 Measure.count < ⊤ :=
    lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) hpoly) ENNReal.ofReal_lt_top
  have hg := aux13_finite_norm hg1 hp
  have hN : N ≠ ⊤ := by
    unfold N scaledNorm p
    rw [aux13_real_norm hp0 hg]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne
  have hN0 : 0 < N.toReal := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hcut).ne' hN
  have hfin (x : Site) : g x < ⊤ :=
    (eNorm_le_eLpNorm_count g x (ENNReal.ofReal_pos.mpr hp0).ne').trans_lt hg
  let χ := chiReal L β
  let ξ := corrLength L β
  have hχ' : 0 < χ := hχ
  have hξ' : 0 < ξ := hξ
  let a := C * H ^ C * s * χ ^ 2 / ξ ^ 6
  have ha : 0 < a := by
    have : 0 < C * H ^ C * s := mul_pos (by linarith) hs0
    positivity
  let Mg := a * N.toReal
  have hMg : 0 < Mg := mul_pos ha hN0
  -- coefficients
  let aref := Cr * s * χ ^ 2 / ξ ^ 6
  have haref : aref ≤ a := by
    have h1 : Cr * s ≤ C * H ^ C * s := by
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      exact hCr'.trans (le_mul_of_one_le_right hC0.le (Real.one_le_rpow hH hC0.le))
    change Cr * s * χ ^ 2 / ξ ^ 6 ≤ C * H ^ C * s * χ ^ 2 / ξ ^ 6
    gcongr
  have haref0 : 0 ≤ aref := by unfold aref; positivity
  let aun := C₁ * H ^ C₁ * χ ^ 2 / ξ ^ 6
  have haun : aun ≤ Λ * a := by
    have h := aux13_coef_le (A := A) hH hd hd1 hA.le hc hC₁0
      hCC₁ hC2 hsl
    have hq : 0 ≤ χ ^ 2 / ξ ^ 6 := by positivity
    calc aun = (C₁ * H ^ C₁) * (χ ^ 2 / ξ ^ 6) := by unfold aun; ring
      _ ≤ (Λ * (C * H ^ C * s)) * (χ ^ 2 / ξ ^ 6) := mul_le_mul_of_nonneg_right h hq
      _ = Λ * a := by unfold a; ring
  -- inner moments of the test and its translates (refined tree norm)
  have ref (g' : Site → ℝ≥0∞) (hf : ∀ x, g' x < ⊤) (hsm : Summable fun x => (g' x).toReal)
      (hsp : ∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β →
        (∑' x : Fin 6 → ℤ, ((g' x).toReal : ℂ) • mFourier x θ) = 0) :
      eLpNorm (fun z : Set Site × Site => testedSum g' z.1 z.2) (ENNReal.ofReal (n : ℝ))
        (rootedLaw L β) ≤ ENNReal.ofReal aref * scaledNorm L β p (fun x => (g' x).toReal) :=
    refined L (by omega) T hist.1 β hβ hs hT R hR hVR hdec g' hf hsm hsp
  have hsm := aux13_summable hg1
  have hNe : N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hN).symm
  have hbn (x : Site) : eLpNorm (fun z : Set Site × Site => testedSum (fun v => g (v + x)) z.1 z.2)
      (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal aref * N := by
    refine (ref (fun v => g (v + x)) (fun v => hfin _) (aux13_shift_summable hsm x)
      (fun θ hθ => aux13_shift_fourier g x θ (hsupp θ hθ))).trans (le_of_eq ?_)
    congr 1
    exact aux13_scaled_shift hp0 g hg x
  have hA1 : ENNReal.ofReal aref * N ≤ ENNReal.ofReal Mg := by
    calc ENNReal.ofReal aref * N = ENNReal.ofReal (aref * N.toReal) := by
          rw [ENNReal.ofReal_mul haref0, ENNReal.ofReal_toReal hN]
      _ ≤ ENNReal.ofReal Mg :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right haref hN0.le)
  have hΛ0 : 0 ≤ Λ := by linarith
  have hA2 : ENNReal.ofReal aun * N ≤ ENNReal.ofReal Λ * ENNReal.ofReal Mg := by
    calc ENNReal.ofReal aun * N = ENNReal.ofReal (aun * N.toReal) := by
          rw [ENNReal.ofReal_mul (by unfold aun; positivity), ENNReal.ofReal_toReal hN]
      _ ≤ ENNReal.ofReal (Λ * Mg) := by
          apply ENNReal.ofReal_le_ofReal
          change aun * N.toReal ≤ Λ * (a * N.toReal)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right haun hN0.le
      _ = _ := ENNReal.ofReal_mul hΛ0
  -- outer step (unrefined tree norm)
  obtain ⟨-, hi, hu⟩ := lateq L (by omega) T hist β hβ hs hT
  have hφ := aux13_phi_sq hL1 hβ hq₀ hP hH hi hu
  have hcoef := aux13_tree_coefficient hH hT₁ hχ hξ hC₁ (by unfold C₁; linarith) hφ
  let Bn := ENNReal.ofReal aun * ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹)))
  have htree (f : Site → ℝ≥0∞) (hf : eLpNorm f p Measure.count < ⊤) :
      eLpNorm (fun z : Set Site × Site => testedSum f z.1 z.2) (ENNReal.ofReal r)
        (rootedLaw L β) ≤ Bn * eLpNorm f p Measure.count := by
    have hfin' (x : Site) : f x < ⊤ :=
      (eNorm_le_eLpNorm_count f x (ENNReal.ofReal_pos.mpr hp0).ne').trans_lt hf
    refine (tree L (by omega) T hist.1 β hβ hs hT f hfin').trans ?_
    unfold scaledNorm Bn p
    rw [aux13_real_norm hp0 hf, mul_assoc (ENNReal.ofReal aun)]
    exact mul_le_mul' hcoef le_rfl
  have hBg : Bn * eLpNorm g p Measure.count = ENNReal.ofReal aun * N := by
    unfold Bn N scaledNorm p
    rw [aux13_real_norm hp0 hg, mul_assoc]
  have hB : ENNReal.ofReal aref * N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN
  obtain ⟨h2, h3⟩ := aux13_restored hL1 hβ hy hp hr (m := m) le_rfl hn1 g hg hB hbn htree
  have hsus : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [hsus, hBg] at h2 h3
  refine ⟨hMg, hΛ, (ref g hfin hsm hsupp).trans hA1, h2.trans ?_, h3.trans ?_,
    aux13_pairing hχ hξ g hN hΛA hΛAΛ hF hV0 hVs hpair⟩
  · rw [← aux13_final2 hΛ0 hχ.le hMg.le hn1]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hA1 _)) hA2
  · rw [← aux13_final3 hΛ0 hχ.le]
    exact mul_le_mul' le_rfl hA2

end Z6
