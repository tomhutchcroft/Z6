module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
import Z6.Assembly.AttachmentNormalization
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Proofs.MarkedEnergyCenteredForcingAux

/-! # Centered forcing at a first crossing -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped ContDiff

namespace Z6

open Auxiliary2964

set_option linter.unusedVariables false in
theorem marked_energy_centered_forcing_of_inputs_v2
    (h_even_kernel_four_vertex_test : ∀ (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2)
    (h_two_point_fourier_energy_feedback : ∀ (Cb Ce : ℝ) (hCe : 0 < Ce)
    (p : ℝ) (hp : 3 < p) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
      let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
      let H := Real.log (1 / flowLambda L β)
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal Cₚ * (1 + ENNReal.ofReal (H ^ 4) * J))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun cfg A =>
        ∑' C : {C : Set Site // C ∈ clusters cfg ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_marked_energy_cutoff_reduction : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    Integrable (fun θ => e β θ * (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
    Integrable (fun θ => timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2)
      (nuMeasure L β) ∧
    markedSquareIntegral L β ≤ C₀ + I β ∧
    |∫ θ, timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β| ≤
      C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
    ∀ θ : UnitAddTorus (Fin 6), R β ≤ torusFreqNorm θ * corrLength L β →
      (markedKernelHat L β θ).re ≤ C * flowLambda L β ^ (3 / 5 - ε))
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8),
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (βe : ℝ≥0), βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
    let g := fun x : (Fin 6 → ℤ) => (∫ θ : UnitAddTorus (Fin 6),
      ((e β θ * (markedKernelHat L β θ).re : ℝ) : ℂ) * conj (mFourier x θ)).re
    let centered := fun A : Finset (Fin 6 → ℤ) => (attachRate L β 1 A - 1) *
      (corrLength L β ^ 6 * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, g (x - y)) /
        zetaReal L β)
    let F := fun θ => e β θ * (markedKernelHat L β θ).re * c θ
    Integrable F (nuMeasure L β) ∧
    (∫ θ, F θ ∂nuMeasure L β) = volumeBiasedReal L β (finLift centered) ∧
    ∀ (A : ℝ), I β = A →
    (∀ b : ℝ≥0, βe ≤ b → b < β → I b < A) →
      |∫ θ, F θ ∂nuMeasure L β| ≤
        C * (Real.log (1 / flowLambda L β)) ^ 2 * flowLambda L β ^ (1 / 2 - 13 * (2 / 7 + 8 * δ) / 8) *
          Real.sqrt A * Real.sqrt (1 + A) := by
  classical
  let p : ℝ := 13 / 4
  have hp : 3 < p := by norm_num [p]
  have hp₄ : p ≤ 4 := by norm_num [p]
  let θ₀ : ℝ := 2 / 7 + 8 * δ
  obtain ⟨Cv, hCv, Lv, hvertex⟩ := h_even_kernel_four_vertex_test p hp hp₄ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lc, hlc⟩ := Auxiliary269.exists_entryJ_small hc₀ (Real.exp_pos (-1))
  obtain ⟨Le, hle⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (4 * Cb))
  obtain ⟨cg, hcg, Lg, hg⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1 hδ
  obtain ⟨τe₀, hτe₀, hcutoff⟩ :=
    h_marked_energy_cutoff_reduction ε hε hεsmall η hη hη₀ hη₁ hη01 Cb CopAbs δ M c₀ K K' hδ hc₀
      hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₀, hC₀, _, _, Lk, hcut⟩ := hcutoff τe hτe hτle Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  let Ce' : ℝ := max Ce (max Cweak 1)
  have hCe' : 0 < Ce' := hCe.trans_le (le_max_left _ _)
  have hCeCe' : Ce ≤ Ce' := le_max_left _ _
  have hCwCe' : Cweak ≤ Ce' := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨Cp, hCp, Lp, hfeedback⟩ :=
    h_two_point_fourier_energy_feedback Cb Ce' hCe' p hp δ M c₀ K K' hc₀ hc₀1
  let Q := max CI C₀
  let D := 1 + Q
  have hQ : 0 ≤ Q := hC₀.le.trans (le_max_right _ _)
  have hD : 0 < D := by dsimp [D]; linarith
  let C := Cv * (cg ^ 2 / 4) ^ (-p / 4) * Real.sqrt (Cp * (D + 1))
  refine ⟨C, by dsimp [C]; positivity, max 1 (max Lv (max Lp (max Lw (max Lc (max Le (max Lg Lk)))))), ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := by omega
  have hLv : Lv ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hLw : Lw ≤ L := by omega
  have hLc : Lc ≤ L := by omega
  have hLe : Le ≤ L := by omega
  have hLg : Lg ≤ L := by omega
  have hLk : Lk ≤ L := by omega
  intro T hstand β hβ hs hT βe hβe hfour hbelow hmono hbd R e I c g centered F
  have hist := hstand.1
  have hearly := hstand.2.1
  have henergy := hstand.2.2.1
  have hweak : EntryWeakThreeHalves Cb Ce' L := fun b hb h1 h2 =>
    (hstand.2.2.2.1 b hb h1 h2).trans (ENNReal.ofReal_le_ofReal hCwCe')
  have hbd' : ∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce' / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L := by
    intro b h1 h2 h3
    obtain ⟨a1, a2, a3, a4, a5⟩ := hbd b h1 h2 h3
    have hpos : 0 < flowLambda L b := (mul_pos hc₀ (entryJ_pos hL1)).trans_le a4
    exact ⟨a1, a2, a3.trans (div_le_div_of_nonneg_right hCeCe' hpos.le), a4, a5⟩
  have hCb : Cb * entryR L ≤ entryS0 L / 4 := by
    have hlog := hle L hLe
    have hR := one_le_entryR hL1
    have hR' : 4 * Cb ≤ entryR L := by rw [entryR_eq]; linarith
    unfold entryS0
    nlinarith only [mul_le_mul_of_nonneg_right hR' (show 0 ≤ entryR L from by linarith)]
  have hs₀half : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (sq_nonneg _)).trans hs
  have hwin := (hwindow L hLw T hist).2.2 β hβ hs₀half hT
  have hfacts := Auxiliary269.stopped_facts hL1 hβ hwin.1
  let d := flowLambda L β
  let H := Real.log (1 / d)
  have hd : 0 < d := hfacts.2.1
  have hξ := hfacts.2.2.1
  have hsmall := hlc L hLc hL1
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hdsmall : d ≤ Real.exp (-1) := (Auxiliary269.lambda_le_of_stopped hL1 hist hβ hs hT).2.trans hsmall
  have hH : 1 ≤ H := by
    have hh := Real.log_le_log hd hdsmall
    rw [Real.log_exp] at hh
    dsimp [H]
    rw [one_div, Real.log_inv]
    linarith
  have hG : cg * flowLambda L β ^ θ₀ ≤ flowG L β := hg L hLg T hist β hβ hs hT
  have hGpos : 0 < flowG L β := (mul_pos hcg (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hmean := (attachment_normalization hL1 hβ).2.2.2.1
  let f : Freq → ℝ := fun k => e β k * (markedKernelHat L β k).re
  have he : Continuous (e β) :=
    (hη.continuous.comp ((Auxiliary431.freq_cont.mul_const _).div_const _)).pow 2
  have hf : Continuous f := he.mul (Auxiliary431.q_cont hβ)
  have hg' : g = inverseReal f := funext fun x => (inverseReal_def f x).symm
  have hInv : Integrable F (nuMeasure L β) ∧
      (∫ k, F k ∂nuMeasure L β) = volumeBiasedReal L β (finLift centered) := by
    simpa only [F, centered, hg', c, f] using centered_inversion hL1 hβ hGpos hf
  refine ⟨hInv.1, hInv.2, ?_⟩
  intro A hIA hcross
  have he01 (k : Freq) : 0 ≤ e β k ∧ e β k ≤ 1 := by
    obtain ⟨hz, ho⟩ := hη01 (torusFreqNorm k * corrLength L β / R β)
    exact ⟨sq_nonneg _, by simpa only [e, one_pow] using pow_le_pow_left₀ hz ho 2⟩
  have hcur := hcut L hLk T hstand β hβ hs hT
  have hA : 0 ≤ A := by
    rw [← hIA]
    exact integral_nonneg fun k => mul_nonneg (he01 k).1 (sq_nonneg _)
  have heL2 : (∫ k, f k ^ 2 ∂nuMeasure L β) ≤ A := by
    rw [← hIA]
    refine integral_mono ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      hcur.1 ?_
    intro k
    change f k ^ 2 ≤ e β k * (markedKernelHat L β k).re ^ 2
    rw [show f k ^ 2 = e β k ^ 2 * (markedKernelHat L β k).re ^ 2 by simp [f, mul_pow]]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg (he01 k).1 (sub_nonneg.mpr (he01 k).2)]) (sq_nonneg _)
  have hJ : (1 + ⨆ b : {b : ℝ≥0 // βe ≤ b ∧ b ≤ β},
      ENNReal.ofReal (markedSquareIntegral L b.1)) ≤ ENNReal.ofReal (D * (1 + A)) := by
    refine first_crossing_past_sup hA hQ I hIA hcross ?_ ?_
    · intro b heb hbβ hbelow'
      have hb : (b : ℝ≥0∞) < criticalIntensity L :=
        (show (b : ℝ≥0∞) ≤ (β : ℝ≥0∞) by exact_mod_cast hbβ).trans_lt hβ
      have ht := Auxiliary269.time_mono heb (susceptibility_lt_top hb).ne
      exact (henergy b hb (hCb.trans (hfour.trans ht)) hbelow'.le).2.trans (le_max_left _ _)
    · intro b hbβ hstop
      have hb : (b : ℝ≥0∞) < criticalIntensity L :=
        (show (b : ℝ≥0∞) ≤ (β : ℝ≥0∞) by exact_mod_cast hbβ).trans_lt hβ
      have ht := (Auxiliary269.time_mono hbβ (susceptibility_lt_top hβ).ne).trans hT
      exact ((hcut L hLk T hstand b hb hstop ht).2.2.1).trans
        (add_le_add_left (le_max_right _ _) _)
  have hηbound : eta1 L β ≤ ENNReal.ofReal d := by
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hηsum := (hist.1.2.2.2 β β.coe_nonneg hβ' hs₀half hT).2.2.2.1
    simpa only [Real.toNNReal_coe] using (show eta1 L (β : ℝ).toNNReal ≤ _ from
      (le_self_add.trans le_self_add).trans hηsum)
  have hf₀ (k : Freq) : 0 ≤ f k := mul_nonneg (he01 k).1 (Auxiliary431.q_nonneg hL1 hβ k)
  have hbound := centered_forcing_from_test hβ hf hf₀ hξ hA hD hCp hCv hcg heL2 hd hH
    hwin.1 hG hwin.2.2.2.2.1 hmean hηbound hJ
    (hfeedback L hLp T hist hearly hweak β hβ hs hT βe hβe hfour hbelow hmono hbd')
    (hvertex L hLv T hist β hβ hs hT)
  rw [hInv.2]
  simpa only [centered, hg', C, p, θ₀] using hbound

end Z6

end
