module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ThreeMarkProductProfileAux
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Assembly.PhiBounds

/-! # Three-mark product profile on the stopped interval -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1203

theorem three_mark_product_profile_of_inputs_v2
    (h_three_mark_normalized_evolution_bound : ∀ (MZ : ℝ),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤ ENNReal.ofReal MZ →
        ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
          (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
        let denom (b : ℝ≥0) := ∏ i, phi L b (k i)
        let ratio (b : ℝ) := Q b.toNNReal / (denom b.toNNReal : ℂ)
        Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
          (rootedLaw L β) ∧
        (∀ i, markVariance L β (k i) < ⊤) ∧
        ∃ D : ℂ, HasDerivWithinAt ratio (((derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) : ℝ) : ℂ) * D)
          (Set.Ici 0) (β : ℝ) ∧
          ‖D‖ ≤ C * (|vRate L β| + ∑ i, Real.sqrt ((markVariance L β (k i)).toReal)) / denom β)
    (_h_marked_kernel_displacement_second_moment : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let m z := ‖latticeEuclid z‖ ^ 2 * markedKernel L β z
        Summable m ∧ (∑' z, m z) ≤ 4 * xiSqReal L β / flowV L β ∧
        ∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (markedKernel L β z : ℂ) • mFourier z θ) ∧
          0 ≤ 1 - (markedKernelHat L β θ).re ∧
          1 - (markedKernelHat L β θ).re ≤ 2 * torusFreqNorm θ ^ 2 * xiSqReal L β / flowV L β)
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntrySigmaFourthMoment Cσ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let d := flowLambda L β
        let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
        let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
        |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
        ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let ψ := F22.psiAtFrequency L β
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) := by
  -- Spatial tail control replaces the displacement estimate at the initial time.
  obtain ⟨Cm, hCm, Nm, moments⟩ :=
    h_stopped_normalized_volume_moments 3 δ M c₀ K K' hc₀ hc₀₁
  let Z := max Cm (K' 3)
  have hZ : 0 < Z := hCm.trans_le (le_max_left _ _)
  obtain ⟨D, hD, evol⟩ := h_three_mark_normalized_evolution_bound Z
  obtain ⟨P, hP, Np, scalar⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨τu, hτu, unmarkedAll⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, _, _, W, hW, _, _, Nw, window⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  refine ⟨min 1 τu, lt_min one_pos hτu, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨U, hU, Nu, unmarked⟩ := unmarkedAll τe hτe (le_min_iff.mp hτ).2 Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let A := max P Cop
  have hA : 0 < A := hP.trans_le (le_max_left _ _)
  let B := (3 * A) ^ 3
  have hB : 0 < B := by unfold B; positivity
  let E := 24 * Z ^ (1 / 2 : ℝ)
  have hE : 0 < E := by unfold E; positivity
  let C := 20 * D * B
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨Ns, small⟩ := Auxiliary269.exists_entryJ_small hc₀
    (show 0 < min 1 (min ((1 / (8 * W)) ^ 2) ((c₀ / 2) ^ 2)) by positivity)
  refine ⟨8 * C + (E + 6) * B + 3 * U, by positivity, Nm + Np + Nu + Nw + Ns + 1, ?_⟩
  intro L hN T standing t ht ht0 htT d Ω ψ k hk hr Q
  have H := standing.1
  have hop := standing.2.2.2.2.1
  have hL : 1 ≤ L := by omega
  have hs0 := Auxiliary269.one_le_entryS0 hL
  have hhalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hs0, ht0]
  obtain ⟨_, win, all_hist⟩ := window L (by omega) T H
  obtain ⟨_, _, _, history, s, hst, hs0', he⟩ := win t ht ht0 htT
  rw [one_mul] at he
  have htime : flowTime L t - flowTime L s = Real.log (1 / d) := by
    rw [he]; unfold d; ring
  have ht' := (all_hist t ht hhalf htT).1
  obtain ⟨_, hd, hξ, _⟩ := Auxiliary269.stopped_facts hL ht ht'
  change 0 < d at hd
  obtain ⟨hd1, hsmall⟩ := le_min_iff.mp
    ((Auxiliary269.lambda_le_of_stopped hL H ht ht0 htT).2.trans (small L (by omega) hL))
  change d ≤ 1 at hd1
  obtain ⟨hW', hscale⟩ := small_scale hW hc₀ hd hd1 (le_min_iff.mp hsmall).1
    (le_min_iff.mp hsmall).2
  have hcrit (y : ℝ≥0) (hy : y ≤ t) : (y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hy).trans_lt ht
  have hmono (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :
      flowTime L s ≤ flowTime L y ∧ flowTime L y ≤ flowTime L t :=
    ⟨Auxiliary269.time_mono hy.1 (susceptibility_lt_top (hcrit y hy.2)).ne,
      Auxiliary269.time_mono hy.2 (susceptibility_lt_top ht).ne⟩
  have bounds (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :=
    all_hist y (hcrit y hy.2) (hs0'.trans (hmono y hy).1) ((hmono y hy).2.trans htT)
  have hist (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :=
    history y hy.2 (by
      rw [one_mul]
      exact (sub_le_sub_left (hmono y hy).1 _).trans htime.le)
  have rad (y : ℝ≥0) (hy : y ∈ Set.Icc s t) (i : Fin 3) :=
    radii hd hd1 hξ (hmono y hy).2
      ((le_abs_self _).trans ((hist y hy).2.2.1.trans hW')) (k i) (hr i)
  -- At entry use the calibrated moment, afterwards use the stopped one.
  have mom (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :
      volumeBiased L y (fun A => ENNReal.ofReal (normalizedVolume L y A) ^ 2) ≤ ENNReal.ofReal Z := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow (hcrit y hy.2)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (flowTime L y) (entryS0 L) with h | h
    · obtain ⟨_, _, _, _, _, _, _, hm⟩ := H.2 y (hcrit y hy.2) (hs0'.trans (hmono y hy).1) h
      exact (hm 3 (by decide)).trans (le_max_right _ _)
    · exact (moments L (by omega) T H y (hcrit y hy.2) h ((hmono y hy).2.trans htT) 3
        (by decide) le_rfl).2.1.trans (le_max_left _ _)
  have evo (y : ℝ≥0) (hy : y ∈ Set.Icc s t) := evol L hL y (hcrit y hy.2) (by
    have hm := mom y hy
    have hz : ∀ A, 0 ≤ normalizedVolume L y A := fun A =>
      div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal (by
        simpa using hcrit y hy.2)))
    simp_rw [ENNReal.ofReal_pow (hz _)]
    exact hm) k hk
  have hs : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  have htmem : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  refine ⟨(evo t htmem).1, ?_⟩
  let p (y : ℝ≥0) := ∏ i, phi L y (k i)
  have hphi (y : ℝ≥0) (hy : y ∈ Set.Icc s t) (i : Fin 3) : 0 < phi L y (k i) := by
    have h := phi_bounds hL (hcrit y hy.2) (k i)
    exact h.2.2.1.trans_le h.2.2.2
  have hp (y : ℝ≥0) (hy : y ∈ Set.Icc s t) : 0 < p y :=
    Finset.prod_pos (fun i _ => hphi y hy i)
  have hscalar := scalar L (by omega) T H (Auxiliary1191.entry_sigma hL H)
  have hi (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :
      (p y)⁻¹ ≤ B * d ^ (-(6 / 1000000 : ℝ)) := by
    refine denom_inv hd _ (hphi y hy) (fun i => ?_)
    have r := (rad y hy i).1
    have hlo := hs0'.trans (hmono y hy).1
    have hlam : flowLambda L y ≤ c₀ * Real.sqrt d := (hist y hy).1.trans hscale
    rcases le_total (flowTime L y) (entryS0 L) with h | h
    · have hj := le_of_mul_le_mul_left ((H.2 y (hcrit y hy.2) hlo h).2.1.trans hlam) hc₀
      have hprof := (hop y (hcrit y hy.2) (by linarith only [hs0, hlo]) h).2.2.1 (k i)
        (in_range hd hd1 (entryJ_pos hL) hj r)
      exact inverse_bound hd hd1 (hphi y hy i) r hprof.2.1 hprof.2.2.1 (le_max_right _ _)
    · have hl := (Auxiliary269.stopped_facts hL (hcrit y hy.2) (bounds y hy).1).2.1
      have hl' := hlam.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc₀₁)
      have hprof := (hscalar y (hcrit y hy.2) h ((hmono y hy).2.trans htT) (k i)
        (in_range hd hd1 hl hl' r)).2.2.2
      exact inverse_bound hd hd1 (hphi y hy i) r hprof.1 hprof.2.1 (le_max_left _ _)
  let F (x : ℝ) := Q x.toNNReal / (p x.toNNReal : ℂ)
  have hvar : ‖Q t / (p t : ℂ) - Q s / (p s : ℂ)‖ ≤ C * d ^ (1 / 4 : ℝ) * Real.log (1 / d) := by
    have hder (y : ℝ≥0) (hy : y ∈ Set.Icc s t) :
        0 < flowG L y ∧ ∃ D' : ℂ, HasDerivWithinAt F
          ((derivWithin (flowTime L) (Set.Ici 0) (y : ℝ) : ℝ) * D') (Set.Ici 0) (y : ℝ) ∧
            ‖D'‖ ≤ C * d ^ (1 / 4 : ℝ) := by
      have hl := (Auxiliary269.stopped_facts hL (hcrit y hy.2) (bounds y hy).1).2.1
      obtain ⟨D', hder', hn⟩ := (evo y hy).2.2
      refine ⟨(mul_pos hc (Real.rpow_pos_of_pos hl _)).trans_le (bounds y hy).2.2.2.1,
        D', hder', hn.trans ?_⟩
      exact slope hd hd1 hD hB (hp y hy) (hi y hy)
        (rate hL H (hcrit y hy.2) (bounds y hy).1 (hs0'.trans (hmono y hy).1)
          ((hmono y hy).2.trans htT) hd hd1 (hist y hy).1 k)
    simpa only [F, Real.toNNReal_coe, htime] using variation hst ht (F := F) hder
  have hstart (i : Fin 3) := (rad s hs i).2 htime
  have hξs := (Auxiliary269.stopped_facts hL (hcrit s hst) (bounds s hs).1).2.2.1
  have hq : p t ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hphi t htmem i).le)
    (fun i _ => (phi_bounds hL ht (k i)).2.1)
  refine combine hd hd1 hC hB hE (hp s hs) (hp t htmem) hq (hi s hs)
    (initial_mark (hcrit s hst) hξs hZ (mom s hs) hd k hstart)
    (initial_product hL (hcrit s hst) hd hd1 k hstart) hvar ?_
  rw [mul_assoc]
  refine final_product hL ht k (fun i => ?_)
  have he' := (unmarked L (by omega) T standing t ht ht0 htT (k i) (hr i)).2.2.1
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans he')

end Z6

end
