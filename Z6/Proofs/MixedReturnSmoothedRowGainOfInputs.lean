module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.MixedReturnSmoothedRowGainOfInputsAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.StoppedHistoryAvailability
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law

/-!
# Mixed return: the smoothed row gain, conditional on its inputs

The bound `√(V R₂²) ≤ C λ^(1/20)` follows from `B ≤ M` and `G < λ^(11/40)`. The row bound of the
smoothed test `low = S * p_v` is the refined branch of `dyadic_earlier_row_rate` at the radius `R₂ =
λ^(-9/40)`: the transform of `low` vanishes beyond `R₂` (transform of a convolution), its polynomial
test-class norms are bounded by the arm norms of `p_v` (Young), and its `(q₀/2)` scaled norm loses
at most `λ^(-ε/2)` for `q₀` close to three. The envelope on the lookback is split at `s₀`: the
window never drops below `s₀/2` (history availability), on `[s₀/2, s₀)` the floored clauses of the
entry-history envelope apply and on `[s₀, t]` those of the final envelopes; both are absorbed into
the polynomial envelope once the coupling is small, since the radius `n R₂` is compared with the
local coupling through the history comparisons and the entry history. The hypotheses
`earlier_exploration_rate_and_refinement` and `exploration_kernel_polynomial_bounds` are not used.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
theorem mixed_return_smoothed_row_gain_of_inputs
    (h_earlier_exploration_rate_and_refinement : ∀ (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (η P A : ℝ)
    (hη : 0 < η) (hP : 0 < P) (hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      (∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (C * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * flowLambda L β ^ P)) ∧
      (∀ ε Cₑ : ℝ, 0 < ε → 0 < Cₑ → 6 < q₀ * (2 - ε) →
        ∃ n : ℕ, m ≤ (n : ℝ) ∧
        ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cr * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
              Real.sqrt (flowV L β * R ^ 2)) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (Cr * flowLambda L β ^ P)))
    (h_final_fourier_envelopes_and_contraction : ∀ (ς R : ℝ) (hς : 0 < ς) (hR : 0 < R) (τ C₀ : ℝ) (hτ : 0 < τ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        ∀ θ : UnitAddTorus (Fin 6),
        let w := torusFreqNorm θ * corrLength L β
        let q := (markedKernelHat L β θ).re
        let φ := phi L β θ
        (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
        (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
        (w ≤ R * d ^ (-(9/40) : ℝ) →
          q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) ∧
        (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
        (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)) ∧
        ∀ N : Set (Fin 6 → ℤ) → ℂ,
          IsCovariant θ N →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
            (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
          clusterInner L β (fourierMark θ) N = 0 →
          let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
          A ≤ ENNReal.ofReal d →
          volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
            ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
    (h_dyadic_earlier_row_rate : ∀ (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ η : ℝ, 0 < η ∧
    ∀ M : ℝ,
    ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∀ ς : ℝ, 0 < ς →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ Cenv : ℝ, 0 < Cenv →
    ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          u ≤ 1/2 → ∀ (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
          ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
            (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-kg)) →
          let main := ENNReal.ofReal (C * d ^ (-ε) * G * u) *
            scaledNorm L β (ENNReal.ofReal (q₀/2)) g
          normRow i g ≤ main + ENNReal.ofReal (C * d ^ P) ∧
          ∀ R : ℝ, 1 ≤ R → q₀*(2-ς) > 6 →
            V * R ^ 2 ≤ 1 →
            (∀ θ, R < torusFreqNorm θ * ξ → ∑' x, (g x : ℂ) • mFourier x θ = 0) →
            (∀ s ∈ Set.Icc x₀ χ, ∀ θ, let w := torusFreqNorm θ * corrLength L (atχ s)
              w ≤ n * R →
                phi L (atχ s) θ ≤ Cenv * (1+w) ^ (-2+ς) ∧
                (markedKernelHat L (atχ s) θ).re ≤ Cenv * (1+w) ^ (-4+2*ς)) →
            normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P))
    (h_common_boundary_bulk_arm_norms : ∀ (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let v₀ := d ^ k
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc (v₀*χ) χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
          let pv (v : ℝ) (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L (atχ (v*χ)) (x-z)
          let rawBulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
            (cMix * Real.log (1 / flowLambda L (atχ (v*χ))) ^ 4 * markedKernel L (atχ (v*χ)) x)
          let bulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
            (pv v x * cMix * Real.log (1 / flowLambda L (atχ (v*χ))) ^ 4 / v)
          let distal (j : Fin 2) (x : Fin 6 → ℤ) := ∑' z, bulk z * ENNReal.ofReal (qPart j β (x-z))
          let Φ (v : ℝ) (j : Fin 2) (x : Fin 6 → ℤ) := ξ ^ 6 * pv v x * (distal j x).toReal
          (∑' x, rawBulk x) < ⊤ ∧ (∑' x, bulk x) < ⊤ ∧
          (∀ j, (∑' x, distal j x) < ⊤) ∧
          (∀ p : ℝ, |p-3/2| ≤ η →
            max (scaledNorm L β (ENNReal.ofReal p) (fun x => (rawBulk x).toReal))
                (scaledNorm L β (ENNReal.ofReal p) (fun x => (bulk x).toReal)) ≤
              ENNReal.ofReal (C * Real.log (1/d) ^ 5 * d ^ (-k * |2-3/p|))) ∧
          (∀ j, scaledNorm L β (if j = 0 then ⊤ else 6) (fun x => (distal j x).toReal) ≤
            ENNReal.ofReal (C * d ^ (-ε) * h j)) ∧
          ∀ v ∈ Set.Icc v₀ 1,
            (∀ p ∈ Set.Icc (1 : ℝ) 2, scaledNorm L β (ENNReal.ofReal p) (pv v) ≤
              ENNReal.ofReal (C * v ^ (3/p-2))) ∧
            ∀ j, scaledNorm L β 1 (Φ v j) ≤ ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j)) ∧
              ∀ q₀ ∈ Set.Icc (3 : ℝ) (3+η), scaledNorm L β (ENNReal.ofReal (q₀/2)) (Φ v j) ≤
                ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j-1)))
    (h_exploration_kernel_polynomial_bounds : ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_entry_early_rows_boundary_and_mixed_return_envelope : ∀ (W cSrc ς τ wide C₀ : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ)
    (hwide : 0 < wide) (hC₀ : 0 < C₀),
    ∃ Cb C radius a : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let row (θ : UnitAddTorus (Fin 6)) :=
        volumeBiased L β (fun A => ENNReal.ofReal
          (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
      let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
        ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
      (entryS0 L / 2 ≤ flowTime L β →
        ∀ θ : UnitAddTorus (Fin 6),
          (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
            radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
            ‖markRayleigh L b θ‖ ≤ τ) ∧
          (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
          phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
          (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
            (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧
            phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς))))
    (cSrc ε : ℝ) (hc : 0 < cSrc) (hε : 0 < ε) (Cₛ : ℝ) (hCₛ : 0 < Cₛ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let k : ℝ := 48
        let m : ℕ := 100000
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          ∀ v ∈ Set.Icc (d ^ k) 1,
            let bv := atχ (v*χ)
            let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
            G < d ^ (11/40 : ℝ) → d ^ (8/25 : ℝ) ≤ v → u ≤ 1/2 →
            let R₂ := d ^ (-(9/40) : ℝ)
            ∀ S : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ S x) → Summable S → ∑' x, S x = 1 →
              (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (S x : ℂ) • mFourier x θ = 0) →
              (∀ θ, ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖ ≤
                Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2)) →
              let low (x : Fin 6 → ℤ) := ∑' z, S z * pv (x - z)
              Real.sqrt (V * R₂ ^ 2) ≤ C * d ^ (1/20 : ℝ) ∧
              ∀ j : Fin 2, normRow j low ≤ ENNReal.ofReal (C * d ^ (-ε) * G * u * d ^ (1/20 : ℝ)) := by
  -- choices before `τe₀`
  obtain ⟨η, hη, h58a⟩ := h_dyadic_earlier_row_rate 48 cSrc (by norm_num) hc 100000 (by norm_num)
    (ε / 2) (by positivity) 50 1 (by norm_num) one_pos Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  set r : ℝ := min (min (η / 2) ε) 1 with hr
  have hr0 : 0 < r := lt_min (lt_min (by positivity) hε) one_pos
  have hrη : r < η := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := min_le_right _ _
  set q₀ : ℝ := 3 + r with hq₀
  set ς : ℝ := min ((q₀ - 3) / q₀) (1 / 20) with hςdef
  have hς0 : 0 < ς := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hς20 : ς ≤ 1 / 20 := min_le_right _ _
  have hq6 : q₀ * (2 - ς) > 6 := by
    have h1 : ς ≤ (q₀ - 3) / q₀ := min_le_left _ _
    have h2 : q₀ * ς ≤ q₀ - 3 := by
      rw [le_div_iff₀ (by linarith)] at h1; linarith
    nlinarith
  obtain ⟨τ58, hτ58, h58b⟩ := h58a M q₀ (by linarith) (by linarith) ς hς0
  obtain ⟨τff, hτff, hffa⟩ := h_final_fourier_envelopes_and_contraction ς 1 hς0 one_pos 1 1
    one_pos one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨Cb₀, Cen, rad, aen, -, hCen, -, -, Len, -, hEnv⟩ :=
    h_entry_early_rows_boundary_and_mixed_return_envelope 1 1 ς 1 1 1 one_pos one_pos hς0 one_pos
      one_pos one_pos
  obtain ⟨Ccb, ηcb, hCcb, -, Lcb, hcb⟩ := h_common_boundary_bulk_arm_norms 48 1 1 (by norm_num)
    one_pos one_pos δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨csw, hcsw, Ct, -, Cw, -, Ca, -, Lsw, hsw⟩ :=
    stopped_scale_window 48 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cav, -, Lav, hav⟩ := stopped_history_availability 48 (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨min τ58 τff, lt_min hτ58 hτff, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cff, hCff, Lff, hff⟩ := hffa τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  set Cenv : ℝ := 2 * (Cen + Cff) with hCenv
  obtain ⟨n, hn, C58, hC58, L58, h58⟩ := h58b τe hτe (hτe'.trans (min_le_left _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI
    Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst Cenv (by rw [hCenv]; positivity)
  set A : ℝ := (n : ℝ) * (2 / c₀) with hA
  have hn1 : (1 : ℝ) ≤ n := by
    have : (100000 : ℕ) ≤ n := hn
    exact_mod_cast (show 1 ≤ n by omega)
  have hA1 : 1 ≤ A := by
    have : 2 ≤ 2 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
    nlinarith
  have hA0 : 0 < A := by linarith
  -- smallness of the entry scale
  have hx0 : Tendsto (fun L => entryJ L / c₀) atTop (𝓝 0) := by
    simpa using Auxiliary603.tendsto_entryJ.div_const c₀
  have hxr : ∀ p : ℝ, 0 < p → Tendsto (fun L => (entryJ L / c₀) ^ p) atTop (𝓝 0) := by
    intro p hp
    simpa [Real.zero_rpow hp.ne'] using hx0.rpow_const (Or.inr hp.le)
  have ev1 : ∀ᶠ L in atTop, entryJ L / c₀ ≤ 1 := hx0.eventually (eventually_le_nhds one_pos)
  have ev2 : ∀ᶠ L in atTop, (entryJ L / c₀) ^ (1 / 40 : ℝ) ≤ 1 / (16 * A ^ 4) :=
    (hxr _ (by norm_num)).eventually (eventually_le_nhds (by positivity))
  have ev3 : ∀ᶠ L in atTop, (entryJ L / c₀) ^ (1 / 10 : ℝ) ≤ 1 / (M ^ 2 + 1) :=
    (hxr _ (by norm_num)).eventually (eventually_le_nhds (by positivity))
  have ev4 : ∀ᶠ L in atTop, entryJ L / c₀ ≤ 1 / (3 * Ccb) :=
    hx0.eventually (eventually_le_nhds (by positivity))
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨|M| + C58 * Ccb * |M| + C58 / csw + 1, by positivity,
    max (max (max L58 Lff) (max Len Lcb)) (max (max Lsw Lav) (max L1 1)), ?_⟩
  intro L hL T hES β hβc hs0 hT G χ V d ξ k m qPart x₀ atχ hatχ H τ coeff source factor good err
    herrm herr z hz u block mass ρ normRow v hv bv pv hGd hv8 hu R₂ S hS0 hSsum hS1 hSsupp hSlow
    low
  obtain ⟨⟨⟨hL58, hLff⟩, ⟨hLen, hLcb⟩⟩, ⟨⟨hLsw, hLav⟩, ⟨hLL1, hL1'⟩⟩⟩ := by
    simpa only [max_le_iff] using hL
  obtain ⟨hx1, hx40, hx10, hx3⟩ := hL1 L hLL1
  set x := entryJ L / c₀ with hxdef
  have hEH : EntryHistory L δ M c₀ K K' T := hES.1
  have hPB := hEH.1
  have hs00 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hj : 0 < entryJ L := entryJ_pos hL1'
  have hδ1 : δ ≤ 1 := hδ.trans (by norm_num)
  have hsw' := hsw L hLsw T hEH
  obtain ⟨β₀, hβ₀c, hβ₀t⟩ := Auxiliary415.exists_start hL1' hs00
  obtain ⟨-, hl0lo, hl0hi, -⟩ := hEH.2 β₀ hβ₀c (by rw [hβ₀t]; linarith) hβ₀t.le
  have hl0 : 0 < flowLambda L β₀ := lt_of_lt_of_le (mul_pos hc₀ hj) hl0lo
  have lamBound : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L b →
      flowTime L b ≤ T → 0 < flowLambda L b ∧ flowLambda L b ≤ x := by
    intro b hbc h1 h2
    have hrc := (hsw'.1 β₀ hβ₀c hβ₀t b hbc h1 h2).1
    simp only at hrc
    obtain ⟨hp, hle⟩ := Auxiliary2633.lam_le hl0 (by linarith) hδ1 hrc.1
    refine ⟨hp, hle.trans ?_⟩
    rw [hxdef, div_eq_inv_mul]; exact hl0hi
  obtain ⟨hd0', hdx'⟩ := lamBound β hβc hs0 hT
  have hd0 : 0 < d := hd0'
  have hdx : d ≤ x := hdx'
  have hd1 : d ≤ 1 := hdx.trans hx1
  have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos : 0 < χ := chiReal_pos hβc'
  have hGlow : csw * d ≤ G := by
    have h := (hsw'.2.2 β hβc (by linarith) hT).2.2.2.1
    refine le_trans ?_ h
    have : d ≤ d ^ (0.287 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (show (0.287 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left this hcsw.le
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hGlow
  have hB := (hPB.2.2.2 β β.2 hβc' (by linarith) hT).2.2.2.2
  have hV0 : 0 ≤ V := by
    show 0 ≤ flowV L β
    unfold flowV zetaReal
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg hχpos.le) (sq_nonneg _)
  have hsV : Real.sqrt V ≤ |M| * G := by
    have : Real.sqrt V / G ≤ M := hB
    rw [div_le_iff₀ hGpos] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self M) hGpos.le)
  have hR₂ : 0 < R₂ := Real.rpow_pos_of_pos hd0 _
  have hZ : Real.sqrt (V * R₂ ^ 2) ≤ |M| * d ^ (1 / 20 : ℝ) := by
    rw [Real.sqrt_mul hV0, Real.sqrt_sq hR₂.le]
    calc Real.sqrt V * R₂ ≤ |M| * G * R₂ := mul_le_mul_of_nonneg_right hsV hR₂.le
      _ ≤ |M| * d ^ (11 / 40 : ℝ) * R₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGd.le (abs_nonneg M)) hR₂.le
      _ = |M| * d ^ (1 / 20 : ℝ) := by
          show |M| * d ^ (11 / 40 : ℝ) * d ^ (-(9 / 40) : ℝ) = _
          have e : (11 / 40 : ℝ) + -(9 / 40) = 1 / 20 := by norm_num
          rw [mul_assoc, ← Real.rpow_add hd0, e]
  have hCpos : 0 ≤ C58 * Ccb * |M| + C58 / csw := by positivity
  refine ⟨hZ.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M, hCpos])
    (Real.rpow_nonneg hd0.le _)), ?_⟩
  intro j
  -- the smoothed test
  have hpv0 : ∀ y, 0 ≤ pv y := fun y => mul_nonneg (by linarith [hv.1, Real.rpow_nonneg hd0.le k])
    (tsum_nonneg fun w => mul_nonneg (Bridge.interaction_nonneg L w)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hlow0 : ∀ y, 0 ≤ low y := fun y => tsum_nonneg fun w => mul_nonneg (hS0 w) (hpv0 _)
  have hcbv := (hcb L hLcb T hEH β hβc hs0 hT atχ hatχ).2.2.2.2.2 v hv
  have hq₀2 : q₀ / 2 ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hpvq := hcbv.1 (q₀ / 2) hq₀2
  have hpv1 := hcbv.1 1 ⟨le_rfl, by norm_num⟩
  rw [ENNReal.ofReal_one, Auxiliary2110.scaledNormOne hpv0] at hpv1
  have hv1 : v ≤ 1 := hv.2
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hd0 _) hv8
  have hpvm : (∑' y, ENNReal.ofReal (pv y)) ≤ ENNReal.ofReal Ccb := by
    refine hpv1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : v ^ (3 / 1 - 2 : ℝ) = v := by norm_num
    rw [e1]
    calc Ccb * v ≤ Ccb * 1 := mul_le_mul_of_nonneg_left hv1 hCcb.le
      _ = Ccb := mul_one _
  have hpvs : Summable pv := Auxiliary2633.summable_of_tsum_ofReal hpv0
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpvm)
  have hlowm : (∑' y, ENNReal.ofReal (low y)) ≤ ENNReal.ofReal Ccb := by
    rw [← Auxiliary2110.scaledNormOne (L := L) (β := β) hlow0]
    refine le_trans ?_ ((Auxiliary2110.scaledNormOne (L := L) (β := β) hpv0).trans_le hpvm)
    exact Auxiliary2633.scaledNorm_smooth_le L β hS0 hSsum hS1 le_rfl
  have hmass : ((∑' y, ENNReal.ofReal (low y)) + eLpNorm low 2 Measure.count +
      (∑' y, ENNReal.ofReal (normalizedTwoPoint L β y * low y))) ≤
        ENNReal.ofReal (d ^ (-(1 : ℝ))) := by
    refine (Auxiliary2633.test_bound hCcb (Auxiliary2110.normalizedTwoPoint_le_one' hβc) hlow0 hlowm).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg_one, le_inv_comm₀ (by positivity) hd0]
    have : d ≤ 1 / (3 * Ccb) := hdx.trans hx3
    rwa [one_div] at this
  have h58L := h58 L hL58 T hES β hβc hs0 hT atχ hatχ err herrm herr z hz hu j low hlow0 hmass
  have hR1 : 1 ≤ R₂ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  have hVR : V * R₂ ^ 2 ≤ 1 := by
    have h1 : V * R₂ ^ 2 = Real.sqrt (V * R₂ ^ 2) ^ 2 :=
      (Real.sq_sqrt (mul_nonneg hV0 (sq_nonneg _))).symm
    have h2 : (|M| * d ^ (1 / 20 : ℝ)) ^ 2 = M ^ 2 * d ^ (1 / 10 : ℝ) := by
      rw [mul_pow, sq_abs, ← Real.rpow_natCast (d ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul hd0.le]
      norm_num
    have h3 : d ^ (1 / 10 : ℝ) ≤ 1 / (M ^ 2 + 1) :=
      (Real.rpow_le_rpow hd0.le hdx (by norm_num)).trans hx10
    rw [h1]
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hZ 2).trans ?_
    rw [h2]
    calc M ^ 2 * d ^ (1 / 10 : ℝ) ≤ M ^ 2 * (1 / (M ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hlowsupp : ∀ θ, R₂ < torusFreqNorm θ * ξ →
      ∑' y, ((low y : ℝ) : ℂ) • mFourier y θ = 0 := fun θ hθ =>
    Auxiliary2633.hat_smooth_eq_zero hS0 hSsum hpv0 hpvs θ (hSsupp θ hθ)
  -- the envelope on the lookback
  have henv : ∀ s ∈ Set.Icc x₀ χ, ∀ θ, (torusFreqNorm θ * corrLength L (atχ s) ≤ n * R₂ →
      phi L (atχ s) θ ≤ Cenv * (1 + torusFreqNorm θ * corrLength L (atχ s)) ^ (-2 + ς) ∧
      (markedKernelHat L (atχ s) θ).re ≤
        Cenv * (1 + torusFreqNorm θ * corrLength L (atχ s)) ^ (-4 + 2 * ς)) := by
    intro s hs θ hw
    obtain ⟨hbβ, hbχ⟩ := hatχ s hs
    set b := atχ s with hb
    set w := torusFreqNorm θ * corrLength L b with hwdef
    have hw0 : 0 ≤ w := mul_nonneg (by unfold torusFreqNorm; positivity) (Real.sqrt_nonneg _)
    have hbc : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hbβ) hβc
    have hx₀ : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hd0 _) hχpos
    have hspos : 0 < s := lt_of_lt_of_le hx₀ hs.1
    have hft : flowTime L b = Real.log s := by
      show Real.log (chiReal L b) = _; rw [hbχ]
    have hftβ : flowTime L β = Real.log χ := rfl
    have hlog : Real.log x₀ = Real.log χ - 48 * Real.log (1 / d) := by
      show Real.log (d ^ (48 : ℝ) * χ) = _
      rw [Real.log_mul (Real.rpow_pos_of_pos hd0 _).ne' hχpos.ne', Real.log_rpow hd0,
        one_div, Real.log_inv]
      ring
    have hwin : flowTime L β - flowTime L b ≤ 48 * Real.log (1 / flowLambda L β) := by
      rw [hft, hftβ]
      have := Real.log_le_log hx₀ hs.1
      change Real.log χ - Real.log s ≤ 48 * Real.log (1 / d)
      linarith
    obtain ⟨βs, -, hβs2, hβs3⟩ := (hav L hLav T hEH).1 β hβc hs0 hT
    have hbhalf : entryS0 L / 2 ≤ flowTime L b := by
      rw [hft]
      have := Real.log_le_log hx₀ hs.1
      have e : flowTime L βs = Real.log χ - 48 * Real.log (1 / d) := hβs3
      linarith
    have hbT : flowTime L b ≤ T := by
      rw [hft]
      have := Real.log_le_log hspos hs.2
      linarith [show flowTime L β = Real.log χ from rfl]
    have hcmp := (hsw'.2.1 β hβc hs0 hT).2.2.2.1 b hbβ hwin
    simp only at hcmp
    have hdb : flowLambda L b ≤ 2 * d := hcmp.1
    -- the two halves of the window give a scale `σ` with the floored clauses
    have key : ∃ σ Cσ : ℝ, 0 < σ ∧ σ ≤ x ∧ c₀ / 2 * σ ≤ d ∧ 0 ≤ Cσ ∧ 2 * Cσ ≤ Cenv ∧
        phi L b θ ≤ Cσ * ((1 + min w (σ ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + σ ^ 2) ∧
        (markedKernelHat L b θ).re ≤ Cσ * ((1 + w) ^ (-4 + ς) + σ ^ (1 - ς)) := by
      by_cases hcase : entryS0 L ≤ flowTime L b
      · obtain ⟨hσ0, hσx⟩ := lamBound b hbc hcase hbT
        have hffb := hff L hLff T hES b hbc hcase hbT θ
        refine ⟨flowLambda L b, Cff, hσ0, hσx, ?_, hCff.le, by rw [hCenv]; linarith, hffb.2.1,
          hffb.1⟩
        have h1 : c₀ / 2 * flowLambda L b ≤ 1 / 2 * flowLambda L b :=
          mul_le_mul_of_nonneg_right (by linarith) hσ0.le
        linarith
      · have hcase' : flowTime L b < entryS0 L := not_le.1 hcase
        have hEnvb := hEnv L hLen b hbc (by linarith) hcase'.le hbhalf θ
        obtain ⟨-, hlo, -⟩ := hEH.2 b hbc hbhalf hcase'.le
        refine ⟨entryJ L, Cen, hj, le_div_self hj.le hc₀ hc₀₁, ?_, hCen.le, by rw [hCenv]; linarith,
          hEnvb.2.2.1, hEnvb.2.1⟩
        linarith
    obtain ⟨σ, Cσ, hσ0, hσx, hσd, hCσ, hCσenv, hφσ, hqσ⟩ := key
    have hwA : w ≤ A * σ ^ (-(9 / 40) : ℝ) := by
      calc w ≤ n * R₂ := hw
        _ ≤ n * (2 / c₀ * σ ^ (-(9 / 40) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Auxiliary2633.radius_le hσ0 hc₀ hc₀₁ hσd) (by positivity)
        _ = A * σ ^ (-(9 / 40) : ℝ) := by rw [hA]; ring
    have hσs : σ ^ (1 / 40 : ℝ) * (16 * A ^ 4) ≤ 1 := by
      have := (Real.rpow_le_rpow hσ0.le hσx (by norm_num : (0 : ℝ) ≤ 1 / 40)).trans hx40
      rwa [le_div_iff₀ (by positivity)] at this
    obtain ⟨h1, h2⟩ := Auxiliary2633.env_real hCσ hσ0 hA1 hσs hς0 hς20 hw0 hwA hφσ hqσ
    have hp1 : 0 ≤ (1 + w) ^ (-2 + ς) := Real.rpow_nonneg (by linarith) _
    have hp2 : 0 ≤ (1 + w) ^ (-4 + 2 * ς) := Real.rpow_nonneg (by linarith) _
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hCσenv hp1),
      h2.trans (mul_le_mul_of_nonneg_right hCσenv hp2)⟩
  have href := h58L.2 R₂ hR1 hq6 hVR hlowsupp henv
  -- closing
  obtain ⟨he, he'⟩ := Auxiliary2633.exp_bound hr0 hrε hq₀
  have hY : Ccb * v ^ (3 / (q₀ / 2) - 2) ≤ Ccb * d ^ (-(ε / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCcb.le
    calc v ^ (3 / (q₀ / 2) - 2) ≤ (d ^ (8 / 25 : ℝ)) ^ (3 / (q₀ / 2) - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd0 _) hv8 he
      _ = d ^ (8 / 25 * (3 / (q₀ / 2) - 2)) := by rw [← Real.rpow_mul hd0.le]
      _ ≤ d ^ (-(ε / 2)) := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 he'
  have hu48 : d ^ (48 : ℝ) ≤ u := by
    show d ^ (48 : ℝ) ≤ z / χ
    rw [le_div_iff₀ hχpos]; exact hz.1
  have hX0 : 0 ≤ C58 * d ^ (-(ε / 2)) * G * u :=
    mul_nonneg (mul_nonneg (mul_nonneg hC58.le (Real.rpow_nonneg hd0.le _)) hGpos.le)
      (le_trans (Real.rpow_nonneg hd0.le _) hu48)
  have hYv0 : 0 ≤ Ccb * v ^ (3 / (q₀ / 2) - 2) :=
    mul_nonneg hCcb.le (Real.rpow_nonneg hv0.le _)
  have hsn : scaledNorm L β (ENNReal.ofReal (q₀ / 2)) low ≤
      ENNReal.ofReal (Ccb * v ^ (3 / (q₀ / 2) - 2)) :=
    (Auxiliary2633.scaledNorm_smooth_le L β hS0 hSsum hS1
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq₀2.1)).trans hpvq
  have hfin := Auxiliary2633.close_real hC58.le hCcb.le hcsw hd0 hd1 hε.le hGlow hu48 hY
    (Real.sqrt_nonneg _) hZ (C58 := C58) (M := |M|)
  refine href.trans ?_
  calc ENNReal.ofReal (C58 * d ^ (-(ε / 2)) * G * u) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) low *
        ENNReal.ofReal (Real.sqrt (V * R₂ ^ 2)) + ENNReal.ofReal (C58 * d ^ (50 : ℝ))
      ≤ ENNReal.ofReal (C58 * d ^ (-(ε / 2)) * G * u) *
          ENNReal.ofReal (Ccb * v ^ (3 / (q₀ / 2) - 2)) *
        ENNReal.ofReal (Real.sqrt (V * R₂ ^ 2)) + ENNReal.ofReal (C58 * d ^ (50 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (C58 * d ^ (-(ε / 2)) * G * u * (Ccb * v ^ (3 / (q₀ / 2) - 2)) *
          Real.sqrt (V * R₂ ^ 2) + C58 * d ^ (50 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hX0, ← ENNReal.ofReal_mul (mul_nonneg hX0 hYv0),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hX0 hYv0) (Real.sqrt_nonneg _))
            (mul_nonneg hC58.le (Real.rpow_nonneg hd0.le _))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (hfin.trans ?_)
        have hrest : 0 ≤ d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hd0.le _) hGpos.le)
            (le_trans (Real.rpow_nonneg hd0.le _) hu48)) (Real.rpow_nonneg hd0.le _)
        have hC : C58 * Ccb * |M| + C58 / csw ≤ |M| + C58 * Ccb * |M| + C58 / csw + 1 := by
          linarith [abs_nonneg M]
        calc (C58 * Ccb * |M| + C58 / csw) * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ)
            = (C58 * Ccb * |M| + C58 / csw) * (d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ)) := by ring
          _ ≤ (|M| + C58 * Ccb * |M| + C58 / csw + 1) * (d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_right hC hrest
          _ = _ := by ring

end Z6
