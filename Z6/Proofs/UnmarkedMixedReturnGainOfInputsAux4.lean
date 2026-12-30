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
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Concentration.MixedReturnParams
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Bridge.Law

/-! # Row case analysis of the unmarked mixed return from its inputs -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2110

set_option linter.unusedVariables false in
/-- The row case hypothesis `h_rowcase` of `rows_of_parts` from the inputs and `h_case`. -/
theorem rowcase_of_inputs
    (h_mixed_return_small_scale_gain : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let V := flowV L β
            let d := flowLambda L β
            let a := twoSourceExponent
            let h := twoSourceHeight L β
            let θ := 2/7 + 8*δ
            G < d ^ (11/40 : ℝ) → ∀ v : ℝ, 0 < v → v < d ^ (8/25 : ℝ) →
              V ≤ M ^ 2 * d ^ (11/20 : ℝ) ∧
              v / Real.sqrt V ≤ 2*v/G ∧
              (∀ (j : Fin 2) (u : ℝ), 0 < u →
                (h j * V ^ (a j/2) * u ^ (-a j) * v) ^ (1/(1+a j)) * (G*u) ^ (a j/(1+a j)) =
                  (h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V) *
                    (v / Real.sqrt V) ^ (1/(1+a j))) ∧
              (∀ j : Fin 2, (v / Real.sqrt V) ^ (1/(1+a j)) ≤
                C * d ^ ((8/25 - θ)/(1+a j))) ∧
              (8/25 - 2/7) / (1 + a 0) = 3/175 ∧ (8/25 - 2/7) / (1 + a 1) = 4/175)
    (h_mixed_return_smoothed_row_gain : ∀ (cSrc ε : ℝ) (hc : 0 < cSrc) (hε : 0 < ε) (Cₛ : ℝ) (hCₛ : 0 < Cₛ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
                  ∀ j : Fin 2, normRow j low ≤ ENNReal.ofReal (C * d ^ (-ε) * G * u * d ^ (1/20 : ℝ)))
    (h_mixed_return_high_frequency_norms : ∀ (ε Cₛ : ℝ) (hε : 0 < ε) (hCₛ : 0 < Cₛ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            let ξ := corrLength L β
            let χ := chiReal L β
            let R₂ := d ^ (-(9/40) : ℝ)
            ∀ bv : ℝ≥0, bv ≤ β →
              let v := chiReal L bv / χ
              d ^ (8/25 : ℝ) ≤ v →
              let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x - z)
              ∀ S : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ S x) → Summable S → ∑' x, S x = 1 →
                (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (S x : ℂ) • mFourier x θ = 0) →
                (∀ θ, ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖ ≤
                  Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2)) →
                let low (x : Fin 6 → ℤ) := ∑' z, S z * pv (x - z)
                let high (x : Fin 6 → ℤ) := max (pv x - low x) 0
                let Tᵥ := R₂ * corrLength L bv / ξ
                let I := ∫⁻ θ : UnitAddTorus (Fin 6),
                  ENNReal.ofReal (min 1 ((torusFreqNorm θ * corrLength L bv / Tᵥ) ^ 4) *
                    (markedKernelHat L bv θ).re ^ 2) ∂nuMeasure L bv
                c * d ^ (-(13/200) : ℝ) ≤ Tᵥ ∧
                scaledNorm L β 1 high ≤ ENNReal.ofReal v ∧
                scaledNorm L β 2 high ^ 2 ≤ ENNReal.ofReal (C / v) * I ∧
                I ≤ ENNReal.ofReal (C * d ^ (13/100 - ε)) ∧
                scaledNorm L β (3/2) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)) ∧
                ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 3 + η →
                  scaledNorm L β (ENNReal.ofReal (q₀/2)) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)))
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
    (h_mixed_return_three_row_bounds : ∀ (cSrc ε : ℝ) (hc : 0 < cSrc) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let k : ℝ := 48
        let m : ℕ := 100000
        let a := twoSourceExponent
        let h := twoSourceHeight L β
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
            ∀ j : Fin 2, let loss := C * d ^ (-ε)
              normRow j pv ≤ ENNReal.ofReal (loss * h j * V ^ ((1+a j)/2) * u ^ (-a j)) ∧
              normRow j pv ≤ ENNReal.ofReal (loss * h j * V ^ (a j/2) * u ^ (-a j) * v) ∧
              (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (loss * G * u)))
    (h_case : ∀ (δ : ℝ), δ ≤ 1e-8 → ∀ (η : ℝ), 0 < η → ∀ (Cb Ct Cs Csm Ce Ch cG : ℝ), 0 < cG →
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (d G V u v a h : ℝ) (X : ℝ≥0∞), 0 < d → d ≤ d₀ → 0 < G → G ≤ 1 → 0 < V → V ≤ 1 →
      cG * d ^ (2/7 + 8*δ) ≤ G →
      d ^ (48 : ℝ) ≤ u → u ≤ 1 → d ^ (48 : ℝ) ≤ v → v ≤ 1 →
      ((a = 1 ∧ h = 1) ∨ (a = 1/2 ∧ h = d ^ (7/100 : ℝ))) →
      let ε : ℝ := 1/100000
      let base := h ^ (1/(1+a)) * G ^ (a/(1+a)) * Real.sqrt V
      let terminal := h * V ^ ((1+a)/2)
      (u ≤ 1/2 → X ≤ ENNReal.ofReal (Cb * d ^ (-ε) * base)) →
      (1/2 < u → X ≤ ENNReal.ofReal (Cb * d ^ (-ε) * terminal)) →
      (d ^ (11/40 : ℝ) ≤ G → d ^ 2 / (G * V ^ 2) * max base terminal ≤ Cb * d ^ (1.03 + η)) →
      X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * h * V ^ ((1+a)/2) * u ^ (-a)) →
      X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * h * V ^ (a/2) * u ^ (-a) * v) →
      (u ≤ 1/2 → X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * G * u)) →
      (G < d ^ (11/40 : ℝ) → ∀ v' : ℝ, 0 < v' → v' < d ^ (8/25 : ℝ) →
        v' / Real.sqrt V ≤ 2*v'/G ∧
        (v' / Real.sqrt V) ^ (1/(1+a)) ≤ Cs * d ^ ((8/25 - (2/7 + 8*δ))/(1+a))) →
      (G < d ^ (11/40 : ℝ) → d ^ (8/25 : ℝ) ≤ v → u ≤ 1/2 →
        X ≤ ENNReal.ofReal (Csm * d ^ (-ε) * G * u * d ^ (1/20 : ℝ)) +
          (ENNReal.ofReal (Ce * d ^ (-ε) * G * u) * ENNReal.ofReal (Ch * d ^ (13/300 - ε)) +
            ENNReal.ofReal (Ce * d ^ (2 : ℝ)))) →
      X ≤ ENNReal.ofReal (R₁ * G * V ^ 2 * d ^ (-(247/250) + 1/1000 : ℝ)))
    : ∀ (cSrc Cbase ηb : ℝ) (hc : 0 < cSrc) (hη : 0 < ηb) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let k : ℝ := 48
        let m : ℕ := 100000
        let ε : ℝ := 1/100000
        let a := twoSourceExponent
        let h := twoSourceHeight L β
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
            ∀ j : Fin 2,
              let base := h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V
              let terminal := h j * V ^ ((1+a j)/2)
              (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (Cbase * d ^ (-ε) * base)) →
              (1/2 < u → normRow j pv ≤ ENNReal.ofReal (Cbase * d ^ (-ε) * terminal)) →
              (d ^ (11/40 : ℝ) ≤ G →
                d ^ 2 / (G * V ^ 2) * max base terminal ≤ Cbase * d ^ (1.03 + ηb)) →
              normRow j pv ≤ ENNReal.ofReal (R₁ * G * V ^ 2 * d ^ (-(247/250) + 1/1000 : ℝ)) := by
  intro cSrc Cbase ηb hc hη Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow
    rowPower rowWidth
  have hε : (0 : ℝ) < 1 / 100000 := by norm_num
  obtain ⟨Csmall, hCsmall, Lsmall, hsmall⟩ :=
    h_mixed_return_small_scale_gain δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cₛ, hCₛ, hker⟩ := smoothing_kernel
  obtain ⟨Chigh, chigh, ηh, hChigh, hchigh, hηh, Lhigh, hhigh⟩ :=
    h_mixed_return_high_frequency_norms (1 / 100000) Cₛ hε hCₛ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨ηe, hηe, hearly⟩ := h_dyadic_earlier_row_rate 48 cSrc (by norm_num) hc 100000
    (by norm_num) (1 / 100000) hε 2 1 (by norm_num) (by norm_num) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  set q₀ : ℝ := 3 + min ηe ηh / 2 with hq₀def
  have hmin : 0 < min ηe ηh := lt_min hηe hηh
  have hq₀ : 3 < q₀ := by rw [hq₀def]; linarith
  have hq₀e : q₀ < 3 + ηe := by rw [hq₀def]; linarith [min_le_left ηe ηh]
  have hq₀h : q₀ ≤ 3 + ηh := by rw [hq₀def]; linarith [min_le_right ηe ηh]
  obtain ⟨τ₁, hτ₁, hearly⟩ := hearly M q₀ hq₀ hq₀e 1 one_pos
  obtain ⟨τ₂, hτ₂, hsmooth⟩ := h_mixed_return_smoothed_row_gain cSrc (1 / 100000) hc hε Cₛ
    hCₛ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, hthree⟩ := h_mixed_return_three_row_bounds cSrc (1 / 100000) hc hε
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cG, hcG, Lg, hscale⟩ := scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    fun τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
      rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
      rowEnvelopeConst => ?_⟩
  obtain ⟨n, -, Cear, hCear, Lear, hear⟩ := hearly τe hτe (hτe₀.trans (min_le_left _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst 1 one_pos
  obtain ⟨Csm, hCsm, Lsm, hsm⟩ := hsmooth τe hτe
    (hτe₀.trans ((min_le_right _ _).trans (min_le_left _ _))) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ct, hCt, Lt, ht⟩ := hthree τe hτe
    (hτe₀.trans ((min_le_right _ _).trans (min_le_right _ _))) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨R₁, hR₁, d₁, hd₁, hcase⟩ :=
    h_case δ hδ ηb hη Cbase Ct Csmall Csm Cear Chigh cG hcG
  obtain ⟨Ld, hLd⟩ := Auxiliary269.exists_entryJ_small hc₀
    (lt_min hd₁ (by norm_num : (0 : ℝ) < 1 / 3))
  refine ⟨R₁, hR₁, max 1 (max (max Lsmall Lhigh) (max (max Lear Lsm) (max Lt (max Lg Ld)))), ?_⟩
  intro L hL T hES β hβ hs hT G χ V d k m ε a h qPart x₀ atχ hchart H τ coeff source factor good
    err herrm hsplit z hz u block mass ρ normRow v hv bv pv j base terminal hb1 hb2 hb3
  have hL₁ : 1 ≤ L := by omega
  have hhist : EntryHistory L δ M c₀ K K' T := hES.1
  obtain ⟨hb12, hLam⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhist hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ0 : (0 : ℝ) < β := by linarith
  have hd : 0 < flowLambda L β := flowLambda_pos hL₁ hβ0 hβ'
  have hdsmall := hLam.trans (hLd L (by omega) hL₁)
  have hdd₁ : flowLambda L β ≤ d₁ := hdsmall.trans (min_le_left _ _)
  have hd3 : flowLambda L β ≤ 1 / 3 := hdsmall.trans (min_le_right _ _)
  have hd1 : flowLambda L β ≤ 1 := by linarith
  obtain ⟨hG, hG1, hV, hV1⟩ := flowG_flowV_bounds hL₁ hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hGc := hscale L (by omega) T hhist β hβ hs hT
  obtain ⟨t1, t2, t3⟩ := ht L (by omega) T hES β hβ hs hT atχ hchart err herrm hsplit z hz v hv j
  have hu1 : flowLambda L β ^ (48 : ℝ) ≤ z / chiReal L β := by
    rw [le_div_iff₀ hχ]; exact hz.1
  have hu2 : z / chiReal L β ≤ 1 := by
    rw [div_le_one hχ]; exact hz.2
  have hah : (twoSourceExponent j = 1 ∧ twoSourceHeight L β j = 1) ∨
      (twoSourceExponent j = 1 / 2 ∧ twoSourceHeight L β j = flowLambda L β ^ (7 / 100 : ℝ)) := by
    fin_cases j
    · left; simp [twoSourceExponent, twoSourceHeight]
    · right; simp [twoSourceExponent, twoSourceHeight]
  refine hcase (flowLambda L β) (flowG L β) (flowV L β) (z / chiReal L β) v (twoSourceExponent j)
    (twoSourceHeight L β j) _ hd hdd₁ hG hG1 hV hV1 hGc hu1 hu2 hv.1 hv.2 hah hb1 hb2 hb3 t1 t2 t3
    (fun hGs v' h0 h1 => ⟨(hsmall L (by omega) T hhist β hβ hs hT hGs v' h0 h1).2.1,
      (hsmall L (by omega) T hhist β hβ hs hT hGs v' h0 h1).2.2.2.1 j⟩) ?_
  intro hGs hvbig hu
  have hξ : 0 < corrLength L β := Auxiliary92.corrLength_pos hL₁ hβ0 hβ
  obtain ⟨S, hS0, hSs, hS1, hSsupp, hSbd⟩ :=
    hker (corrLength L β) (flowLambda L β ^ (-(9 / 40) : ℝ)) hξ (Real.rpow_pos_of_pos hd _)
  have hlow := (hsm L (by omega) T hES β hβ hs hT atχ hchart err herrm hsplit z hz v hv hGs
    hvbig hu S hS0 hSs hS1 hSsupp hSbd).2 j
  have hv0 : 0 ≤ v := le_trans (Real.rpow_nonneg hd.le _) hv.1
  have hvχ : v * chiReal L β ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) :=
    ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, by nlinarith [hv.2]⟩
  have hvv : chiReal L (atχ (v * chiReal L β)) / chiReal L β = v := by
    rw [(hchart _ hvχ).2]
    field_simp
  have hhi := hhigh L (by omega) T hhist β hβ hs hT (atχ (v * chiReal L β)) (hchart _ hvχ).1
  simp only [hvv] at hhi
  obtain ⟨-, hh1, -, -, -, hhq⟩ := hhi hvbig S hS0 hSs hS1 hSsupp hSbd
  have hpv0 : ∀ x, 0 ≤ pv x := fun x =>
    mul_nonneg hv0 (tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hlow0 : ∀ x, 0 ≤ ∑' y, S y * pv (x - y) := fun x =>
    tsum_nonneg fun y => mul_nonneg (hS0 y) (hpv0 _)
  have hhigh0 : ∀ x, 0 ≤ max (pv x - ∑' y, S y * pv (x - y)) 0 := fun x => le_max_right _ _
  have hpoly := highTestPolynomialBound hβ hhigh0
    (hh1.trans (ENNReal.ofReal_le_one.mpr hv.2)) hd hd3
  obtain ⟨hmain, -⟩ := hear L (by omega) T hES β hβ hs hT atχ hchart err herrm hsplit z hz hu j
    _ hhigh0 hpoly
  have hsplitpv := normRow_le_add (L := L) (β := β) (m := 100000) (by norm_num) (ρ j)
    (f := pv) (g₁ := fun x => ∑' y, S y * pv (x - y))
    (g₂ := fun x => max (pv x - ∑' y, S y * pv (x - y)) 0)
    (fun x => by linarith [le_max_left (pv x - ∑' y, S y * pv (x - y)) 0]) hlow0 hhigh0
  refine hsplitpv.trans (add_le_add hlow (hmain.trans (add_le_add ?_ le_rfl)))
  gcongr
  exact hhq q₀ hq₀ hq₀h

end Auxiliary2110

end Z6
