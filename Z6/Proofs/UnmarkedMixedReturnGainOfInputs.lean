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
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux3
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux4
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux5

/-!
# Unmarked mixed return gain (conditional on five inputs)

`of_inputs_and_parts` proves the target of `Z6.unmarked_mixed_return_gain_of_inputs` from its five
inputs together with the three row bounds (`ana:mixed-three`), the incoming variation
(`ana:positive-source#variation`), the good-good arm pair `h_good` and the exponent case analysis
`h_case`.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2110

set_option linter.unusedVariables false in
/-- ana:mixed-three
ana:positive-source -/
theorem of_inputs_and_parts
    (h_mixed_return_interpolated_baselines : ∀ (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cSrc η P : ℝ, 0 < C ∧ 0 < cSrc ∧ 0 < η ∧ 0 < P ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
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
            ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
                source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
                ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := good 0 s (y-x) + good 1 s (y-x)
                  let e := err s A x y
                  ENNReal.ofReal (factor s A x y * source s A x y *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm i)
                  (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
              (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
                (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3) ∧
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
                  (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (C * d ^ (-ε) * base)) ∧
                  (1/2 < u → normRow j pv ≤ ENNReal.ofReal (C * d ^ (-ε) * terminal)) ∧
                  (d ^ (11/40 : ℝ) ≤ G →
                    d ^ 2 / (G * V ^ 2) * max base terminal ≤ C * d ^ (1.03 + η)))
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
    (h_deleted_two_point_positive_variation : ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2))
    (h_good : ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    ∀ (cSrc Hb Φ : ℝ), 0 < cSrc → 0 ≤ Φ →
    let χ := chiReal L β
    let d := flowLambda L β
    let k : ℝ := 48
    let m : ℕ := 100000
    let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}
      let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
      if i = 0 then low else markedKernel L b x - low
    let x₀ := d ^ k * χ
    0 < x₀ → x₀ ≤ χ →
    ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    ContinuousOn atχ (Set.Icc x₀ χ) →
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
    (∀ s ∈ Set.Icc x₀ χ, 0 ≤ H s ∧ H s ≤ Hb) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y ≤ 2) →
    ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := good 0 s (y-x) + good 1 s (y-x)
          let e := err s A x y
          ENNReal.ofReal (factor s A x y * source s A x y *
            (if i = 1 then g else e) / ((g+e) * χ))
      (∀ z ∈ Set.Icc x₀ χ,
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
          ∀ j : Fin 2, normRow j pv ≤ ENNReal.ofReal Φ) →
      (∫⁻ p, (sourceRowRate L β (arm 1)
          (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z-x)) p.1 p.2) ^ m
        ∂rootedLaw L β) ^ (1/(m : ℝ)) ≤
        ENNReal.ofReal (8 * cSrc * Hb ^ 4 * (Real.log (χ / x₀) + 1) ^ 2 * Φ))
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
    (C₀ : ℝ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => f B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)) := by
  exact of_parts h_mixed_return_interpolated_baselines h_mixed_return_small_scale_gain
    h_deleted_two_point_positive_variation h_good
    (rowcase_of_inputs h_mixed_return_small_scale_gain h_mixed_return_smoothed_row_gain
      h_mixed_return_high_frequency_norms h_dyadic_earlier_row_rate
      h_mixed_return_three_row_bounds h_case)
    logs_bound C₀ hC₀ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower
    rowWidth

end Auxiliary2110

end Z6
