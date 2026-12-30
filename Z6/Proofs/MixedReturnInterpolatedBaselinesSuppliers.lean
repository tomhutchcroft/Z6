module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec6
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedReturnInterpolatedBaselinesSuppliersAux
import Z6.Proofs.MixedReturnInterpolatedBaselinesSuppliersAux2

/-! The error of the target is the clipped excess of the source over the good majorant, measurable
along the path (helpers in the Aux modules), and the row bounds are interpolated by the
real-variable estimates of the first Aux module. -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem mixed_return_interpolated_baselines_of_inputs_v2
    (h_mixed_return_three_row_bounds : ∀ (cSrc ε : ℝ) (_hc : 0 < cSrc) (_hε : 0 < ε) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
    (h_common_boundary_entry_and_exceptional_remainder : ∀ (ε : ℝ) (_hε : 0 < ε) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ P cSrc C : ℝ, 0 < P ∧ 0 < cSrc ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let χ := chiReal L β
            let d := flowLambda L β
            let ξ := corrLength L β
            let k : ℝ := 48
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
            let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
            scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
            scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
            ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
                cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
                scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x)
                  let e := err s A x z
                  ENNReal.ofReal (factor s A x z * source s A x z *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
                ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
              let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (ξ ^ 6) * smoothed i x *
                ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
              let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm t) (Φ i j) p.1 p.2
              let size (t i j : Fin 3) :=
                (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
              (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
                size t i j ≤ ENNReal.ofReal (C * d ^ (k/2 - 2 - ε))) ∧
              (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3))
    (h_incoming_two_point_positive_mixture : ∀ (W : ℝ) (_hW : 0 < W) (P : ℝ) (_hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
            let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
            (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
              (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
                ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
              0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
              b U u v y ≤ major u v y + err U u y v ∧
              σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
            let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
              x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
            (∀ (U : Finset (Fin 6 → ℤ)) u,
              (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
              scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
            ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
              ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
              ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
                normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
                  (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_rare_shape_return_reduction : ∀ (C₀ : ℝ) (_hC₀ : 0 < C₀) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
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
            let V := flowV L β
            let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
              (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
            let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
              ENNReal.ofReal (normalizedTwoPoint L β (x - z))
            ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
              (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
              (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
              volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
              let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ (1/155 : ℝ)) < f A then f A else 0
              rowNorm Jμ 100000 < ⊤ ∧ pair (fun A B => F B * lossAC 1 A B) ≤
                ENNReal.ofReal (C * d ^ (2 - 1/155 - 3/100000 : ℝ) / (G * V ^ 2)) *
                  rowNorm Jμ 100000)
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (h_mixed_return_entry_and_exceptional_rows : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (P cSrc Cerr : ℝ), P₀ ≤ P → 0 < cSrc → 0 < Cerr →
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let χ := chiReal L β
            let d := flowLambda L β
            let k : ℝ := 48
            let m : ℕ := 100000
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
            ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
                source s A x y ≤ cSrc * H s ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
                ENNReal.ofReal (Cerr * flowLambda L (atχ s) ^ P)) →
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (y-x)
                  let e := err s A x y
                  ENNReal.ofReal (factor s A x y * source s A x y *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm i)
                  (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
              (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
                (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3))
    (h_entry_coarse_early_regime :
      ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let J := fun z => ENNReal.ofReal (interaction L z)
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
            let d := fun θ => 1 - (Jhat θ).re
            0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
            eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
            (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
        (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
            twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_early_analytic_estimates :
      ∃ Cabs > (0 : ℝ),
        ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
          0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
        ∃ Cb C radius a cut A : ℝ,
          0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
          EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let j₀ := entryJ L
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
              ENNReal.ofReal (G * χ ^ 2)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A D : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ D) m x)
          let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
            ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
          (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
            ∀ f : Set Site → ℝ≥0∞,
              (∀ (x : Site) A, f ((· + x) '' A) = f A) →
              (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
              volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
              E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
          let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
                mergeRate L A D * f D ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
          let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
          (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
          (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
          (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
          (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
          (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
          (∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
              (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
          (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
            E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
            E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (flowTime L β = entryS0 L / 32 →
            let bound := entryJ L ^ (-A)
            (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
              (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
                |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
              ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
                cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
                |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
            (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
              |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
                |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
      ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
        ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
        ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
        ∃ Cform Cmom : ℕ → ℝ,
        ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          Cb * entryR L ≤ entryS0 L / 32 ∧
          EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
          EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let lam := flowLambda L β
          let j := entryJ L
          let χ := chiReal L β
          let ζ := zetaReal L β
          let ξ := corrLength L β
          0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
          c * j ≤ lam ∧ lam ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
          |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
          (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
                d ^ 2 / (G * V ^ 2) * max base terminal ≤ C * d ^ (1.03 + η)) := by
  have _ := h_common_boundary_entry_and_exceptional_remainder
  have _ := h_rare_shape_return_reduction
  obtain ⟨P₀, hP₀, hrowsP⟩ := h_mixed_return_entry_and_exceptional_rows δ M c₀ K K' hδ hc₀ hc₀₁
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  have hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L := by
    intro τ hτ
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩
  have hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L := by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark, _, _, Cform, Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark, Cform, L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩
  have hsup := Auxiliary1401.supply hcoarse hrows hprofiles
  have hmix : ∃ Cm > (0 : ℝ), ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∃ B : ℝ → ℝ≥0, ContinuousOn B (Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β)
            (chiReal L β)) ∧
          (∀ y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β),
            B y ≤ β ∧ chiReal L (B y) = y) ∧
          ∃ errM : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
            (∀ (U : Finset (Fin 6 → ℤ)) u y,
              y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
              (∀ v, 0 ≤ errM U u y v) ∧ scaledNorm L (B y) 2 (errM U u y) ≤
                ENNReal.ofReal (Cm * flowLambda L (B y) ^ P₀)) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v y,
              y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
              sigmaOff L (B y) U u v -
                (if (twoPointOff L (B y) U u v).toReal = 0 then 0 else
                  min ((Real.log (1 / flowLambda L (B y)) ^ 2)⁻¹)
                    (y * sigmaOff L (B y) U u v / (twoPointOff L (B y) U u v).toReal)) *
                  (twoPointOff L (B y) U u v).toReal / y ≤
                Cm * Real.log (1 / flowLambda L (B y)) ^ 4 * markedKernel L (B y) (v - u) +
                  errM U u y v) := by
    refine Auxiliary1401.transfer hsup ?_
    intro Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τe₀, hτ, h⟩ := h_incoming_two_point_positive_mixture 48 (by norm_num) P₀ hP₀ Cb CopAbs
      δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τe₀, hτ, fun τe h1 h2 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
      rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
      rowEnvelopeConst => ?_⟩
    obtain ⟨C, hC, L₀, hL⟩ := h τe h1 h2 Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    refine ⟨C, hC, L₀, fun L hL' T hS β hβ hs hT => ?_⟩
    obtain ⟨B, -, hBc, hBi, hrest⟩ := hL L hL' T hS β hβ hs hT
    obtain ⟨errM, hA, hB, -⟩ := hrest
    exact ⟨B, hBc, fun y hy => ⟨(hBi y hy).1, (hBi y hy).2.1⟩, errM, hA,
      fun U u v y hy => (hB U u v y hy).2.2.1⟩
  obtain ⟨Cm, hCm, L₁, hL₁⟩ := hmix
  obtain ⟨C₃, hC₃, L₃, h3⟩ :=
    h_mixed_return_three_row_bounds Cm ε hCm hε δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₂, h2⟩ := hrowsP P₀ Cm Cm le_rfl hCm hCm
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, L₄, h4⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max Cm (max C₂ (max (2 * C₃) 8)), Cm, 1 / 200, P₀,
    lt_of_lt_of_le hCm (le_max_left _ _), hCm, by norm_num, hP₀,
    max (max L₁ L₂) (max (max L₃ L₄) (⌈c₀⁻¹⌉₊ + 1)), ?_⟩
  intro L hL T hEH β hβ hs hT
  have hL1 : 1 ≤ L := by omega
  intro G χ V d k m a h qPart x₀ atχ hat H τ coeff source factor good
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hEH hβ hs hT
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hhalf]) hβ'
  have hχ : 0 < χ := chiReal_pos hβ'
  obtain ⟨B, hBc, hBi, errM, hn, hsB⟩ := hL₁ L (by omega) T hEH β hβ hs hT
  obtain ⟨err, hmeas, hsrc, hnorm⟩ :=
    Auxiliary2478.err_exists hL1 hβ atχ B hat hBi hBc source (fun s A x y => rfl) errM hn hsB
  have hq : ∀ b x, qPart 0 b x + qPart 1 b x = markedKernel L b x := by
    intro b x
    simp only [qPart]
    simp
  have hgood : ∀ s (x y : Fin 6 → ℤ), good 0 s (y - x) + good 1 s (y - x) =
      Cm * Real.log (1 / flowLambda L (atχ s)) ^ 4 * markedKernel L (atχ s) (y - x) := by
    intro s x y
    simp only [good, H]
    rw [← mul_add, hq]
  have hCle : Cm ≤ max Cm (max C₂ (max (2 * C₃) 8)) := le_max_left _ _
  refine ⟨err, hmeas, fun s hs' A x y => ⟨(hsrc s hs' A x y).1, ?_⟩, fun s hs' A x =>
    (hnorm s hs' A x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg (Auxiliary2478.lambda_nonneg L _) _))), ?_⟩
  · rw [hgood]; exact (hsrc s hs' A x y).2
  intro arm tested
  have hhalfS : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL1
    linarith only [this, hs]
  obtain ⟨hw1, -, -, hGlow, hVlow, -⟩ := (h4 L (by omega) T hEH).2.2 β hβ hhalfS hT
  have hG0 : 0 < G := lt_of_lt_of_le (by
    have : 0 < d ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hd _
    exact mul_pos hcw this) hGlow
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hGV : G ^ 2 ≤ 4 * V := by
    have hVlow' : (β : ℝ) ^ 2 * G ^ 2 ≤ V := hVlow
    have hb2 : 1 ≤ 4 * (β : ℝ) ^ 2 := by nlinarith only [hhalf]
    nlinarith only [hVlow', mul_le_mul_of_nonneg_right hb2 (sq_nonneg G)]
  have hd1 : d ≤ 1 := by
    have h1 := Auxiliary269.entryJ_le hL1
    have h2 : c₀⁻¹ ≤ (L : ℝ) := by
      have := Nat.le_ceil c₀⁻¹
      have h3 : ⌈c₀⁻¹⌉₊ + 1 ≤ L := by omega
      have h4' : (⌈c₀⁻¹⌉₊ : ℝ) + 1 ≤ L := by exact_mod_cast h3
      linarith only [this, h4']
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    calc d ≤ c₀⁻¹ * entryJ L := hdj
      _ ≤ c₀⁻¹ * (1 / (2 * L)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hkey : ∀ j : Fin 2, 0 < a j ∧ a j ≤ 1 ∧ 0 < h j ∧ ∃ t : ℝ, h j ≤ d ^ t ∧
      (207 / 200 : ℝ) ≤ 2 + t / (1 + a j) - 11 / 40 * (4 - a j / (1 + a j)) ∧
      (207 / 200 : ℝ) ≤ 2 + t - 11 / 40 * (4 - a j) := by
    intro j
    fin_cases j
    · refine ⟨by simp [a, twoSourceExponent], by simp [a, twoSourceExponent],
        by simp [h, twoSourceHeight], 0, ?_, ?_, ?_⟩
      · simp [h, twoSourceHeight]
      · simp [a, twoSourceExponent]; norm_num
      · simp [a, twoSourceExponent]; norm_num
    · refine ⟨by simp [a, twoSourceExponent], by simp [a, twoSourceExponent]; norm_num,
        by simp [h, twoSourceHeight]; exact Real.rpow_pos_of_pos hd _, 7 / 100, ?_, ?_, ?_⟩
      · simp [h, twoSourceHeight]; exact le_rfl
      · simp [a, twoSourceExponent]; norm_num
      · simp [a, twoSourceExponent]; norm_num
  have hr2 := h2 L (by omega) T hEH β hβ hs hT atχ hat err hmeas hsrc hnorm
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left C₂ _) (le_max_right Cm _)) (pow_nonneg hd.le 3)))
    simp only [arm, tested, hgood]
    exact hr2
  · intro z hz u block mass ρ normRow v hv bv pv j base terminal
    have h3' := h3 L (by omega) T hEH β hβ hs hT atχ hat err hmeas (fun s hs' A x y =>
      ⟨(hsrc s hs' A x y).1, by rw [hgood]; exact (hsrc s hs' A x y).2⟩) z hz v hv j
    obtain ⟨hr1, hr2', hr3⟩ := h3'
    obtain ⟨hj1, hj2, hj3, t, hjt, he1, he2⟩ := hkey j
    have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz.1
    have hu0 : 0 < u := div_pos hz0 hχ
    have hC32 : 2 * C₃ ≤ max Cm (max C₂ (max (2 * C₃) 8)) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hC3 : C₃ ≤ max Cm (max C₂ (max (2 * C₃) 8)) := le_trans (by linarith) hC32
    have hC8 : 8 ≤ max Cm (max C₂ (max (2 * C₃) 8)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hℓ : 0 < C₃ * d ^ (-ε) := mul_pos hC₃ (Real.rpow_pos_of_pos hd _)
    have hdε : 0 < d ^ (-ε) := Real.rpow_pos_of_pos hd _
    refine ⟨fun hu => ?_, fun hu => ?_, fun hGd => ?_⟩
    · refine (Auxiliary2478.interp_mid hℓ hj3 hV0 hG0 hu0 hj1 hr1 (hr3 hu)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hb : 0 ≤ d ^ (-ε) * (h j ^ (1 / (1 + a j)) * G ^ (a j / (1 + a j)) * √V) := by
        positivity
      calc C₃ * d ^ (-ε) * (h j ^ (1 / (1 + a j)) * G ^ (a j / (1 + a j)) * √V)
          = C₃ * (d ^ (-ε) * (h j ^ (1 / (1 + a j)) * G ^ (a j / (1 + a j)) * √V)) := by ring
        _ ≤ max Cm (max C₂ (max (2 * C₃) 8)) *
            (d ^ (-ε) * (h j ^ (1 / (1 + a j)) * G ^ (a j / (1 + a j)) * √V)) :=
          mul_le_mul_of_nonneg_right hC3 hb
        _ = max Cm (max C₂ (max (2 * C₃) 8)) * d ^ (-ε) * base := by
          simp only [base]; ring
    · refine (Auxiliary2478.interp_high hℓ hu hj1 hj2 hr1 hj3 hV0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hb : 0 ≤ d ^ (-ε) * (h j * V ^ ((1 + a j) / 2)) := by positivity
      calc 2 * (C₃ * d ^ (-ε)) * (h j * V ^ ((1 + a j) / 2))
          = (2 * C₃) * (d ^ (-ε) * (h j * V ^ ((1 + a j) / 2))) := by ring
        _ ≤ max Cm (max C₂ (max (2 * C₃) 8)) * (d ^ (-ε) * (h j * V ^ ((1 + a j) / 2))) :=
          mul_le_mul_of_nonneg_right hC32 hb
        _ = max Cm (max C₂ (max (2 * C₃) 8)) * d ^ (-ε) * terminal := by
          simp only [terminal]; ring
    · have e1 := Auxiliary2478.third_base hd hd1 hGd hGV hj1 hj3 hjt he1
      have e2 := Auxiliary2478.third_terminal hd hd1 hGd hGV hj1 hj2 hj3 hjt he2
      have hexp : (1.03 : ℝ) + 1 / 200 = 207 / 200 := by norm_num
      rw [hexp]
      have hfin : 8 * d ^ (207 / 200 : ℝ) ≤
          max Cm (max C₂ (max (2 * C₃) 8)) * d ^ (207 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right hC8 (Real.rpow_nonneg hd.le _)
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le (e1.trans hfin) (e2.trans hfin)

end Z6
