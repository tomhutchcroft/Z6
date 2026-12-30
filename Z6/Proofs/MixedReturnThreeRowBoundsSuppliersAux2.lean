module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.MixedReturnThreeRowBoundsSuppliersAux
import Z6.Proofs.EntryWalkInitialScalarLimits

/-! # Reduction for the three mixed-return row bounds -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2475

open Z6.Auxiliary2475

theorem mixedRowBoundsOfStandingSupply
    (h_incoming_two_point_positive_mixture : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_dyadic_two_source_majorants : ∀ (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (ς : ℝ) (hς : 0 < ς)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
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
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
          IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
            {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ flowLambda L (atχ s) ^ (-(1/8) : ℝ)}) ∧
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
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u))
    (h_dyadic_spatial_row_rate : ∀ (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ η : ℝ, 0 < η ∧
    ∀ M : ℝ,
    ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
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
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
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
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          ∀ (i : Fin 2) (g h : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
            (∀ x, HasSum (fun y => (major i y).toReal * g (x-y)) (h x)) →
            ∀ p : ℝ≥0∞, ENNReal.ofReal (q₀/2) ≤ p →
              normRow i g ≤ ENNReal.ofReal (C * d ^ (-ε) * V ^ (1 - q₀/2 * p.toReal⁻¹)) *
                scaledNorm L β p h)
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
    (cSrc ε : ℝ) (hc : 0 < cSrc) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hsupply : ∃ Cb CopAbs : ℝ, ∀ t > (0 : ℝ),
      ∃ R a cut CI Cweak Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ, ∃ D : ℝ,
      ∃ N : ℕ, ∀ L ≥ N, ∀ (δ' M' c₀' : ℝ) (K₁ K₁' : ℕ → ℝ) (T : ℝ),
      EntryHistory L δ' M' c₀' K₁ K₁' T →
      EntryStanding L δ' M' c₀' K₁ K₁' T Cb CopAbs 0 0 Cop Cprofile Cmark Cform
        CI Cweak t R a 1 1 1 1 1 1 1 0 R a cut D D D D D D D D) :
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
              (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (loss * G * u)) := by
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  have heε : 4 * e ≤ ε := by dsimp [e]; linarith
  have heε' : 2 * e ≤ ε := by linarith
  have h48 : (0 : ℝ) < 48 := by norm_num
  have hm : 1 ≤ (100000 : ℕ) := by norm_num
  obtain ⟨c, hcg, Lw, hw⟩ := mixedRowScaleWindow e δ M c₀ K K' he hc₀ hc₀₁
  obtain ⟨A, hA, La, hLa⟩ := h_dyadic_two_source_majorants 48 cSrc h48 hc e he
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨B, ηb, hB, hηb, Lb, hLb⟩ := h_common_boundary_bulk_arm_norms 48 cSrc e
    h48 hc he δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cb, Ca, hSupply⟩ := hsupply
  -- The test is at a given inverse history and scale. The mixture is needed
  -- when applying these estimates to the integrated incoming arm.
  have _ := h_incoming_two_point_positive_mixture
  obtain ⟨ηs, hηs, hspatial⟩ := h_dyadic_spatial_row_rate 48 cSrc h48 hc 100000 hm e he
    Cb Ca δ c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨ηe, hηe, hearlier⟩ := h_dyadic_earlier_row_rate 48 cSrc h48 hc 100000 hm e he
    50 1 (by norm_num) one_pos Cb Ca δ c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  let Δ := min 1 (min (e / 48) (min ηb (min ηs ηe)))
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔs : Δ ≤ ηs := by dsimp [Δ]; exact min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _)))
  have hΔe : Δ ≤ ηe := by dsimp [Δ]; exact min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_right _ _)))
  let q := 3 + Δ / 2
  have hq : 3 < q := by dsimp [q]; linarith
  have hq₄ : q ≤ 4 := by
    have : Δ ≤ 1 := min_le_left _ _
    dsimp [q]; linarith
  have hqe : 48 * (q - 3) ≤ e := by
    have : Δ ≤ e / 48 := min_le_of_right_le (min_le_left _ _)
    dsimp [q]; linarith
  have hqe' : q - 3 ≤ e := by linarith
  obtain ⟨ts, hts, hspatial⟩ := hspatial M q hq (by dsimp [q]; linarith)
  obtain ⟨te, hte, hearlier⟩ := hearlier M q hq (by dsimp [q]; linarith) e he
  let t := min ts te
  have ht : 0 < t := lt_min hts hte
  obtain ⟨R, r, cut, CI, Cweak, Cop, Cprof, Cmark, Cform, D, Le, hLe⟩ := hSupply t ht
  obtain ⟨Cs, hCs, Ls, hLs⟩ := hspatial t ht (min_le_left _ _) 0 0 1 1 0
    R r R r cut CI Cweak Cop Cprof Cmark Cform D D D D D D D D
  obtain ⟨_, _, Ce, hCe, Lr, hLr⟩ := hearlier t ht (min_le_right _ _) 0 0 1 1 0
    R r R r cut CI Cweak Cop Cprof Cmark Cform D D D D D D D D 1 one_pos
  let B₁ := max 1 B
  have hB₁ : 0 < B₁ := one_pos.trans_le (le_max_left _ _)
  let C := max (Cs * (A * B₁)) (Ce * B + Ce / c)
  have hC : 0 < C := (mul_pos hCs (mul_pos hA hB₁)).trans_le (le_max_left _ _)
  refine ⟨C, hC, Lw + La + Lb + Le + Ls + Lr, ?_⟩
  intro L hL T hhist β hβ htime hT G χ V d k m a h qPart x₀ atχ hat H τ coeff
    source factor good err herrm herr z hz u block mass ρ normRow v hv bv pv j loss
  have hstand := hLe L (by omega) δ M c₀ K K' T hhist
  obtain ⟨hL₁, hwindow⟩ := hw L (by omega)
  obtain ⟨hd, hd₃, hdV, hGlow, hlog⟩ := hwindow T hhist β hβ htime hT
  have hd₁ : d ≤ 1 := hd₃.trans (by norm_num)
  have hG₀ : 0 ≤ G := (mul_pos hcg (Real.rpow_pos_of_pos hd (0.287 : ℝ))).le.trans hGlow
  have hV₁ : V ≤ 1 := Z6.Auxiliary521.flowV_le_one hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hu : d ^ (48 : ℝ) ≤ u := (le_div_iff₀ hχ).mpr hz.1
  have hu₀ := (Real.rpow_pos_of_pos hd (48 : ℝ)).trans_le hu
  have hv₀ := (Real.rpow_pos_of_pos hd (48 : ℝ)).trans_le hv.1
  have hvs : v * χ ∈ Set.Icc x₀ χ :=
    ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, mul_le_of_le_one_left hχ.le hv.2⟩
  have hb : (bv : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hat (v * χ) hvs).1).trans_lt hβ
  obtain ⟨hPv, hOne, hTest⟩ := mixedRowIncomingTest hL₁ hb hβ hv₀.le hv.2
  let major (i : Fin 2) (x : Fin 6 → ℤ) :=
    ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
  obtain ⟨_, _, _, hmass, hlow, hhigh⟩ :=
    (hLa L (by omega) T hhist β hβ htime hT atχ hat).2.2 err herrm herr z hz
  have hmajorSummable (i : Fin 2) : Summable (fun x => (major i x).toReal) :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass i))
  have hsum (i : Fin 2) (x : Fin 6 → ℤ) :=
    mixedRowConvolutionHasSum (hmajorSummable i) (fun _ => ENNReal.toReal_nonneg)
      (fun x => (hPv x).1) (fun x => (hPv x).2) x
  have hnorms := ((hLb L (by omega) T hhist β hβ htime hT atχ hat).2.2.2.2.2 v hv).1
  have h3 : scaledNorm L β (ENNReal.ofReal (3/2 : ℝ)) pv ≤ ENNReal.ofReal B₁ := by
    refine (hnorms (3/2) (by constructor <;> norm_num)).trans ?_
    norm_num
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h1 : scaledNorm L β 1 pv ≤ ENNReal.ofReal (B₁ * v) :=
    hOne.trans_le (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hv₀.le (le_max_left _ _)))
  obtain ⟨hlo, hhi⟩ := mixedRowMajorantLoss hd hd₁ hu₀ hA he hlog
  have hs j p hp := hLs L (by omega) T hstand β hβ htime hT atχ hat err herrm herr z hz
    j pv (fun x => ∑' y, (major j y).toReal * pv (x-y))
    (fun x => (hPv x).1) (hsum j) p hp
  obtain ⟨hfirst, hsecond⟩ := mixedRowSpatialPair hCs hA hB₁ hd hdV hV₁ hu₀ hv₀.le
    (Real.rpow_pos_of_pos hd (7/100 : ℝ)) he heε hq hq₄ hqe'
    (hlow.trans (ENNReal.ofReal_le_ofReal hlo))
    (hhigh.trans (ENNReal.ofReal_le_ofReal (show _ ≤ _ from hhi.trans_eq (by ring))))
    h3 h1 hs j
  have hheight : (if j = 0 then 1 else d ^ (7/100 : ℝ)) = h j := by
    dsimp [h, d]
    fin_cases j <;> rfl
  rw [hheight] at hfirst hsecond
  have hh : 0 < h j := by
    rw [← hheight]
    split_ifs <;> positivity
  have hlarge₀ : Cs * (A * B₁) ≤ C := le_max_left _ _
  have hlarge₁ : Ce * B + Ce / c ≤ C := le_max_right _ _
  refine ⟨hfirst.trans (ENNReal.ofReal_le_ofReal ?_),
    hsecond.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · dsimp only [loss]
    gcongr
    exact Real.rpow_nonneg (hd.trans_le hdV).le _
  · dsimp only [loss]
    gcongr
    exact Real.rpow_nonneg (hd.trans_le hdV).le _
  intro huhalf
  have htest : ((∑' x, ENNReal.ofReal (pv x)) + eLpNorm pv 2 Measure.count +
      (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * pv x))) ≤ ENNReal.ofReal (d ^ (-1 : ℝ)) := by
    refine hTest.trans ?_
    rw [Real.rpow_neg_one, ← ENNReal.ofReal_ofNat, ← one_div]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hd).mpr (by linarith))
  have hqnorm : scaledNorm L β (ENNReal.ofReal (q / 2)) pv ≤ ENNReal.ofReal (B * d ^ (-e)) :=
    (hnorms (q / 2) ⟨by linarith, by linarith⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mixedRowIncomingExponent hd hv.1 hv.2 hq hqe) hB.le))
  have her := (hLr L (by omega) T hstand β hβ htime hT atχ hat err herrm herr z hz huhalf
    j pv (fun x => (hPv x).1) htest).1
  refine (mixedRowEarlierAbsorb hCe hB hcg hd hd₁ hu hGlow he.le heε' ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · exact her.trans (add_le_add (mul_le_mul' le_rfl hqnorm) le_rfl)
  · dsimp only [loss]; gcongr

end Auxiliary2475
end Z6
