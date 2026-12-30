module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.EntryEarlyWindowScaleSumOfInputsAux
import all Z6.Proofs.EntryEarlyWindowScaleSumOfInputsAux2
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.ChiBijection
import Z6.Assembly.ChiDivergence

/-!
# Inputs and history for the early-window scale sum

Then the history in the susceptibility coordinate (an inverse of `chiReal`), the sign of the
deleted derivative, and the absolute continuity used for variation of constants.
-/

public section
open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6.Auxiliary2551

set_option linter.unusedVariables false in
private def SpatialIn : Prop :=
  ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ η : ℝ, 0 < η ∧ ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let V := flowV L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        Real.exp (∫ r in s..χ, coeff r A x y / r)
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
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
              scaledNorm L β p h

set_option linter.unusedVariables false in
private def EarlierIn : Prop :=
  ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ η : ℝ, 0 < η ∧ ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∀ ς : ℝ, 0 < ς →
    ∃ n : ℕ, m ≤ n ∧
    ∀ Cenv : ℝ, 0 < Cenv →
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let χ := chiReal L β
      let V := flowV L β
      let d := entryJ L
      let ξ := corrLength L β
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        Real.exp (∫ r in s..χ, coeff r A x y / r)
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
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
          normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P)

set_option linter.unusedVariables false in
private def BulkIn : Prop :=
  ∀ (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ Cb C η : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < η ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let d := entryJ L
      let ξ := corrLength L β
      let a := twoSourceExponent
      let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let v₀ := d ^ k
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc (v₀*χ) χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
        let pv (v : ℝ) (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L (atχ (v*χ)) (x-z)
        let rawBulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
          (cMix * Real.log (1 / d) ^ 4 * markedKernel L (atχ (v*χ)) x)
        let bulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
          (pv v x * cMix * Real.log (1 / d) ^ 4 / v)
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
              ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j-1))

set_option linter.unusedVariables false in
private def RemainderIn : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ Cb P cSrc C : ℝ, 0 < Cb ∧ 0 < P ∧ 0 < cSrc ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let d := entryJ L
      let ξ := corrLength L β
      let k : ℝ := 48
      let x₀ := d ^ k * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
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
          cSrc * H ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
          scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * d ^ P)) ∧
        let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
          if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
          else ∫⁻ s in Set.Icc x₀ χ,
            let g := cSrc * H ^ 4 * markedKernel L (atχ s) (z-x)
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
          if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3)

set_option linter.unusedVariables false in
private def RowsIn : Prop :=
  ∀ (W cSrc ς Klook : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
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
      (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
        flowG L β ^ (-(3 / 2) : ℝ)) ∧
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
        0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
      scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
      scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
        ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
      (
      let χ := chiReal L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        Real.exp (∫ r in s..χ, coeff r A x y / r)
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
        IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
          {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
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

set_option linter.unusedVariables false in
private def CoarseIn : Prop :=
      ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale

/-- A continuous history in the susceptibility coordinate: an inverse of `chiReal` on
`[1, χ(β)]`. -/
theorem history {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ B : ℝ → ℝ≥0, Continuous B ∧ B (chiReal L β) = β ∧
      ∀ s, 1 < s → s ≤ chiReal L β → B s ≤ β ∧ 0 < B s ∧ chiReal L (B s) = s := by
  set f := chiReal L
  have hsub (x : ℝ) (hx : x ∈ Icc (0 : ℝ) β) : ENNReal.ofReal x < criticalIntensity L := by
    refine lt_of_le_of_lt ?_ hβ
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hx.2
  have hcont : ContinuousOn f (Icc 0 β) := fun x hx =>
    ((Auxiliary745.chi_deriv hL hx.1 (hsub x hx)).2.continuousWithinAt).mono (fun y hy => hy.1)
  have hmono : StrictMonoOn f (Icc 0 β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) β) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    obtain ⟨hG, hd⟩ := Auxiliary745.chi_deriv hL hx.1.le (hsub x (Ioo_subset_Icc_self hx))
    rw [(hd.hasDerivAt (Ici_mem_nhds hx.1)).deriv]
    exact mul_pos hG (sq_pos_of_pos (chiReal_pos (hsub x (Ioo_subset_Icc_self hx))))
  let cl (b : ℝ) : ℝ := max 0 (min b β)
  have hcl (b : ℝ) : cl b ∈ Icc (0 : ℝ) β := ⟨le_max_left _ _, max_le β.2 (min_le_right _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmono : Monotone cl := fun b b' h => max_le_max le_rfl (min_le_min h le_rfl)
  have hcllip (b b' : ℝ) (h : b ≤ b') : cl b' - cl b ≤ b' - b := by
    have := β.2
    simp only [cl, max_def, min_def]
    split_ifs <;> linarith
  let F (b : ℝ) : ℝ := f (cl b) + (b - cl b)
  have hFc : Continuous F :=
    (hcont.comp_continuous hclc hcl).add (continuous_id.sub hclc)
  have hFm : StrictMono F := by
    intro b b' h
    rcases (hclmono h.le).lt_or_eq with hlt | heq
    · have := hmono (hcl b) (hcl b') hlt
      have := hcllip b b' h.le
      simp only [F]; linarith
    · simp only [F, heq]; linarith
  have hf1 (b : ℝ) : 1 ≤ f (cl b) := one_le_chiReal (hsub _ (hcl b))
  have hfβ (b : ℝ) : f (cl b) ≤ f β :=
    hmono.monotoneOn (hcl b) ⟨β.2, le_rfl⟩ (hcl b).2
  have hFs : Function.Surjective F := by
    refine hFc.surjective ?_ ?_
    · refine tendsto_atTop_mono (fun b => ?_) (tendsto_atTop_add_const_right _ (1 - (β : ℝ)) tendsto_id)
      have := hf1 b; have := (hcl b).2; simp only [F, id]; linarith
    · refine tendsto_atBot_mono (fun b => ?_) (tendsto_atBot_add_const_right _ (f β) tendsto_id)
      have := hfβ b; have := (hcl b).1; simp only [F, id]; linarith
  let e := StrictMono.orderIsoOfSurjective F hFm hFs
  have he (x : ℝ) : e x = F x := rfl
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hclβ : cl β = β := by simp [cl]
  have hF0 : F 0 = 1 := by
    simp only [F, hcl0, sub_self, add_zero]
    exact Auxiliary815.chiReal_zero' L
  have hFβ : F β = f β := by
    simp only [F, hclβ, sub_self, add_zero]
  have hsβ : e.symm (f β) = β := by rw [← hFβ, ← he, e.symm_apply_apply]
  refine ⟨fun s => Real.toNNReal (e.symm s), continuous_real_toNNReal.comp e.symm.continuous,
    ?_, ?_⟩
  · simp only
    rw [hsβ, Real.toNNReal_coe]
  · intro s hs1 hsχ
    have hlo : 0 < e.symm s := by
      rw [← e.symm_apply_apply 0, he, hF0]
      exact e.symm.strictMono hs1
    have hhi : e.symm s ≤ β := hsβ ▸ e.symm.monotone hsχ
    have hval : f (e.symm s) = s := by
      have h1 : F (e.symm s) = s := by rw [← he, e.apply_symm_apply]
      have h2 : cl (e.symm s) = e.symm s := by
        simp only [cl, min_eq_left hhi, max_eq_right hlo.le]
      simpa only [F, h2, sub_self, add_zero] using h1
    refine ⟨?_, Real.toNNReal_pos.mpr hlo, ?_⟩
    · rw [← Real.toNNReal_coe (r := β)]; exact Real.toNNReal_le_toNNReal hhi
    · rw [Real.coe_toNNReal _ hlo.le]; exact hval

/-- A later subcritical intensity at any prescribed later flow time. -/
theorem exists_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {T : ℝ} (hT : flowTime L β ≤ T) :
    ∃ β' : ℝ≥0, β ≤ β' ∧ (β' : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β' = T := by
  obtain ⟨hdiv, htop, hlim⟩ := chi_divergence hL
  have hfin : criticalIntensity L ≠ ⊤ := by
    intro h
    rw [h] at htop
    simp only [ENNReal.toNNReal_top] at htop
    have := Auxiliary815.chiReal_zero' L
    simp [chiReal] at this
    rw [htop] at this
    simp at this
  set bc := (criticalIntensity L).toReal
  have hβc : (β : ℝ) < bc := by
    rw [← ENNReal.ofReal_coe_nnreal] at hβ
    exact (ENNReal.ofReal_lt_iff_lt_toReal β.2 hfin).1 hβ
  have hev := hlim.eventually (eventually_ge_atTop (Real.exp T))
  have hev2 : ∀ᶠ b in 𝓝[<] bc, (β : ℝ) < b :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hβc) fun b hb => hb.1
  obtain ⟨b, ⟨hbχ, hbβ⟩, hbc⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have hsub (x : ℝ) (hx : x ∈ Icc (β : ℝ) b) : ENNReal.ofReal x < criticalIntensity L := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal (β.2.trans hx.1) hfin).2
      (lt_of_le_of_lt hx.2 (show b < bc from hbc))
  have hcont : ContinuousOn (chiReal L) (Icc (β : ℝ) b) := fun x hx =>
    ((Auxiliary745.chi_deriv hL (β.2.trans hx.1) (hsub x hx)).2.continuousWithinAt).mono
      (fun y hy => β.2.trans hy.1)
  have hχβ : chiReal L β = Real.exp (flowTime L β) := by
    rw [flowTime, Real.exp_log (chiReal_pos (by simpa using hβ))]
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc hbβ.le hcont
    ⟨by rw [hχβ]; exact Real.exp_le_exp.2 hT, hbχ⟩
  have hx0 : 0 ≤ x := β.2.trans hx.1
  refine ⟨x.toNNReal, ?_, ?_, ?_⟩
  · rw [← Real.toNNReal_coe (r := β)]; exact Real.toNNReal_le_toNNReal hx.1
  · exact hsub x hx
  · rw [flowTime, Real.coe_toNNReal _ hx0, hxv, Real.log_exp]

/-- The deleted intensity derivative is nonnegative (monotonicity of the deleted two-point
function). -/
theorem sigma_nonneg {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    0 ≤ sigmaOff L b U x y := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  obtain ⟨hG, -⟩ := Auxiliary745.chi_deriv hL b.2 hb'
  have hmono : Monotone fun t : ℝ => (twoPointOff L t.toNNReal U x y).toReal := fun t t' h =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (Auxiliary2098.twoPointOff_mono L (Real.toNNReal_le_toNNReal h) U x y)
  rw [sigmaOff, derivWithin_of_mem_nhds (Ici_mem_nhds (NNReal.coe_pos.2 hb0))]
  exact div_nonneg hmono.deriv_nonneg (mul_nonneg hG.le (sq_nonneg _))

/-- Absolute continuity of the deleted two-point function along the history, from the
everywhere derivative and its sign (no lower bound on `G` is needed). -/
theorem history_ac {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (hab : a ≤ b) {B : ℝ → ℝ≥0}
    (hBc : ContinuousOn B (Icc a b))
    (hsub : ∀ s ∈ Icc a b, (B s : ℝ≥0∞) < criticalIntensity L)
    (hpos : ∀ s ∈ Icc a b, 0 < B s)
    (hχ : ∀ s ∈ Icc a b, chiReal L (B s) = s)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    AbsolutelyContinuousOnInterval (fun y => (twoPointOff L (B y) U u v).toReal) a b := by
  let f (y : ℝ) := (twoPointOff L (B y) U u v).toReal
  have hcont : ContinuousOn f (Icc a b) := by
    intro s hs
    have hd := (scale_off_derivative hL (hpos s hs) (hsub s hs) U u v).continuousAt
    have hd' : ContinuousWithinAt
        ((fun t : ℝ => (twoPointOff L t.toNNReal U u v).toReal) ∘ NNReal.toReal ∘ B) (Icc a b) s :=
      ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => (B t : ℝ))
        hd (NNReal.continuous_coe.comp_continuousOn hBc s hs)
    simpa only [f, Function.comp_def, Real.toNNReal_coe] using hd'
  have hder (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) :
      ∀ s ∈ Ioo x y, HasDerivAt f (sigmaOff L (B s) U u v) s := fun s hs =>
    scale_history_derivative hL hBc hsub hpos hχ U u v ⟨hx.trans_lt hs.1, hs.2.trans_le hy⟩
  have hnn : ∀ s ∈ Ioo a b, 0 ≤ sigmaOff L (B s) U u v := fun s hs =>
    sigma_nonneg hL (hpos s (Ioo_subset_Icc_self hs)) (hsub s (Ioo_subset_Icc_self hs)) U u v
  have hint : IntervalIntegrable (fun s => sigmaOff L (B s) U u v) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont (hder a b le_rfl le_rfl) hnn)
  have hI := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => f a) a b :=
    ((LipschitzWith.const (f a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  refine (hC.add hI).congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hcont.mono (Icc_subset_Icc le_rfl hx.2)) (hder a x le_rfl hx.2)
    (hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2))]
  ring

/-- `V` is bounded below at an earlier time from `λ ≍ j` and the comparison of `S`. -/
theorem V_lower {c C j la la' S S' V V' C4 : ℝ} (hC4 : 0 < C4) (hC : 0 < C) (hj : 0 < j)
    (hS' : 0 < S') (hS : S' / 2 ≤ S) (hla : la = C4 * (V ^ 2 / S ^ 3))
    (hla' : la' = C4 * (V' ^ 2 / S' ^ 3)) (hlo : c * j ≤ la) (hhi : la' ≤ C * j)
    (hc : 0 ≤ c) (hV' : c ≤ V') :
    c / (8 * C) * c ^ 2 ≤ V ^ 2 := by
  have hSpos : 0 < S := lt_of_lt_of_le (half_pos hS') hS
  have e1 : V ^ 2 = la * S ^ 3 / C4 := by rw [hla]; field_simp
  have e2 : V' ^ 2 = la' * S' ^ 3 / C4 := by rw [hla']; field_simp
  have k1 : c * j * (S' / 2) ^ 3 / C4 ≤ V ^ 2 := by
    rw [e1]
    have : 0 ≤ S' / 2 := by positivity
    have : 0 ≤ c * j := by positivity
    gcongr
    linarith
  have k2 : c ^ 2 ≤ C * j * S' ^ 3 / C4 := by
    refine (pow_le_pow_left₀ hc hV' 2).trans ?_
    rw [e2]
    gcongr
  calc c / (8 * C) * c ^ 2 ≤ c / (8 * C) * (C * j * S' ^ 3 / C4) := by gcongr
    _ = c * j * (S' / 2) ^ 3 / C4 := by field_simp; ring
    _ ≤ V ^ 2 := k1

/-- `j ≤ V` on the early window, from the coarse inputs: directly on `[s₀/32, s₀]`, and below
`s₀/32` by comparison with the intensity at flow time `s₀/32` (`λ ≍ j`, the `S` ratio). -/
theorem V_ge {L : ℕ} (hL1 : 1 ≤ L) {Cb c Cabs C Cσ Klook A : ℝ} {order : ℕ} {Cmom : ℕ → ℝ}
    (hKlook : 0 ≤ Klook) (hc : 0 < c) (hC : 0 < C)
    (hco :
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale
)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hw1 : entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β)
    (hw2 : flowTime L β ≤ entryS0 L)
    (hdcV : entryJ L ≤ min c (c / (8 * C) * c ^ 2)) (hdS : entryJ L ≤ (1 / (4 * C)) ^ 2)
    (hdle1 : entryJ L ≤ 1) :
    entryJ L ≤ flowV L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < entryJ L := entryJ_pos hL1
  have hVpos : 0 < flowV L β := flowV_pos hβ'
  have hH : 0 ≤ Real.log (1 / entryJ L) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hd |>.2 hdle1)
  have hs0 : 0 ≤ entryS0 L := by rw [entryS0]; positivity
  obtain ⟨-, -, -, -, hblk1, hblk2⟩ := hco
  rcases le_or_gt (entryS0 L / 32) (flowTime L β) with ht | ht
  · obtain ⟨-, -, hcV', -⟩ := hblk2 β hβ ht hw2
    exact hdcV.trans ((min_le_left _ _).trans hcV')
  · obtain ⟨β', -, hβ'c, ht'⟩ := exists_time hL1 hβ ht.le
    have hs32 : entryS0 L / 32 ≤ entryS0 L := by linarith only [hs0]
    obtain ⟨hCbt, -, hcV', -⟩ := hblk2 β' hβ'c ht'.ge (ht'.trans_le hs32)
    have hKH : 0 ≤ Klook * Real.log (1 / entryJ L) := mul_nonneg hKlook hH
    have hCbβ' : Cb * entryR L ≤ flowTime L β' := by linarith only [hCbt, hKH]
    have hCbβ : Cb * entryR L ≤ flowTime L β := by linarith only [hCbt, ht', hw1]
    have hgap : |flowTime L β' - flowTime L β| ≤ Klook * Real.log (1 / entryJ L) := by
      rw [abs_of_nonneg (by linarith only [ht', ht])]; linarith only [ht', hw1]
    obtain ⟨-, hχ', -, hξ', hlamlo, -, hSr, -⟩ :=
      hblk1 β' hβ'c hCbβ' (ht'.trans_le hs32) β hβ hCbβ hw2 hgap
    obtain ⟨-, -, -, -, -, hlamhi, -, -⟩ :=
      hblk1 β' hβ'c hCbβ' (ht'.trans_le hs32) β' hβ'c hCbβ' (ht'.trans_le hs32)
        (by simp only [sub_self, abs_zero]; exact hKH)
    have hsmallS : C * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2 := by
      have hsq : Real.sqrt (entryJ L) ≤ 1 / (4 * C) := by
        rw [show 1 / (4 * C) = Real.sqrt ((1 / (4 * C)) ^ 2) from
          (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt hdS
      have hsd : 0 < Real.sqrt (entryJ L) := Real.sqrt_pos.2 hd
      have hlm := Real.abs_log_mul_self_lt (Real.sqrt (entryJ L)) hsd (Real.sqrt_le_one.2 hdle1)
      have hlog : Real.log (1 / entryJ L) = -2 * Real.log (Real.sqrt (entryJ L)) := by
        rw [one_div, Real.log_inv, Real.log_sqrt hd.le]; ring
      have hdd : entryJ L = Real.sqrt (entryJ L) * Real.sqrt (entryJ L) :=
        (Real.mul_self_sqrt hd.le).symm
      have hneg : -(Real.log (Real.sqrt (entryJ L)) * Real.sqrt (entryJ L)) ≤ 1 :=
        (neg_le_abs _).trans hlm.le
      calc C * entryJ L * Real.log (1 / entryJ L)
          = 2 * C * Real.sqrt (entryJ L) *
              (-(Real.log (Real.sqrt (entryJ L)) * Real.sqrt (entryJ L))) := by
            rw [hlog]; nth_rewrite 1 [hdd]; ring
        _ ≤ 2 * C * Real.sqrt (entryJ L) * 1 := by gcongr
        _ ≤ 2 * C * (1 / (4 * C)) * 1 := by gcongr
        _ = 1 / 2 := by field_simp; ring
    have hXlo : 1 / 2 ≤ (xiSqReal L β / xiSqReal L β') / (chiReal L β / chiReal L β') := by
      have := (abs_le.1 hSr).1; linarith only [this, hsmallS]
    have hχβ : 0 < chiReal L β := chiReal_pos hβ'
    have hSβ' : 0 < flowS L β' := div_pos hξ' hχ'
    have hSβ : flowS L β' / 2 ≤ flowS L β := by
      have heq : flowS L β = (xiSqReal L β / xiSqReal L β') / (chiReal L β / chiReal L β') *
          flowS L β' := by
        simp only [flowS]; field_simp
      rw [heq]; nlinarith only [hXlo, hSβ']
    have hV2 := V_lower (C4 := continuumC4) (by unfold continuumC4; positivity) hC hd hSβ' hSβ
      rfl rfl hlamlo hlamhi hc.le hcV'
    have hd2 : entryJ L ^ 2 ≤ flowV L β ^ 2 := by
      refine le_trans ?_ hV2
      have h1 : entryJ L ≤ c / (8 * C) * c ^ 2 := hdcV.trans (min_le_right _ _)
      nlinarith only [h1, hdle1, hd]
    exact (pow_le_pow_iff_left₀ hd.le hVpos.le two_ne_zero).1 hd2

end Z6.Auxiliary2551
end
