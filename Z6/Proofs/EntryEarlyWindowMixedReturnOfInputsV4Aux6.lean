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
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux3
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux4
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux5

/-!
# Early-window mixed return: the exploration estimate from the inputs

`rows_of_inputs` proves the exploration estimate `‖R_χ(J * μ)‖_(10⁵) ≤ R G V² j^(-247/250)` on the
early window `s₀/32 ≤ t ≤ s₀`. The incoming arm is decomposed by the early incoming mixture at `W =
48` (`exploration_le_arms`). The eight arm pairs with an entry or error arm are `O(j³)` by
`entry_early_window_mixed_return_entry_and_exceptional_rows`
(entry:analytic#early-entry-exceptional-rows). The good-good pair is bounded by `good_pair_j` with
the block rows of `entry_early_window_spatial_row_rate` at `p = q₀/2` (the factor `V^(1 - q₀/(2p))`
is `1`), the majorant masses `‖K_(u,i)‖₁ ≤ C H⁴ u` of `entry_early_window_rows_and_height`, Young's
inequality and `‖p_v‖_(q₀/2) ≤ C v^(6/q₀ - 2)` of `entry_early_window_bulk_arm_norms`. On the early
window `G, V ≥ c` (coarse inputs), so the case `G < j^(11/40)` of the argument in the paper is empty
and the logarithmic and `j^(-ε)` losses fit in the gap between `j^(-0.152)` and `j^(-0.988)`. All
inputs are used at `Klook = 0`; the history `[j⁴⁸ χ, χ]` of the chart lies in the coarse interval
`[C_b R, s₀]` for large `L` (`chart_flowTime_ge`).
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary2620

set_option linter.unusedVariables false in
theorem rows_of_inputs
    (h_entry_early_window_rows_and_height : ∀ (W cSrc ς Klook : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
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
              ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)))
    (h_entry_early_window_spatial_row_rate : ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
                  scaledNorm L β p h)
    (h_entry_early_window_bulk_arm_norms : ∀ (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
                  ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j-1)))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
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
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_early_window_incoming_mixture : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P) (hKlook : 0 ≤ Klook),
        ∃ Csrc : ℝ, 0 < Csrc ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let x := chiReal L β
          let v₀ := entryJ L ^ W
          let x₀ := v₀ * x
          ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
            (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
            let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
              (twoPointOff L (B y) U u v).toReal
            let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
            let H := Real.log (1 / entryJ L)
            let a := fun U u v y => if τ U u v y = 0 then 0
              else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
            let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
            let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
            ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
            let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
            (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
              (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
                ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v,
              AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
              0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
              b U u v y ≤ major u v y + err U u y v ∧
              σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
            let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
              x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
            (∀ (U : Finset (Fin 6 → ℤ)) u,
              (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
              scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
            ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
              ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
              ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
                normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
                  (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_entry_early_window_mixed_return_entry_and_exceptional_rows : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
        ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (P cSrc Cerr : ℝ), P₀ ≤ P → 0 < cSrc → 0 < Cerr →
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
            flowTime L β ≤ entryS0 L →
            let χ := chiReal L β
            let d := entryJ L
            let k : ℝ := 48
            let m : ℕ := 100000
            let x₀ := d ^ k * χ
            ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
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
            ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
                source s A x y ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
                ENNReal.ofReal (Cerr * d ^ P)) →
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := cSrc * H ^ 4 * markedKernel L (atχ s) (y-x)
                  let e := err s A x y
                  ENNReal.ofReal (factor s A x y * source s A x y *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm i)
                  (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
              (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
                (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3)) :
    ∃ R : ℝ, 0 < R ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))
      (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) ≤
        ENNReal.ofReal (R * flowG L β * flowV L β ^ 2 * entryJ L ^ (-(247 / 250) : ℝ)) := by
  obtain ⟨P₀, hP₀, hexc⟩ := h_entry_early_window_mixed_return_entry_and_exceptional_rows 0 le_rfl
  obtain ⟨Csrc, hCsrc, L₁, -, hexp⟩ := exploration_le_arms
    h_entry_coarse_inputs_for_early_analytic_estimates h_entry_early_window_incoming_mixture
    48 P₀ (by norm_num) hP₀
  obtain ⟨C₈, hC₈, L₈, -, h8⟩ := hexc P₀ Csrc Csrc le_rfl hCsrc hCsrc
  obtain ⟨Cb₁, C₁, hCb₁, hC₁, L₂, -, h1⟩ :=
    h_entry_early_window_rows_and_height 48 Csrc 1 0 (by norm_num) hCsrc one_pos le_rfl
  obtain ⟨Cb₄, hCb₄, η₄, hη₄, h4q⟩ := h_entry_early_window_spatial_row_rate 48 Csrc
    (by norm_num) hCsrc 100000 (by norm_num) (1 / 10) (by norm_num) 0 le_rfl
  obtain ⟨Cb₆, C₆, η₆, hCb₆, hC₆, hη₆, L₆, -, h6⟩ :=
    h_entry_early_window_bulk_arm_norms 48 1 1 (by norm_num) one_pos one_pos 0 le_rfl
  set η' : ℝ := min (η₄ / 2) (1 / 1000) with hη'
  have hη'0 : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'1 : η' ≤ 1 / 1000 := min_le_right _ _
  have hη'4 : η' < η₄ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C₄, hC₄, L₄, -, h4⟩ := h4q (3 + η') (by linarith) (by linarith)
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, Lc, -, hLc⟩ := hco 0 1 1 le_rfl one_pos
  set K : ℝ := 32 * (Cb₁ + Cb₄ + Cb₆ + 48) + 100 with hK
  obtain ⟨LH, hLH⟩ := Filter.eventually_atTop.1 (tendsto_log_rangeCount.eventually_ge_atTop K)
  refine ⟨(C₈ + 8 * Csrc * C₄ * C₁ * C₆ * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) ^ 2) / c ^ 3,
    by positivity, max (max (max L₁ L₈) (max L₂ L₄)) (max (max L₆ Lc) (max LH 1)), ?_⟩
  intro L hL β hβ hs1 hs2 g
  have hL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hL)
  have hL₈ : L₈ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hL)
  have hL₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL)
  have hL₄ : L₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL)
  have hL₆ : L₆ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hL)
  have hLc' : Lc ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hL)
  have hLH' : LH ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL)
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL)
  have hs1' : entryS0 L / 32 - 0 * Real.log (1 / entryJ L) ≤ flowTime L β := by
    rw [zero_mul, sub_zero]; exact hs1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hd0 : 0 < entryJ L := entryJ_pos hL1
  have hd1 : entryJ L ≤ 1 := entryJ_le_one hL1
  obtain ⟨-, -, -, -, -, hlast⟩ := hLc L hLc'
  obtain ⟨-, hcG, hcV, -⟩ := hlast β hβ hs1 hs2
  -- `R` and `H` are large
  have hRK := hLH L hLH'
  have hHeq : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    unfold entryJ; rw [one_div, inv_inv]
  have hReq : entryR L = 1 + Real.log (rangeCount L) := entryR_eq L
  have hH70 : 70 ≤ Real.log (1 / entryJ L) := by rw [hHeq]; linarith
  have hH0 : 0 ≤ Real.log (1 / entryJ L) := by linarith
  -- the chart and the error kernel of the incoming mixture
  obtain ⟨B, hBχ, hBc, hBi, err, herr, herrm, hsrc, hbd⟩ := hexp L hL₁ β hβ hs1 hs2
  have hx₀ : 0 < entryJ L ^ (48 : ℝ) * chiReal L β := by positivity
  have hle : entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L β :=
    mul_le_of_le_one_left hχ.le (Real.rpow_le_one hd0.le hd1 (by norm_num))
  have hBcb : ∀ Cb' : ℝ, 0 < Cb' → Cb' ≤ Cb₁ + Cb₄ + Cb₆ →
      ∀ s ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β),
        B s ≤ β ∧ chiReal L (B s) = s ∧ Cb' * entryR L ≤ flowTime L (B s) := by
    intro Cb' hCb' hCb'le s hs
    refine ⟨(hBi s hs).1, (hBi s hs).2.1, chart_flowTime_ge hL1 hβ hs1 hCb' ?_ hs.1 (hBi s hs).2.1⟩
    rw [hReq]; linarith
  have hB0 : ∀ s ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      B s ≤ β ∧ chiReal L (B s) = s := fun s hs => ⟨(hBi s hs).1, (hBi s hs).2.1⟩
  have hmeas' : ∀ (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
      AEMeasurable (fun s => err A x s y)
        (volume.restrict (Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β))) :=
    fun A x y => herrm A x y
  have hlogs : ∀ s ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      Real.log (chiReal L β / s) ≤ 48 * Real.log (1 / entryJ L) := by
    intro s hs
    rw [← log_ratio hd0 hχ]
    exact Real.log_le_log (div_pos hχ (hx₀.trans_le hs.1))
      (div_le_div_of_nonneg_left hχ.le hx₀ hs.1)
  -- the coarse-interval inputs on the chart
  obtain ⟨-, -, -, -, -, -, h1A⟩ := h1 L hL₂ β hβ hs1' hs2
  obtain ⟨-, -, h1B⟩ := h1A B (hBcb Cb₁ hCb₁ (by linarith))
  have h1C := h1B (fun s A x y => err A x s y) hmeas' (fun s hs A x y => by
    refine ⟨(herr A x s hs).1 y, ?_⟩
    have h := (hsrc A x y s hs).2
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith)
  have h4B := h4 L hL₄ β hβ hs1' hs2 B (hBcb Cb₄ hCb₄ (by linarith))
    (fun s A x y => err A x s y) hmeas' (fun s hs A x y => by
    refine ⟨(herr A x s hs).1 y, ?_⟩
    have h := (hsrc A x y s hs).2
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith)
  obtain ⟨-, -, -, -, -, h6B⟩ := h6 L hL₆ β hβ hs1' hs2 B (hBcb Cb₆ hCb₆ (by linarith))
  -- the eight pairs with an entry or error arm
  have h8' := h8 L hL₈ β hβ hs1' hs2 B hB0 (fun s A x y => err A x s y) hmeas'
    (fun s hs A x y => ⟨(herr A x s hs).1 y, (hsrc A x y s hs).2⟩)
    (fun s hs A x => (herr A x s hs).2)
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at h8'
  -- the good-good pair
  set Φ : ℝ := C₄ * entryJ L ^ (-(1 / 10) : ℝ) *
    (C₁ * Real.log (1 / entryJ L) ^ 4 * (C₆ * entryJ L ^ (-(1 / 20) : ℝ))) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hgp := good_pair_j L β hβ (entryJ L) (Real.log (1 / entryJ L)) Csrc Φ hH0 hCsrc hΦ0
    hx₀ hle B hB0 hBc
    (fun s hs A x y => factor_le_two (fun r => (twoPointOff L (B r) A x y).toReal)
      (fun r => sigmaOff L (B r) A x y) (hx₀.trans_le hs.1) hs.2 hH70 (hlogs s hs))
    (fun s A x y => err A x s y) hmeas'
    (fun s hs A x y => ⟨(herr A x s hs).1 y, (hsrc A x y s hs).2⟩) (fun z hz => by
      intro block mass ρ normRow v hv bv pv j
      obtain ⟨-, -, -, hmaj, -⟩ := h1C z hz
      have hv0 : 0 ≤ v := (Real.rpow_nonneg hd0.le _).trans hv.1
      have hvχ : v * chiReal L β ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β) :=
        ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, mul_le_of_le_one_left hχ.le hv.2⟩
      have hbcrit : ((B (v * chiReal L β) : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
        (ENNReal.coe_le_coe.2 (hBi _ hvχ).1).trans_lt hβ
      have hpvn := (h6B v hv).1 ((3 + η') / 2) ⟨by linarith, by linarith⟩
      obtain ⟨hhas, hyoung⟩ := young_row (L := L) (β := β) _ pv (M := 1)
        (ENNReal.one_le_ofReal.2 (by linarith)) (hmaj j)
        (fun x => pv_nonneg L _ hv0 x) (fun x => pv_le_one hbcrit hv0 hv.2 x) hpvn
      have hT4 := h4B z hz j pv _ (fun x => pv_nonneg L _ hv0 x) hhas
        (ENNReal.ofReal ((3 + η') / 2)) le_rfl
      refine (hT4.trans (mul_le_mul_right hyoung _)).trans ?_
      exact phi_bound hd0 hd1 hη'0 hη'1 hv.1 (hx₀.le.trans hz.1) hz.2 hχ hC₄.le hC₁.le hC₆.le)
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat, log_ratio hd0 hχ] at hgp
  -- assembly
  refine (hbd 100000 (by norm_num)).trans ?_
  refine le_trans (le_of_eq (sum_split _)) ?_
  have hfinal : ENNReal.ofReal (C₈ * entryJ L ^ 3) +
      ENNReal.ofReal (8 * Csrc * Real.log (1 / entryJ L) ^ 4 *
        (48 * Real.log (1 / entryJ L) + 1) ^ 2 * Φ) ≤
      ENNReal.ofReal ((C₈ + 8 * Csrc * C₄ * C₁ * C₆ * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) ^ 2) /
        c ^ 3 * flowG L β * flowV L β ^ 2 * entryJ L ^ (-(247 / 250) : ℝ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (close_real_rows hd0 hd1 rfl hc hcG hcV hC₈.le hCsrc.le
      hC₄.le hC₁.le hC₆.le)
  exact le_trans (add_le_add h8' hgp) hfinal

end Auxiliary2620
end Z6
