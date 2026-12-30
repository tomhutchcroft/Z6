module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Inputs.Ledger
import Z6.TwoPoint.Inputs.Lattice
import Z6.TwoPoint.Inputs.LateScales
import Z6.TwoPoint.Inputs.Profiles

/-!
# Inputs: facts taken from the library

The clock and its inverse at late times, Parseval on the lattice, and the late scalar and Fourier
profiles, all read off from the library.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

-- Sufficiently large and sufficiently late are always in this order.
/-- Source: `tp:clock`. -/
theorem lateScales :
    ∀ᶠ L : ℕ in atTop,
      (∀ t : ℝ, 0 ≤ t → Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t) ∧
      (∀ t : ℝ, 0 < t → ContDiffAt ℝ 1 (len L) t) ∧
      Tendsto (fun t : ℝ => t * flowLambda L (intAt L t)) atTop (𝓝 (2/21)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
        let β := intAt L t
        let v := Real.sqrt (zetaReal L β)
        c * v ≤ nCut L β ∧ nCut L β ≤ C * v ∧
        contactMult L β = continuumC4 / flowLambda L β) ∧
      (∀ᶠ t : ℝ in atTop, 0 < len L t ∧
        ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t) ∧
      (∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r) ∧
      Tendsto (fun r : ℝ => hitTime L r / (2 * Real.log r)) atTop (𝓝 1) ∧
      ∀ (βc : ℝ≥0) (cS : ℝ), criticalIntensity L = βc → SAmplitude L βc cS →
        Tendsto (fun r : ℝ => runS L r * (2 * Real.log r) ^ (1/21 : ℝ)) atTop (𝓝 cS) :=
  Inputs.lateScales_proof

-- Pure lattice lemmas. The unit torus carries Haar probability.
/-- Source: `tp:lattice`. -/
theorem latticeBounds (q : Pt → ℝ) (hqs : HasSum q 1) :
    (∫ θ : UnitAddTorus (Fin 6), ‖∑' x, (q x : ℂ) • mFourier x θ‖ ^ 2) =
      (∑' x, q x ^ 2) :=
  Inputs.parseval q hqs.summable.abs

/-- Source: `tp:stops`. -/
theorem energyFromZ6
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ ∧
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤
            ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4) :=
  Inputs.energy Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

/-- Source: `tp:profiles`. -/
theorem profiles :
    ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      let β := intAt L t
      let ξ := len L t
      ξ^6 * (∑' u, (markedKernel L β u)^2) ≤ C ∧
      WeakBound (ξ^6) (C * (1 + Real.log t)^2) (normalizedTwoPoint L β) ∧
      ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * ξ ≤ t ^ (1/2000000 : ℝ) →
      let ψ := profileAt L β θ
      let f := substMark L β θ
      |phi L β θ - ψ| + ‖markedKernelHat L β θ - (ψ : ℂ)^2‖ ≤ C * t ^ (-(1/40) : ℝ) ∧
      ‖clusterInner L β f (contactOperator L β f) - (ψ : ℂ)^4‖ ≤ C * t ^ (-(1/700) : ℝ) ∧
      (torusFreqNorm θ * ξ ≤ 1 →
        volumeBiasedReal L β (fun A => ‖contactOperator L β (fourierMark θ) A -
          (ψ : ℂ) * fourierMark θ A‖) ≤ C * t ^ (-(45/100) : ℝ)) :=
  Inputs.profiles_proof

end Z6.TwoPoint
end
