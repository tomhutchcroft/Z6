module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Switching.Small

/-!
# Switching: from separating bonds to pairs of clusters

The identity between open separating bonds and closed bonds joining two clusters, the derivative of
the two-point function in the clock, and the bound on pairs with a small cluster.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:switch`. -/
theorem cutIdentity (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (hm : ∀ u v, Measurable (fun ω => b ω u v)) :
    (∫⁻ ω, openTest x b ω ∂percolationMeasure L β) /
      ENNReal.ofReal (chiReal L β * nCut L β) =
    (∫⁻ ω, closedTest L x b ω ∂percolationMeasure L β) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  exact Switching.cutIdentity_proof L hL β hb hs x b hm

/-- Source: `tp:switch`. -/
theorem joinLaw (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hb : 0 < β) (hs : Subcritical L β) :
    0 < flowG L β ∧
    HasDerivAt (flowTime L) (flowG L β * chiReal L β) (β : ℝ) ∧
    HasSum (sigmaLaw L β) 1 ∧ ∀ x : Pt,
    HasDerivAt (fun t => tau L (intAt L t) x)
      (chiReal L β * sigmaLaw L β x) (flowTime L β) ∧
    sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2) ∧
    sigmaLaw L β x ≤ (flowG L β)⁻¹ *
      ∑' v : Pt, interaction L v * ∑' u : Pt,
        normalizedTwoPoint L β u * normalizedTwoPoint L β (x - v - u) := by
  exact Switching.joinLaw_proof L hL β hb hs

/-- Source: `tp:prefix`. -/
theorem maximalPrefix (ω : Config) (hfin : (cluster ω 0).Finite) (x : Pt)
    (S : Finset Bond) (hS : ∀ f ∈ S, f ∈ pivotalBonds ω 0 x)
    (e : Bond) (he : e ∈ S)
    (hmax : ∀ f ∈ S, (originSide ω f).ncard ≤ (originSide ω e).ncard) :
    ∃ u : Pt, u ∈ e.1 ∧ u ∈ originSide ω e ∧
      (∀ f ∈ S, f ≠ e → f ∈ pivotalBonds (Function.update ω e false) 0 u) ∧
      S.card ≤ 1 + pivotalDist (Function.update ω e false) 0 u := by
  exact Switching.maximalPrefix_proof ω hfin x S hS e he hmax

/-- Source: `tp:small`. -/
theorem smallSide :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let h := (t ^ (-α)) ^ (1/4 : ℝ)
      let p := rarePiece L β h
      (∀ u, 0 ≤ p u ∧ p u ≤ normalizedTwoPoint L β u) ∧
      Summable p ∧ (∑' u, p u) ≤ C / t^20 ∧
      volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
        ENNReal.ofReal (C * h^(1/4 : ℝ)) ∧
      ∀ x, len L t ^ 6 / (flowG L β * chiReal L β ^ 2) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then 0 else contact L A B) ≤
          2 * h ^ (1/4 : ℝ) * scaledMu L β x + rareTerm L β h x := by
  exact Switching.smallSide_proof

end Z6.TwoPoint
end
