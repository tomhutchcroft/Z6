module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the exterior volume increasing cap split -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

/-- The capped and tail measures are the two explicit specializations of the seed/contact construction
of clockMuK. -/
theorem clock_exterior_volume_increasing_cap_split
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ : ℝ, 1 ≤ Λ →
        let ζ := zetaReal L β
        let capSize := ENNReal.ofReal (Λ * ζ)
        let hcap (a : ℝ≥0∞) := a * min a capSize
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let cap (A : Finset Site) (_ _ : Site) :=
          Real.toNNReal (min (normalizedVolume L β A) Λ / Λ)
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        Monotone hcap ∧ Monotone htail ∧
        (∀ a : ℕ, (a : ℝ≥0∞) ^ 2 = hcap a + htail a) ∧
        (∀ (U : Finset Site) (x y : Site), x ∉ U → y ∉ U →
          offMoment L β U 1 x < ⊤ ∧
          (∀ h ∈ [hcap, htail],
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            0 ≤ deficit h U x y)) ∧
        clockMuK L β = μ hcap + μ htail ∧
        (∀ φ : ℕ → ℝ≥0∞,
          (∫⁻ N, φ N ∂μ hcap) / ENNReal.ofReal (cycleUnitU L β 2 * ζ) ≤
            ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure)) ∧
        (∀ A : Finset Site, let Z := normalizedVolume L β A
          Λ * (Z ^ 2 * min Z Λ / Λ) ≤ Z ^ 3) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 3)) ≤
          ENNReal.ofReal C := by
  exact Z6.clock_exterior_volume_increasing_cap_split_of_inputs
    Z6.stopped_normalized_volume_moments
    (fun L β A x E hE => Z6.cluster_conditioning_indep L β A x hE)
    δ M_B c₀ K K' hc₀ hc₀₁

end Z6
