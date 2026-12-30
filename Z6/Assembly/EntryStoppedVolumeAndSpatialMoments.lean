module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedVolumeAndSpatialMoments
public import Z6.Assembly.EntryPivotalPointwiseInequalities
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Assembly.EntryInitialWalkComparison

/-! # Stopped volume and spatial moments -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- The constants for the moments and exponential series precede the square stop constant. Jᵢ uses the
same factorial and spatial scale as Uᵢ. The volume series uses the volume-biased Z, and mixed
moments use rooted volume-biased products of normalized volumes and spatial pair moments. -/
theorem entry_stopped_volume_and_spatial_moments :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let scale := entryQJ L * chiReal L β
      let μ := normalizedTwoPoint L β
      let Z := normalizedVolume L β
      let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
      let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
          ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
      let Ji (i : Fin 6) (n : ℕ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
          ((2 * n).factorial * scale ^ n)
      let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
        ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
          ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
      0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
      twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
      DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
      timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
      (∀ i : Fin 6,
        Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
        U i m β ≤ Cmk ∧
        (1 ≤ m →
          U i m 0 = 0 ∧
          (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
          DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
          timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
            (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
      (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
        ENNReal.ofReal C ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
      (1 ≤ k → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk := by
  exact entry_stopped_volume_and_spatial_moments_of_inputs
    (fun L hL β hβ => entry_pivotal_pointwise_inequalities (L := L) (β := β) hL hβ)
    entry_coarse_bootstrap_setup entry_initial_walk_comparison

end Z6
