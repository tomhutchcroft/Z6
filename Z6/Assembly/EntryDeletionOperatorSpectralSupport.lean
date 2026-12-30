module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Proofs.EntryDeletionOperatorSpectralSupport
import Z6.Proofs.EntryDeletionIncrementKernel
import Z6.Proofs.EntryPairEnergyTreeBound

/-!
# Assembly of the deletion operator spectral support

entry:deletion-spectrum
-/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

noncomputable section

namespace Z6

/-- Use the same volume-biased coordinates as the increment bound. Squared unnormalized norms are χ
times the squared norms in these coordinates. The volume-square test is at zero frequency. The
power bound applies to all increment-dominated vectors before the two spectral tests are
specialized. -/
theorem entry_deletion_operator_spectral_support {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let χ := chiReal L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
    let H := ⨆ z, K z
    let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
    let ρ := χ * (H + 2 * U).toReal
    let T := fun (f : Set Site → ℂ) A =>
      (flowG L β * χ : ℝ) * contactOperator L β f A
    let D := fun θ (f : Set Site → ℂ) A =>
      let X := fourierMark θ
      let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
      (χ : ℂ) * Jhat * X A * clusterInner L β X f - T f A
    let norm := fun f : Set Site → ℂ =>
      (ENNReal.ofReal χ * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let lift := fun (f : Set Site → ℂ) A => ((A.encard : ℝ≥0∞).toReal : ℂ) * f A
    let increment := fun (b : Site → ℝ≥0∞) (B C : Finset Site) =>
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let volSquare : Set Site → ℂ := fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)
    H + 2 * U < ⊤ ∧
    (∀ b : Site → ℝ≥0∞,
      let t := contractedPairKernel L β b
      let b' := J ⋆ᵣ₊ (fun z => susceptibility L β * t 0 * τ z +
        2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)
      let μ := fun z => τ z / susceptibility L β
      (∀ z, contractedPairKernel L β b' z / susceptibility L β =
        K z * t 0 + 2 * (K ⋆ᵣ₊ (fun w => μ w * t w)) z) ∧
      (⨆ z, contractedPairKernel L β b' z) ≤
        susceptibility L β * (H + 2 * U) * (⨆ z, t z)) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ, ∀ b : Site → ℝ≥0∞, (∀ z, b (-z) = b z) →
      (∀ B C : Finset Site, B ⊆ C → ‖lift f C - lift f B‖ₑ ≤ increment b B C) →
      ∀ m : ℕ, norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
        (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
    (∀ θ, ∀ f : Set Site → ℂ, ∀ b : Site → ℝ≥0∞,
      (f = fourierMark θ ∧ b = atom ∨ θ = 0 ∧ f = volSquare ∧ b = fun _ => 1) →
      (∀ m : ℕ,
        norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
          (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
      ∃ spectral : Measure ℝ, IsFiniteMeasure spectral ∧ spectral (Set.Icc (-ρ) ρ)ᶜ = 0 ∧
        ∀ m : ℕ, Integrable (fun x : ℝ => ((x ^ m : ℝ) : ℂ)) spectral ∧
          (χ : ℂ) * clusterInner L β f ((D θ)^[m] f) =
            ∫ x, ((x ^ m : ℝ) : ℂ) ∂spectral) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ,
      clusterInner L β (fourierMark θ) f = 0 → T f = -(D θ f)) := by
  exact entry_deletion_operator_spectral_support_of_inputs.{0, 0}
    (fun _ hL' _ hβ' θ => entry_deletion_increment_kernel hL' hβ' θ)
    (fun _ _ hβ' b hb => entry_pair_energy_tree_bound hβ' b hb)
    (@spectral_measure_support) hL hβ

end Z6
