module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SpatialForcingIdentity
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.SpatialMassFirstDerivative

/-!
# Spatial forcing identity assembly

eq:spatial-forcing
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem mergerGeneratorInput :
    ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β := by
  intro Λ instF instD J hJ f β hβ
  exact @merger_generator_deriv Λ instF instD J hJ f β hβ

private theorem forcingDefinitionInput :
    ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    let denom := flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β
    (∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) b) →
    DifferentiableWithinAt ℝ (derivWithin s₂ (Ici 0)) (Ici 0) β →
    spatialSecondMoment L β < ⊤ ∧ susceptibility L β < ⊤ ∧
    0 < denom ∧ 0 < flowS L β ∧
    s₂ β = chiReal L β * corrLength L β ^ 2 ∧
    s₂ β = chiReal L β ^ 2 * flowS L β ∧
    HasDerivWithinAt (flowTime L) (flowG L β * chiReal L β) (Ici 0) β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) β ∧
    uRate L β = timeDeriv L (fun b => Real.log (flowS L b)) β ∧
    ∀ F_S : ℝ,
      F_S = derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β / denom - 6 - 4 * uRate L β ↔
        HasDerivWithinAt (derivWithin s₂ (Ici 0))
          ((F_S + 6 + 4 * uRate L β) * denom) (Ici 0) β := by
  intro L hL β hβ0 hβ
  exact spatial_forcing_definition_identity (L := L) (β := β) hL hβ0 hβ

private theorem boxTruncationInput :
    ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)) := box_truncation

/-- **Forcing identity for `F_S`.** For `0 < β < β_c` (`𝔰₂ > 0`, so `F_S` is defined), `𝔰₂` is twice
differentiable at `β`, the bracket below is an integral of an integrable function, `|z|² 𝓡(z)` is
summable, and, with `F_S = ∂²_β 𝔰₂/(G²χ²𝔰₂) - 6 - 4γ_S` (eq:FS-definition, written out), `F_S =
[4⟨(S₁ - Gχa)(T_A - GχI_A) - |p_A|²⟩ - ∑_z |z|² 𝓡(z)]/(G²χ³ξ²)`, `𝓡 = 𝒫 + 2𝒬`.
`0 < β` because `F_S` divides by `𝔰₂`, which vanishes at `β = 0`. -/
theorem spatial_forcing_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    Integrable (fun ω => finLift (fun A =>
        ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
            ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
    derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
      (4 * clusterAverageReal L β (finLift fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal -
                  flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) -
          ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  exact spatial_forcing_identity_of_inputs.{0}
    mergerGeneratorInput
    (@cluster_conditioning_indep)
    forcingDefinitionInput
    boxTruncationInput
    (@subcritical_uniform_integrability)
    (@spatial_mass_first_derivative) hL hβ0 hβ

end Z6
