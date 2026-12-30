module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.VolumeForcingIdentity
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.SpatialMassIdentities
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.MomentGenerator

/-!
# Assembly of the volume forcing identity

eq:volume-forcing
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

universe u

private theorem mergerGeneratorInput :
    ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
    (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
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
        atTop (𝓝 0)) := by
  intro L
  exact box_truncation L

/-- **Forcing identity for `F_V`.** Below `β_c`, `m₂` is twice differentiable at `β`, `P₂ < ∞`, the
bracket `⟨a q₁₁ + q₁₂⟩` is an integral of an integrable function, and, with `F_V = ∂²_β
m₂/(G²χ²m₂) - 12 - 6γ_V - (2/3)γ_V²` (eq:FV-definition, written out), `F_V = 6 Var_[2](D₁) + 6
Cov̂(D₁, D₂) - (3P₂ + 6⟨a q₁₁ + q₁₂⟩)/(G²χ³ζ)`. -/
theorem volume_forcing_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    lossP2 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
        2 / 3 * vRate L β ^ 2 =
      6 * secondBiasedVar L β (attachRate L β 1) +
        6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
        (3 * (lossP2 L β).toReal +
            6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
              boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β) := by
  exact volume_forcing_identity_of_inputs.{0}
    mergerGeneratorInput
    @cluster_conditioning_indep
    @marked_attachment_means
    @spatial_mass_identities
    boxTruncationInput
    @subcritical_uniform_integrability
    @moment_generator
    hL hβ

end Z6
