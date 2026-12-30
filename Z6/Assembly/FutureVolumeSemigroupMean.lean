module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeSemigroupMean
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ChiBijection

/-! # Assembly of the future-volume semigroup and its biased mean -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law. -/
theorem future_volume_semigroup_mean
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
  let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
    susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
      ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
  let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
    (chiReal L b / (chiReal L c * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
  let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
  (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
  (∀ f : Set Site → ℝ≥0∞, Measurable f →
    (∀ A : Finset Site, A.Nonempty →
      Ppos βs βt 0 A = 0 ∧
      (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
      ∀ g : Set Site → ℝ≥0∞, Measurable g →
        Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
    (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
      Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
    volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
  (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
    Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
    (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
      ∫ q, f q.1 ∂rootedLaw L βt) ∧
  (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
    MemLp (fun q => f q.1) p (rootedLaw L βt) →
    (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
      Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
        (seedLaw βs βt)) ∧
    eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
      Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) := by
  exact future_volume_semigroup_mean_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    @chi_bijection hL hst hβt

end Z6
