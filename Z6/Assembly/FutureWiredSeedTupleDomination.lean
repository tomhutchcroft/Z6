module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureWiredSeedTupleDomination
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSprinkling

/-! # Assembly of tuple domination for two wired seeds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

private theorem futureVolumeExteriorFormulaInput
    (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let Δ := (βt : ℝ) - βs
  let θ := chiReal L βs / chiReal L βt
  let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
  let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
    ∂percolationMeasure L βt
  total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
  (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
  ∀ w : Site → ℂ,
    (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
    (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
    (∀ᵐ ω ∂percolationMeasure L βt,
      (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
        Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
    Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
      (percolationMeasure L βt) ∧
    (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
      (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
        ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt) := by
  exact future_volume_exterior_formula (L := L) (βs := βs) (βt := βt) hL hst hβt A hA

private theorem futureVolumeSprinklingInput
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      let Site := Fin 6 → ℤ
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
      (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
        let term := fun w : Site =>
          (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
        Summable term ∧
        futureJoinProb L βs βt A v ≤
          (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
      (∀ A : Finset Site, A.Nonempty →
        seedSpatialMoment L βs βt 0 A < ⊤ ∧
        D βs βt A ≤ chiReal L βs / chiReal L βt +
          chiReal L βs * ((βt : ℝ) - βs)) ∧
      chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) := by
  exact future_volume_sprinkling κ hκ

/-- The conditional law wires both seeds, puts later percolation off their union, and uses common
residual clocks on every exterior bond incident to either seed. -/
theorem future_wired_seed_tuple_domination
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
  let scale := fun (A B : Finset Site) =>
    susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
  ∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ u v : Site,
      scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
        merged A B q ≠ merged B A q} ≤
        scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
    ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
      scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
        (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
        scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
          seedLaw {q | ∀ b, v b ∈ single B q} := by
  exact future_wired_seed_tuple_domination_of_inputs @cluster_conditioning_indep
    futureVolumeExteriorFormulaInput futureVolumeSprinklingInput hL hst hβt

end Z6
