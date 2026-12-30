module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ChiBijection

/-! # Future volume exterior formula -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- An additive mark is a sum of its site weights. The signed or complex formula is on its absolutely
integrable carrier. -/
theorem future_volume_exterior_formula
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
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
  exact future_volume_exterior_formula_of_inputs
    (fun L β A x E hE => cluster_conditioning_indep L β A x (E := E) hE)
    (fun L hL => chi_bijection (L := L) hL) hL hst hβt A hA

end Z6
