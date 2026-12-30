module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.External.Harris

/-! # Common-cluster bounds on the exterior deficits -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary552

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem cluster_eq_of_connection {U : Finset Site} {ω : Config} {u v : Site}
    (h : v ∈ clusterOff U ω u) : clusterOff U ω v = clusterOff U ω u := by
  obtain ⟨hu, hv⟩ := h
  rw [clusterOff_of_notMem (Auxiliary257.notMem_of_mem_cluster_closeAt hu hv), clusterOff_of_notMem hu]
  exact cluster_eq_of_mem hv

private theorem measurable_connection (U : Finset Site) (u v : Site) :
    MeasurableSet {ω | v ∈ clusterOff U ω u} :=
  (Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem v)

private theorem deficit_algebra {common distinct joint product : ℝ}
    (hsum : common + distinct = joint) (hpos : product ≤ joint) :
    product - distinct ≤ common ∧ common - (product - distinct) = joint - product := by
  constructor <;> linarith

private theorem vertex_bounds (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u z v y : Site) :
    let μ := percolationMeasure L β
    let common := μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}
    let joint := μ {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v}
    let deficit := vertexDeficit L β U u z v y
    0 ≤ deficit ∧ deficit ≤ common.toReal ∧
    common.toReal - deficit = joint.toReal -
      (twoPointOff L β U u z * twoPointOff L β U v y).toReal := by
  intro μ common joint deficit
  refine ⟨Auxiliary47.vertexDeficit_nonneg L β U u z v y, ?_⟩
  let J := {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v}
  let S := {ω | v ∈ clusterOff U ω u}
  have hcommon : J ∩ S =
      {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u} := by
    ext ω
    constructor
    · rintro ⟨⟨hz, hy⟩, hv⟩
      exact ⟨hz, hv, cluster_eq_of_connection hv ▸ hy⟩
    · rintro ⟨hz, hv, hy⟩
      exact ⟨⟨hz, (cluster_eq_of_connection hv).symm ▸ hy⟩, hv⟩
  have hdistinct : J \ S =
      {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧ v ∉ clusterOff U ω u} := by
    ext ω
    exact and_assoc
  have hsum := measureReal_inter_add_sdiff (μ := μ) (s := J) (t := S)
    (measurable_connection U u v)
  rw [hcommon, hdistinct] at hsum
  apply deficit_algebra hsum
  rw [ENNReal.toReal_mul]
  exact percolationMeasure_harris_events L β (Auxiliary47.off_connection_upper U u z)
    (Auxiliary47.off_connection_upper U v y) (measurable_connection U u z)
    (measurable_connection U v y)

private theorem product_le_sum (a b : ℝ≥0∞) (p q : ℕ) :
    a ^ p * b ^ q ≤ a ^ (p + q) + b ^ (p + q) := by
  rw [pow_add, pow_add]
  rcases le_total a b with h | h
  · exact le_add_left (by gcongr)
  · exact le_add_right (by gcongr)

private theorem joint_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (p q : ℕ) (u v : Site) :
    (∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ p *
      ((clusterOff U ω v).encard : ℝ≥0∞) ^ q ∂percolationMeasure L β) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω =>
    product_le_sum ((clusterOff U ω u).encard : ℝ≥0∞) ((clusterOff U ω v).encard : ℝ≥0∞)
      p q) ?_
  have hm : Measurable fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p + q) :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U u)).pow_const (p + q)
  rw [lintegral_add_left hm]
  exact ENNReal.add_lt_top.mpr
    ⟨Auxiliary47.offMoment_lt_top hβ U (p + q) u, Auxiliary47.offMoment_lt_top hβ U (p + q) v⟩

private theorem moment_partition (μ : Measure Config) (U : Finset Site)
    (p q : ℕ+) (u v : Site) :
    let F := fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
      ((clusterOff U ω v).encard : ℝ≥0∞) ^ (q : ℕ)
    (∫⁻ ω in {ω | v ∈ clusterOff U ω u},
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ) +
      (∫⁻ ω in {ω | clusterOff U ω u ≠ clusterOff U ω v}, F ω ∂μ) =
      ∫⁻ ω, F ω ∂μ := by
  intro F
  let S := {ω | v ∈ clusterOff U ω u}
  have hs : MeasurableSet S := measurable_connection U u v
  have hcommon : (∫⁻ ω in S,
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ) =
      ∫⁻ ω in S, F ω ∂μ := by
    apply setLIntegral_congr_fun hs
    intro ω hω
    simp only [F, cluster_eq_of_connection hω, pow_add]
  rw [hcommon]
  by_cases hv : v ∈ U
  · have hzero : F = fun _ => 0 := by
      funext ω
      simp [F, clusterOff_of_mem hv, q.pos.ne']
    simp [hzero]
  have hdiff : {ω | clusterOff U ω u ≠ clusterOff U ω v} = Sᶜ := by
    ext ω
    change clusterOff U ω u ≠ clusterOff U ω v ↔ v ∉ clusterOff U ω u
    constructor
    · exact fun h hvu => h (cluster_eq_of_connection hvu).symm
    · intro h heq
      apply h
      rw [heq]
      exact ⟨hv, mem_cluster_self _ v⟩
  rw [hdiff]
  exact lintegral_add_compl F hs

private theorem moment_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (p q : ℕ+) (u v : Site)
    (harris : offMoment L β U p u * offMoment L β U q v ≤
      ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
        ((clusterOff U ω v).encard : ℝ≥0∞) ^ (q : ℕ) ∂percolationMeasure L β) :
    let μ := percolationMeasure L β
    let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
    let joint := ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
      ((clusterOff U ω v).encard : ℝ≥0∞) ^ (q : ℕ) ∂μ
    let deficit := offDeficit L β U p q u v
    offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧ joint < ⊤ ∧
    0 ≤ deficit ∧ deficit ≤ common.toReal ∧
    common.toReal - deficit =
      joint.toReal - (offMoment L β U p u).toReal * (offMoment L β U q v).toReal := by
  intro μ common joint deficit
  have hc : common < ⊤ := lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
    (Auxiliary47.offMoment_lt_top hβ U ((p : ℕ) + (q : ℕ)) u)
  have hj : joint < ⊤ := joint_finite hβ U p q u v
  refine ⟨Auxiliary47.offMoment_lt_top hβ U p u, Auxiliary47.offMoment_lt_top hβ U q v, hc, hj,
    Auxiliary47.offDeficit_nonneg hβ U p q p.pos q.pos u v, ?_⟩
  have hsum := congrArg ENNReal.toReal (moment_partition μ U p q u v)
  rw [ENNReal.toReal_add hc.ne (ne_top_of_le_ne_top hj.ne (setLIntegral_le_lintegral _ _))]
    at hsum
  have hprod := ENNReal.toReal_mono hj.ne harris
  rw [ENNReal.toReal_mul] at hprod
  exact deficit_algebra hsum hprod

private theorem restricted_eq_closeAt (U : Finset Site) (ω : Config) :
    (fun e : Bond => if ∀ x ∈ e.1, x ∈ (↑U : Set Site)ᶜ then ω e else false) =
      closeAt U ω := by
  funext e
  by_cases h : ∃ x ∈ U, x ∈ e.1
  · have hn : ¬ ∀ x ∈ e.1, x ∈ (↑U : Set Site)ᶜ := by
      obtain ⟨x, hx, he⟩ := h
      exact fun hall => hall x he hx
    simp only [closeAt, h, hn, ite_true, ite_false]
  · have ha : ∀ x ∈ e.1, x ∈ (↑U : Set Site)ᶜ :=
      fun x he hx => h ⟨x, hx, he⟩
    rw [ite_eq_left ha, closeAt, ite_eq_right h]

end Auxiliary552

open Auxiliary552

set_option linter.unusedVariables false in
/-- The two upper bounds use the common-cluster term in the same deleted domain. -/
theorem exterior_deficit_common_cluster_bounds_of_inputs
    (h_increasing_distinct_cluster_comparison : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ j, r j ∈ D),
    let μ := percolationMeasure L β
    let shape := fun (ω : Bond → Bool) (j : Fin m) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      let A := cluster σ (r j)
      (A, {e : Bond | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})
    let distinct := fun ω => Function.Injective (fun j => (shape ω j).1)
    let independent := fun (ω : Fin m → Bond → Bool) j => shape (ω j) j
    (∀ f : (Fin m → Set (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞, Monotone f →
      Measurable f →
      (∫⁻ ω in {ω | distinct ω}, f (shape ω) ∂μ) ≤
        ∫⁻ ω, f (independent ω) ∂Measure.pi (fun _ : Fin m => μ)) ∧
    (∀ f : Fin m → Set (Fin 6 → ℤ) × Set Bond → ℝ≥0∞,
      (∀ j, Monotone (f j)) → (∀ j, Measurable (f j)) →
      (∏ j, ∫⁻ ω, f j (shape ω j) ∂μ) ≤ ∫⁻ ω, ∏ j, f j (shape ω j) ∂μ))
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) :
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      let joint := ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
        ((clusterOff U ω v).encard : ℝ≥0∞) ^ (q : ℕ) ∂μ
      let deficit := offDeficit L β U p q u v
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧ joint < ⊤ ∧
      0 ≤ deficit ∧ deficit ≤ common.toReal ∧
      common.toReal - deficit =
        joint.toReal - (offMoment L β U p u).toReal * (offMoment L β U q v).toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      let common := μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}
      let joint := μ {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v}
      let deficit := vertexDeficit L β U u z v y
      0 ≤ deficit ∧ deficit ≤ common.toReal ∧
      common.toReal - deficit = joint.toReal -
        (twoPointOff L β U u z * twoPointOff L β U v y).toReal := by
  intro μ
  refine ⟨?_, vertex_bounds L β U⟩
  intro p q u v
  apply moment_bounds hβ U p q u v
  by_cases hu : u ∈ U
  · rw [offMoment_of_mem L β hu p.pos.ne', zero_mul]
    exact bot_le
  by_cases hv : v ∈ U
  · rw [offMoment_of_mem L β hv q.pos.ne', mul_zero]
    exact bot_le
  -- The second clause of the comparison is Harris for the two cluster powers.
  let r : Fin 2 → Fin 6 → ℤ := fun i => if i = 0 then u else v
  let k : Fin 2 → ℕ := fun i => if i = 0 then p else q
  let f := fun (i : Fin 2) (s : Set (Fin 6 → ℤ) × Set Bond) =>
    (s.1.encard : ℝ≥0∞) ^ k i
  have hr : ∀ i, r i ∈ (↑U : Set (Fin 6 → ℤ))ᶜ := by
    intro i
    unfold r
    split
    · exact hu
    · exact hv
  have hf : ∀ i, Monotone (f i) := by
    intro i A B h
    exact pow_le_pow_left₀ bot_le (ENat.toENNReal_le.2 (Set.encard_le_encard h.1)) _
  have hm : ∀ i, Measurable (f i) := fun i =>
    (Bridge.measurable_coe_encard.comp measurable_fst).pow_const (k i)
  have h := (h_increasing_distinct_cluster_comparison L β hβ 2 _ r hr).2 f hf hm
  simp only [Fin.prod_univ_two, f, k, r, ite_true, one_ne_zero, ite_false,
    restricted_eq_closeAt] at h
  simpa only [offMoment, clusterOff_of_notMem hu, clusterOff_of_notMem hv] using h

end Z6
