module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstDistinctGraphComparisonC22Aux
import Z6.Foundations.Brackets

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Re-rooting of the three exposure sums of the odd-first comparison

Translation covariance of the laws of `J^o`, `G` and the identified graph measures, and the
resulting root independence; the one-position path, which has no odd position, is handled directly
(`J^o = G` there).
-/

public section

namespace Z6
namespace Auxiliary2414

theorem closeAt_shift (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    closeAt (U.image (· + z)) (shiftConfig z ω) = shiftConfig z (closeAt U ω) := by
  funext e
  obtain ⟨e', rfl⟩ := (bondTranslate z).surjective e
  rw [shiftConfig_apply_bondTranslate]
  unfold closeAt
  rw [shiftConfig_apply_bondTranslate]
  have hc : (∃ b ∈ U.image (· + z), b ∈ (bondTranslate z e').1) ↔ ∃ b ∈ U, b ∈ e'.1 := by
    constructor
    · rintro ⟨b, hb, hbe⟩
      rw [Finset.mem_image] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      refine ⟨c, hc, ?_⟩
      have h : c + z ∈ e'.1.map (· + z) := hbe
      rw [Sym2.mem_map] at h
      obtain ⟨d, hd, hdc⟩ := h
      rwa [add_right_cancel hdc] at hd
    · rintro ⟨c, hc, hce⟩
      exact ⟨c + z, Finset.mem_image_of_mem _ hc, Sym2.mem_map.mpr ⟨c, hce, rfl⟩⟩
  simp only [hc]

theorem clusters_shift (s : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    ((s.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈ clusters (shiftConfig z ω) ↔
      (s : Set (Fin 6 → ℤ)) ∈ clusters ω := by
  rw [Finset.coe_image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y - z, ?_⟩
    have h := cluster_shiftConfig z ω (y - z)
    rw [sub_add_cancel, hy] at h
    exact ((Set.image_injective.mpr (add_left_injective z)) h).symm
  · rintro ⟨x, hx⟩
    exact ⟨x + z, by rw [cluster_shiftConfig, hx]⟩

theorem clustersOff_shift (U s : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    ((s.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈
        clustersOff (U.image (· + z)) (shiftConfig z ω) ↔
      (s : Set (Fin 6 → ℤ)) ∈ clustersOff U ω := by
  rw [Finset.coe_image]
  simp only [clustersOff, Set.mem_ofPred_eq]
  rw [closeAt_shift]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨y - z, ?_, ?_⟩
    · rwa [mem_image_add] at hy
    · have h' := cluster_shiftConfig z (closeAt U ω) (y - z)
      rw [sub_add_cancel, ← h] at h'
      exact (Set.image_injective.mpr (add_left_injective z)) h'
  · rintro ⟨x, hx, h⟩
    refine ⟨x + z, ?_, ?_⟩
    · rwa [mem_image_add, add_sub_cancel_right]
    · rw [cluster_shiftConfig, ← h]

theorem oddUnion_shift (g : ContactGraph) (A : Fin g.n → Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    g.oddUnion (fun j => (A j).image (· + z)) = (g.oddUnion A).image (· + z) := by
  unfold ContactGraph.oddUnion
  rw [Finset.biUnion_image]

theorem meas_clusters (s : Finset (Fin 6 → ℤ)) :
    MeasurableSet {c : Bond → Bool | (s : Set (Fin 6 → ℤ)) ∈ clusters c} := by
  have h : {c : Bond → Bool | (s : Set (Fin 6 → ℤ)) ∈ clusters c} =
      ⋃ x ∈ s, {c | cluster c x = (s : Set (Fin 6 → ℤ))} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [← Finset.mem_coe, ← hy]; exact mem_cluster_self c y, hy⟩
    · rintro ⟨x, -, h⟩
      exact ⟨x, h⟩
  rw [h]
  exact Finset.measurableSet_biUnion s fun x _ => measurableSet_cluster_eq x _

theorem meas_clustersOff (U s : Finset (Fin 6 → ℤ)) :
    MeasurableSet {c : Bond → Bool | (s : Set (Fin 6 → ℤ)) ∈ clustersOff U c} := by
  have h : {c : Bond → Bool | (s : Set (Fin 6 → ℤ)) ∈ clustersOff U c} =
      ⋃ x ∈ s, ({c | x ∉ U} ∩ closeAt U ⁻¹' {c | cluster c x = (s : Set (Fin 6 → ℤ))}) := by
    ext c
    simp only [clustersOff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, by rw [← Finset.mem_coe, h]; exact mem_cluster_self _ y, hy, h.symm⟩
    · rintro ⟨x, -, hx, h⟩
      exact ⟨x, hx, h.symm⟩
  rw [h]
  exact Finset.measurableSet_biUnion s fun x _ =>
    (MeasurableSet.const _).inter (measurable_closeAt U (measurableSet_cluster_eq x _))

theorem nonempty_of_clusters {s : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (h : (s : Set (Fin 6 → ℤ)) ∈ clusters ω) : s.Nonempty := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [← Finset.mem_coe, ← hy]; exact mem_cluster_self ω y⟩

theorem nonempty_of_clustersOff {U s : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (h : (s : Set (Fin 6 → ℤ)) ∈ clustersOff U ω) : s.Nonempty := by
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, by rw [← Finset.mem_coe, hy]; exact mem_cluster_self _ y⟩

theorem meas_imp {α : Type*} [MeasurableSpace α] (p : Prop) {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {x | p → x ∈ s} := by
  by_cases hp : p
  · simpa [hp] using hs
  · simp [hp]

theorem meas_forall_imp {α ι : Type*} [MeasurableSpace α] [Countable ι] (p : ι → Prop)
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet {x | ∀ i, p i → x ∈ s i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => meas_imp (p i) (hs i)

theorem meas_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet {x | ∀ i, x ∈ s i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter hs

variable {g : ContactGraph} {a : Fin g.n → ℕ}

/-- Root independence of the odd-first sum `J^o`. -/
theorem jo_reroot (L : ℕ) (β : ℝ≥0) (r r' : Fin g.n) (F : LabelledTest g a)
    (hFi : Auxiliary164.Ex.Internal F) (hF : InvT F) :
    exposureSum L β g r
      (fun ω A => (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
        ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a F =
    exposureSum L β g r'
      (fun ω A => (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
        ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a F := by
  refine exposureSum_reroot L β r r' _ _ F hFi hF ?_ ?_ ?_ ?_ ?_
  · intro z ω A
    simp only [oddUnion_shift, clusters_shift, clustersOff_shift, image_add_inj]
  · intro z ω A i
    cases h : g.odd i
    · simp only [Bool.false_eq_true, ite_false]
      rw [oddUnion_shift, closeAt_shift]
    · simp only [ite_true]
  · intro ω A h i
    cases hi : g.odd i
    · exact nonempty_of_clustersOff (h.2.2 i hi)
    · exact nonempty_of_clusters (h.1 i hi)
  · intro A
    exact (meas_forall_imp (fun i => g.odd i = true) _ fun i =>
      measurable_pi_apply none (meas_clusters (A i))).inter ((MeasurableSet.const _).inter
        (meas_forall_imp (fun i => g.odd i = false) _ fun i =>
          measurable_pi_apply (some i) (meas_clustersOff (g.oddUnion A) (A i))))
  · intro A i
    cases h : g.odd i
    · simp only [Bool.false_eq_true, ite_false]
      exact (measurable_closeAt _).comp (measurable_pi_apply _)
    · simp only [ite_true]
      exact measurable_pi_apply _

/-- Root independence of the genuine graph sum `G`. -/
theorem g_reroot (L : ℕ) (β : ℝ≥0) (r r' : Fin g.n) (F : LabelledTest g a)
    (hFi : Auxiliary164.Ex.Internal F) (hF : InvT F) :
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F =
    exposureSum L β g r'
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F := by
  refine exposureSum_reroot L β r r' _ _ F hFi hF ?_ ?_ ?_ ?_ ?_
  · intro z ω A
    simp only [Function.Injective, clusters_shift, image_add_inj]
  · intro z ω A i
    rfl
  · intro ω A h i
    exact nonempty_of_clusters (h.1 i)
  · intro A
    exact (meas_forall (fun i => (fun ω : Option (Fin g.n) → Bond → Bool => ω none) ⁻¹'
      {c | (A i : Set (Fin 6 → ℤ)) ∈ clusters c}) fun i =>
        measurable_pi_apply none (meas_clusters (A i))).inter (MeasurableSet.const _)
  · intro A i
    exact measurable_pi_apply _

/-- Root independence of an identified graph sum. -/
theorem id_reroot (L : ℕ) (β : ℝ≥0) (r r' : Fin g.n) (F : LabelledTest g a)
    (hFi : Auxiliary164.Ex.Internal F) (hF : InvT F) (R : Fin g.n → Fin g.n → Prop) :
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ ∀ i j, A i = A j ↔ R i j)
      (fun ω _ _ => ω none) a F =
    exposureSum L β g r'
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ ∀ i j, A i = A j ↔ R i j)
      (fun ω _ _ => ω none) a F := by
  refine exposureSum_reroot L β r r' _ _ F hFi hF ?_ ?_ ?_ ?_ ?_
  · intro z ω A
    simp only [clusters_shift, image_add_inj]
  · intro z ω A i
    rfl
  · intro ω A h i
    exact nonempty_of_clusters (h.1 i)
  · intro A
    exact (meas_forall (fun i => (fun ω : Option (Fin g.n) → Bond → Bool => ω none) ⁻¹'
      {c | (A i : Set (Fin 6 → ℤ)) ∈ clusters c}) fun i =>
        measurable_pi_apply none (meas_clusters (A i))).inter (MeasurableSet.const _)
  · intro A i
    exact measurable_pi_apply _

theorem cutoffWeight_shift (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (z : Fin 6 → ℤ) :
    cutoffWeight L β g γ (fun j => (A j).image (· + z)) = cutoffWeight L β g γ A := by
  unfold cutoffWeight normalizedVolume
  simp only [Set.encard_coe_eq_coe_finsetCard, card_image_add]

theorem inv_cut (L : ℕ) (β : ℝ≥0) (γ : ℝ) (H : LabelledTest g a) (hH : InvT H) :
    InvT (withCutoff L β g a γ H) := by
  unfold InvT at hH ⊢
  intro z η A ℓ v
  simp only [withCutoff]
  rw [cutoffWeight_shift, ← hH z η A ℓ v]

theorem internal_cut (L : ℕ) (β : ℝ≥0) (γ : ℝ) (H : LabelledTest g a)
    (hH : Auxiliary164.Ex.Internal H) : Auxiliary164.Ex.Internal (withCutoff L β g a γ H) := by
  intro η η' A ℓ v h
  simp only [withCutoff]
  rw [hH η η' A ℓ v h]

theorem closeAt_empty (ω : Bond → Bool) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

theorem clustersOff_empty (ω : Bond → Bool) : clustersOff ∅ ω = clusters ω := by
  ext B
  simp only [clustersOff, closeAt_empty, Set.mem_ofPred_eq, Finset.notMem_empty,
    not_false_eq_true, true_and, clusters, Set.mem_range]
  exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

/-- Without odd positions and with a single position, `J^o = G`. -/
theorem jo_eq_g_single (L : ℕ) (β : ℝ≥0) (r : Fin g.n) (F : LabelledTest g a)
    (hodd : ∀ i, g.odd i = false) (hsub : ∀ i j : Fin g.n, i = j) :
    exposureSum L β g r
      (fun ω A => (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
        ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a F =
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F := by
  let e : Option (Fin g.n) ≃ Option (Fin g.n) := Equiv.swap none (some r)
  let σ := MeasurableEquiv.piCongrLeft (fun _ : Option (Fin g.n) => Bond → Bool) e
  have hσ : MeasurePreserving σ (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β)
      (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) :=
    measurePreserving_piCongrLeft (fun _ : Option (Fin g.n) => percolationMeasure L β) e
  have hσω : ∀ ω, σ ω none = ω (some r) := by
    intro ω
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Option (Fin g.n) =>
      Bond → Bool) e ω (some r)
    have he : e (some r) = none := Equiv.swap_apply_right _ _
    rw [he] at h
    exact h
  have hU : ∀ A : Fin g.n → Finset (Fin 6 → ℤ), g.oddUnion A = ∅ := by
    intro A
    unfold ContactGraph.oddUnion
    simp [hodd]
  unfold exposureSum
  conv_rhs => rw [← hσ.lintegral_comp_emb σ.measurableEmbedding]
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  have hlaw : ((∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
        ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
      ↔ ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (σ ω none)) ∧ Function.Injective A) := by
    simp only [hσω, hU, clustersOff_empty]
    constructor
    · rintro ⟨-, -, h⟩
      refine ⟨fun i => ?_, fun i j _ => hsub i j⟩
      rw [hsub i r]
      exact h r (hodd r)
    · rintro ⟨h, -⟩
      refine ⟨fun i hi => by simp [hodd i] at hi, fun i j hi => by simp [hodd i] at hi,
        fun i _ => ?_⟩
      rw [hsub i r]
      exact h r
  have hη : (fun i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) =
      fun _ => σ ω none := by
    funext i
    rw [hσω, hU, closeAt_empty, hsub i r]
    simp [hodd r]
  simp only [hlaw, hη]

end Auxiliary2414
end Z6
