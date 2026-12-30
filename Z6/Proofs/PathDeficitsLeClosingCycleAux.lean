module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec7
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux

/-!
# Conditioning, rerooting and finiteness for positive closure

We use independence on all bonds touching the tuple, which proves the required multi-cluster
conditioning directly.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary574

abbrev Site := Fin 6 → ℤ
abbrev Cfg := Bond → Bool
abbrev Shape := Finset Site

@[expose] def shapes {m : ℕ} (A : Fin m → Shape) : Fin m → Set Site := fun i => A i

@[expose] def tupleEvent {m : ℕ} (A : Fin m → Shape) : Set Cfg :=
  {ω | (∀ j, (A j : Set Site) ∈ clusters ω) ∧ Function.Injective A}

private theorem clusterEvent_meas (A : Shape) :
    MeasurableSet {ω : Cfg | (A : Set Site) ∈ clusters ω} := by
  rw [show {ω : Cfg | (A : Set Site) ∈ clusters ω} =
    ⋃ x : Site, {ω : Cfg | cluster ω x = (A : Set Site)} by
      ext ω
      simp [clusters]]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x A

theorem tupleEvent_meas {m : ℕ} (A : Fin m → Shape) :
    MeasurableSet (tupleEvent A) := by
  by_cases hi : Function.Injective A
  · rw [show tupleEvent A = ⋂ j, {ω : Cfg | (A j : Set Site) ∈ clusters ω} by
      ext ω
      simp [tupleEvent, hi]]
    exact MeasurableSet.iInter fun j => clusterEvent_meas (A j)
  · simp [tupleEvent, hi]

private theorem touch_cluster_eq {ω ω' : Cfg} {A : Shape} {x : Site}
    (hA : cluster ω x = (A : Set Site))
    (h : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = ω' e) :
    cluster ω' x = (A : Set Site) := by
  rw [← hA]
  apply Set.Subset.antisymm
  · intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact .refl
    | @tail a b hxa hab ih =>
      obtain ⟨hne, he⟩ := hab
      have ha : a ∈ (A : Set Site) := hA ▸ ih
      exact ih.tail ⟨hne, (h _ ⟨a, ha, Sym2.mem_mk_left _ _⟩).trans he⟩
  · intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact .refl
    | @tail a b hxa hab ih =>
      obtain ⟨hne, he⟩ := hab
      have ha : a ∈ (A : Set Site) := hA ▸ hxa
      exact ih.tail ⟨hne, (h _ ⟨a, ha, Sym2.mem_mk_left _ _⟩).symm.trans he⟩

private theorem subset_union {m : ℕ} (A : Fin m → Shape) (j : Fin m) :
    A j ⊆ pathUnion A := fun _ hx => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩

private theorem outside_cluster_eq {m : ℕ} {A : Fin m → Shape} {ω : Cfg}
    (hA : ω ∈ tupleEvent A) {x : Site} (hx : x ∉ pathUnion A) :
    cluster (closeAt (pathUnion A) ω) x = cluster ω x := by
  refine (cluster_mono (Auxiliary13.closeAt_le _ _) x).antisymm ?_
  have hdisj : ∀ y ∈ cluster ω x, y ∉ pathUnion A := by
    intro y hy hyU
    obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hyU
    obtain ⟨r, hr⟩ := hA.1 j
    have hy' : y ∈ cluster ω r := hr ▸ hyj
    have hxr := (cluster_eq_of_mem hy).symm.trans (cluster_eq_of_mem hy')
    have hxj : x ∈ (A j : Set Site) := hr ▸ (hxr ▸ mem_cluster_self ω x)
    exact hx (subset_union A j hxj)
  intro y hy
  change Relation.ReflTransGen _ x y at hy ⊢
  induction hy with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    obtain ⟨hne, he⟩ := hab
    refine ih.tail ⟨hne, ?_⟩
    rw [closeAt, ite_eq_right]
    · exact he
    · rintro ⟨u, hu, hum⟩
      rcases Sym2.mem_iff.mp hum with rfl | rfl
      · exact hdisj u hxa hu
      · exact hdisj u (hxa.tail ⟨hne, he⟩) hu

private theorem outside_iff {m : ℕ} {A : Fin m → Shape} {ω : Cfg}
    (hA : ω ∈ tupleEvent A) (B : Shape) :
    (B : Set Site) ∈ clustersOff (pathUnion A) ω ↔
      (B : Set Site) ∈ clusters ω ∧ B ∉ Set.range A := by
  constructor
  · rintro ⟨x, hx, he⟩
    rw [outside_cluster_eq hA hx] at he
    refine ⟨⟨x, he.symm⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hxB : x ∈ (B : Set Site) := he ▸ mem_cluster_self ω x
    exact hx (subset_union A j (hj.symm ▸ hxB))
  · rintro ⟨⟨x, he⟩, hB⟩
    have hx : x ∉ pathUnion A := by
      intro hx
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨r, hr⟩ := hA.1 j
      have hx' : x ∈ cluster ω r := hr ▸ hxj
      exact hB ⟨j, Finset.coe_injective (hr.symm.trans ((cluster_eq_of_mem hx').symm.trans he))⟩
    exact ⟨x, hx, (outside_cluster_eq hA hx).trans he |>.symm⟩

private def extensionEvent {m : ℕ} (A : Fin m → Shape) (B : Shape) : Set Cfg :=
  tupleEvent A ∩ {ω | (B : Set Site) ∈ clusters ω ∧ B ∉ Set.range A}

private theorem extension_measure (L : ℕ) (β : ℝ≥0) {m : ℕ}
    (A : Fin m → Shape) (B : Shape) :
    percolationMeasure L β (extensionEvent A B) =
      percolationMeasure L β (tupleEvent A) *
        percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff (pathUnion A) ω} := by
  let touch : Set Bond := {e | ∃ a ∈ pathUnion A, a ∈ e.1}
  have hex (ω : Cfg) : (B : Set Site) ∈ clustersOff (pathUnion A) ω ↔
      (B : Set Site) ∈ clusters (closeAt (pathUnion A) ω) ∧
        ∃ x ∈ B, x ∉ pathUnion A := by
    constructor
    · rintro ⟨x, hx, he⟩
      have hxB : x ∈ (B : Set Site) := he ▸ mem_cluster_self _ _
      exact ⟨⟨x, he.symm⟩, x, hxB, hx⟩
    · rintro ⟨⟨r, hr⟩, x, hxB, hx⟩
      exact ⟨x, hx, ((cluster_eq_of_mem (hr ▸ hxB)).trans hr).symm⟩
  have hm : MeasurableSet {ω : Cfg | (B : Set Site) ∈ clustersOff (pathUnion A) ω} := by
    by_cases hb : ∃ x ∈ B, x ∉ pathUnion A
    · simp only [hex, hb, and_true]
      exact (clusterEvent_meas B).preimage (measurable_closeAt (pathUnion A))
    · simpa only [hex, hb, and_false, Set.ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set Cfg))
  rw [show extensionEvent A B = tupleEvent A ∩
      {ω | (B : Set Site) ∈ clustersOff (pathUnion A) ω} by
    ext ω
    exact and_congr_right fun hA => (outside_iff hA B).symm]
  apply Auxiliary218.indep_percolation L β disjoint_compl_right (tupleEvent_meas A) hm
  · intro ω ω' h
    have step (u v : Cfg) (huv : ∀ e ∈ touch, u e = v e) :
        u ∈ tupleEvent A → v ∈ tupleEvent A := by
      rintro ⟨hu, hi⟩
      refine ⟨fun j => ?_, hi⟩
      obtain ⟨x, hx⟩ := hu j
      exact ⟨x, touch_cluster_eq hx (fun e ⟨a, ha, he⟩ =>
        huv e ⟨a, subset_union A j ha, he⟩)⟩
    exact ⟨step ω ω' h, step ω' ω (fun e he => (h e he).symm)⟩
  · intro ω ω' h
    have he : closeAt (pathUnion A) ω = closeAt (pathUnion A) ω' := by
      funext e
      by_cases he : e ∈ touch
      · simp [closeAt, show ∃ a ∈ pathUnion A, a ∈ e.1 from he]
      · simp only [closeAt, ite_eq_right (show ¬ ∃ a ∈ pathUnion A, a ∈ e.1 from he)]
        exact h e he
    simp only [Set.mem_ofPred_eq, hex, he]

@[expose] noncomputable def rootFactor (x : Site) (A : Shape) : ℝ≥0∞ :=
  (A : Set Site).indicator (fun _ => (A.card : ℝ≥0∞)⁻¹) x

private theorem tsum_rootFactor (A : Shape) (ha : A.Nonempty) :
    (∑' x : Site, rootFactor x A) = 1 := by
  unfold rootFactor
  rw [← tsum_subtype, ENNReal.tsum_const, ENat.card_coe_set_eq,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast ha.card_pos.ne') (by simp)

@[expose] noncomputable def anchored (L : ℕ) (β : ℝ≥0) {m : ℕ} (j : Fin m)
    (W : (Fin m → Shape) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A, percolationMeasure L β (tupleEvent A) * W A * rootFactor 0 (A j)

theorem rootBracket_anchored {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {n : ℕ}
    (W : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    rootBracket L β (fun ω A => ∑' p : cycleTuples (n + 1) ω A, W p.1) =
      anchored L β 0 (fun A => W (shapes A)) := by
  let E (A : Fin (n + 1) → Shape) := tupleEvent A ∩ {ω | 0 ∈ A 0}
  have hE (A : Fin (n + 1) → Shape) : MeasurableSet (E A) := by
    refine (tupleEvent_meas A).inter ?_
    by_cases h : 0 ∈ A 0 <;> simp [h]
  have hpoint : ∀ᵐ ω ∂percolationMeasure L β, (∀ x, (cluster ω x).Finite) :=
    Auxiliary45.ae_all_clusters_finite hb
  unfold rootBracket anchored
  calc
    _ = ∫⁻ ω, ∑' A : Fin (n + 1) → Shape, (E A).indicator
        (fun _ => W (shapes A) / (A 0).card) ω ∂percolationMeasure L β := by
      refine lintegral_congr_ae (hpoint.mono fun ω hω => ?_)
      let g : {A : Fin (n + 1) → Shape // ω ∈ E A} →
          cycleTuples (n + 1) ω (cluster ω 0) := fun A =>
        ⟨shapes A.1, A.2.1.1, (fun i j h => A.2.1.2 (Finset.coe_injective h)), by
          obtain ⟨x, hx⟩ := A.2.1.1 0
          have hzero : (0 : Site) ∈ cluster ω x := hx ▸ A.2.2
          exact hx.symm.trans (cluster_eq_of_mem hzero).symm⟩
      have hg : Function.Bijective g := by
        constructor
        · intro a b hab
          exact Subtype.ext (funext fun j => Finset.coe_injective
            (congrFun (congrArg Subtype.val hab) j))
        · intro a
          have ha (j : Fin (n + 1)) : (a.1 j).Finite := by
            obtain ⟨x, hx⟩ := a.2.1 j
            exact hx ▸ hω x
          let A (j : Fin (n + 1)) : Shape := (ha j).toFinset
          have he (j : Fin (n + 1)) : (A j : Set Site) = a.1 j := (ha j).coe_toFinset
          refine ⟨⟨A, ⟨⟨fun j => he j ▸ a.2.1 j, fun i j hij =>
            a.2.2.1 ((he i).symm.trans ((congrArg (fun B : Shape => (B : Set Site)) hij).trans (he j)))⟩, ?_⟩⟩,
            Subtype.ext (funext he)⟩
          have hzero : (0 : Site) ∈ (A 0 : Set Site) := by
            rw [he, a.2.2.2]
            exact mem_cluster_self ω 0
          exact hzero
      change (∑' p : cycleTuples (n + 1) ω (cluster ω 0), W p.1) /
          ((cluster ω 0).encard : ℝ≥0∞) = _
      have hit (A : Fin (n + 1) → Shape) :
          (E A).indicator (fun _ => W (shapes A) / (A 0).card) ω =
            {A | ω ∈ E A}.indicator (fun A => W (shapes A) / (A 0).card) A := by
        simp only [Set.indicator, Set.mem_ofPred_eq]
      simp_rw [hit]
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← tsum_subtype,
        ← (Equiv.ofBijective g hg).tsum_eq]
      refine tsum_congr fun A => ?_
      have he : (A.1 0 : Set Site) = cluster ω 0 := (g A).2.2.2
      change W (shapes A.1) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ =
        W (shapes A.1) / (A.1 0).card
      rw [← he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
    _ = _ := by
      rw [lintegral_tsum fun A => (measurable_const.indicator (hE A)).aemeasurable]
      refine tsum_congr fun A => ?_
      rw [lintegral_indicator_const (hE A)]
      by_cases ha : (0 : Site) ∈ A 0
      · have he : E A = tupleEvent A := by
          ext ω
          simp [E, ha]
        rw [he, rootFactor, Set.indicator_of_mem (show (0 : Site) ∈ (A 0 : Set Site) from ha),
          div_eq_mul_inv]
        ring
      · have he : E A = ∅ := by
          ext ω
          simp [E, ha]
        rw [he, measure_empty, rootFactor,
          Set.indicator_of_notMem (show (0 : Site) ∉ (A 0 : Set Site) from ha)]
        simp only [mul_zero]

@[expose] def move {m : ℕ} (z : Site) : (Fin m → Shape) ≃ (Fin m → Shape) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

theorem move_coe {m : ℕ} (z : Site) (A : Fin m → Shape) (j : Fin m) :
    (move z A j : Set Site) = (· + z) '' (A j : Set Site) := by
  simp [move, Finset.coe_map, Equiv.addRight]

private theorem rootFactor_move {m : ℕ} (z x : Site) (A : Fin m → Shape) (j : Fin m) :
    rootFactor (x + z) (move z A j) = rootFactor x (A j) := by
  have hm : x + z ∈ (move z A j : Set Site) ↔ x ∈ (A j : Set Site) := by
    rw [move_coe]
    exact (add_left_injective z).mem_set_image
  have hc : (move z A j).card = (A j).card := Finset.card_map _
  simp only [rootFactor, Set.indicator, hm, hc]

private theorem tupleEvent_move {m : ℕ} (L : ℕ) (β : ℝ≥0) (z : Site) (A : Fin m → Shape) :
    percolationMeasure L β (tupleEvent (move z A)) =
      percolationMeasure L β (tupleEvent A) := by
  have he : shiftConfig z ⁻¹' tupleEvent (move z A) = tupleEvent A := by
    ext ω
    have hcl (j : Fin m) : (move z A j : Set Site) ∈ clusters (shiftConfig z ω) ↔
        (A j : Set Site) ∈ clusters ω := by
      rw [move_coe]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x - z, (add_left_injective z).image_injective ?_⟩
        rw [← cluster_shiftConfig, sub_add_cancel, hx]
      · rintro ⟨x, hx⟩
        exact ⟨x + z, (cluster_shiftConfig z ω x).trans (congrArg _ hx)⟩
    have hi : Function.Injective (move z A) ↔ Function.Injective A := by
      change Function.Injective (((Equiv.addRight z).finsetCongr : Shape → Shape) ∘ A) ↔ _
      exact ((Equiv.addRight z).finsetCongr.injective).of_comp_iff A
    simp only [Set.mem_preimage, tupleEvent, Set.mem_ofPred_eq, hcl, hi]
  have hp := measurePreserving_shiftConfig L β z
  rw [← hp.map_eq, Measure.map_apply hp.measurable (tupleEvent_meas _), he, hp.map_eq]

theorem anchored_congr_root (L : ℕ) (β : ℝ≥0) {m : ℕ} (i j : Fin m)
    (W : (Fin m → Shape) → ℝ≥0∞) (hW : ∀ z A, W (move z A) = W A) :
    anchored L β i W = anchored L β j W := by
  let t (x y : Site) := ∑' A : Fin m → Shape,
    percolationMeasure L β (tupleEvent A) * W A * rootFactor x (A i) * rootFactor y (A j)
  have ht (x y z : Site) : t (x + z) (y + z) = t x y := by
    unfold t
    rw [← (move z).tsum_eq]
    exact tsum_congr fun A => by rw [tupleEvent_move, hW, rootFactor_move, rootFactor_move]
  have hout : (∑' y, t 0 y) = anchored L β i W := by
    unfold t anchored
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    rw [ENNReal.tsum_mul_left]
    by_cases hj : (A j).Nonempty
    · rw [tsum_rootFactor _ hj, mul_one]
    · have he : tupleEvent A = ∅ := by
        ext ω
        refine iff_false_intro fun h => hj ?_
        obtain ⟨x, hx⟩ := h.1 j
        exact ⟨x, show x ∈ (A j : Set Site) from hx ▸ mem_cluster_self ω x⟩
      simp [he]
  have hin : (∑' x, t x 0) = anchored L β j W := by
    unfold t anchored
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    conv_lhs =>
      arg 1
      ext x
      rw [mul_right_comm (_ * W A)]
    rw [ENNReal.tsum_mul_left]
    by_cases hi : (A i).Nonempty
    · rw [tsum_rootFactor _ hi, mul_one]
    · have he : tupleEvent A = ∅ := by
        ext ω
        refine iff_false_intro fun h => hi ?_
        obtain ⟨x, hx⟩ := h.1 i
        exact ⟨x, show x ∈ (A i : Set Site) from hx ▸ mem_cluster_self ω x⟩
      simp [he]
  rw [← hout, ← hin, ← (Equiv.neg Site).tsum_eq (fun x => t x 0)]
  exact tsum_congr fun y => by simpa using (ht 0 y (-y)).symm

private theorem tupleEvent_cons {m : ℕ} (A : Fin m → Shape) (B : Shape) :
    tupleEvent (Fin.cons B A) = extensionEvent A B := by
  ext ω
  simp only [tupleEvent, extensionEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_injective_iff]
  tauto

private theorem tupleEvent_snoc {m : ℕ} (A : Fin m → Shape) (B : Shape) :
    tupleEvent (Fin.snoc A B) = extensionEvent A B := by
  ext ω
  simp only [tupleEvent, extensionEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_injective_iff]
  tauto

variable {L : ℕ} {β : ℝ≥0} {n : ℕ}

@[expose] noncomputable def q (L : ℕ) (β : ℝ≥0) (U B : Shape) :=
  percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω}

theorem q_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Shape) (u : Site)
    (f : Set Site → ℝ≥0∞) (hf : f ∅ = 0) :
    (∑' B : Shape, q L β U B * (if u ∈ B then f B else 0)) =
      ∫⁻ ω, f (clusterOff U ω u) ∂percolationMeasure L β := by
  let E (B : Shape) := {ω : Cfg | (B : Set Site) ∈ clustersOff U ω}
  have hm (B : Shape) : MeasurableSet (E B) := by
    rw [show E B = ⋃ x : {x : Site // x ∉ U}, {ω : Cfg |
      cluster (closeAt U ω) x = (B : Set Site)} by
      ext ω
      simp [E, clustersOff, eq_comm, and_comm]]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_cluster_eq x B).preimage (measurable_closeAt U)
  let g (B : Shape) := (E B).indicator (fun _ => if u ∈ B then f B else 0)
  calc
    _ = ∫⁻ ω, ∑' B, g B ω ∂percolationMeasure L β := by
      rw [lintegral_tsum fun B => (measurable_const.indicator (hm B)).aemeasurable]
      exact tsum_congr fun B => by rw [lintegral_indicator_const (hm B), mul_comm]; rfl
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
      have hu (B : Shape) (he : ω ∈ E B) (h : u ∈ B) :
          u ∉ U ∧ clusterOff U ω u = B := by
        obtain ⟨x, hx, he⟩ := he
        have h' : u ∈ cluster (closeAt U ω) x := he ▸ h
        have hn := Auxiliary49.not_mem_of_mem_cluster_closeAt hx h'
        exact ⟨hn, (clusterOff_of_notMem hn ω).trans ((cluster_eq_of_mem h').trans he.symm)⟩
      by_cases h : u ∈ U
      · rw [clusterOff_of_mem h, hf]
        refine tsum_eq_zero_iff.mpr fun B => ?_
        by_cases he : ω ∈ E B
        · simp [g, he, show u ∉ B from fun hu' => (hu B he hu').1 h]
        · exact Set.indicator_of_notMem he _
      have ht := (hω u).subset (cluster_mono (Auxiliary13.closeAt_le U ω) u)
      rw [tsum_eq_single ht.toFinset]
      · have he : ω ∈ E ht.toFinset := ⟨u, h, ht.coe_toFinset⟩
        have hmem : u ∈ ht.toFinset := ht.mem_toFinset.mpr (mem_cluster_self _ _)
        simp [g, he, hmem, clusterOff_of_notMem h]
      · intro B hB
        by_cases he : ω ∈ E B
        · have hn : u ∉ B := fun h' => hB (Finset.coe_injective
            ((hu B he h').2.symm.trans ((clusterOff_of_notMem h ω).trans ht.coe_toFinset.symm)))
          simp [g, he, hn]
        · exact Set.indicator_of_notMem he _

private theorem tsum_interaction_le_one (L : ℕ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L b) ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

private theorem tsum_interaction_sub_le_one (L : ℕ) (a : Fin 6 → ℤ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L (b - a)) ≤ 1 :=
  ((Equiv.subRight a).tsum_eq (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L b))).trans_le
    (tsum_interaction_le_one L)

theorem mergeRate_le_encard (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  calc mergeRate L A B ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        refine le_trans ?_ (tsum_interaction_sub_le_one L a)
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
    _ = _ := by simp

theorem merge_tsum (L : ℕ) (A B : Shape) :
    mergeRate L A B = ∑' u : Site, if u ∈ B then ENNReal.ofReal (attachWeight L A u) else 0 := by
  rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (B : Set Site)
    (fun u => ENNReal.ofReal (attachWeight L A u))]
  simp [Set.indicator_apply]

private theorem row (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A : Shape) (k : ℕ) :
    (∑' B : Shape, q L β U B * (mergeRate L A B * (B.card : ℝ≥0∞) ^ k)) ≤
      A.card * volumeMoment L β k := by
  simp_rw [merge_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc
    _ ≤ ∑' u, ENNReal.ofReal (attachWeight L A u) * volumeMoment L β k := by
      refine tsum_le_tsum fun u => ?_
      let f (S : Set Site) := if u ∈ S then (S.encard : ℝ≥0∞) ^ k else 0
      have hf : f ∅ = 0 := by simp [f]
      have h : (∫⁻ ω, f (clusterOff U ω u) ∂percolationMeasure L β) ≤ volumeMoment L β k := by
        by_cases hu : u ∈ U
        · simp [clusterOff_of_mem hu, hf]
        refine le_trans ?_ (Auxiliary49.offMoment_le_volumeMoment L β U k u hu)
        exact lintegral_mono fun ω => by simp [f, clusterOff_of_notMem hu, mem_cluster_self]
      refine Eq.trans_le ?_ (mul_le_mul_right h (ENNReal.ofReal (attachWeight L A u)))
      rw [← q_sum hb U u f hf, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun B => by
        by_cases hB : u ∈ B <;> simp [f, hB, Set.encard_coe_eq_coe_finsetCard, mul_left_comm]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      apply mul_le_mul_left
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      exact (Finset.sum_le_sum fun a _ => tsum_interaction_sub_le_one L a).trans_eq (by simp)

theorem rot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem path_prod (L : ℕ) (A : Fin (n + 1) → Shape) :
    pathWeight L A = ∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ) := by
  rw [pathWeight, Fin.rev_zero]
  symm
  refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ => by simp)
    (fun i _ j _ h => Fin.castSucc_injective _ h) ?_ (fun i _ => by rw [rot])
  intro j hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
  exact ⟨i, Finset.mem_univ _, rfl⟩

theorem cycle_cons [NeZero n] (L : ℕ) (A : Fin n → Shape) (B : Shape) :
    cycleWeight L (shapes (Fin.cons B A)) =
      pathWeight L A * (mergeRate L (A 0) B * mergeRate L (A (Fin.rev 0)) B) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [path_prod, Fin.rev_zero, cycleWeight, Fin.prod_univ_castSucc, finRotate_last]
    simp only [rot, Fin.prod_univ_succ, shapes, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
    rw [Auxiliary45.mergeRate_symm L B (A 0)]
    ring

theorem close [NeZero n] (L : ℕ) (β : ℝ≥0) (F : (Fin n → Shape) → Shape → ℝ≥0∞)
    (W : (Fin (n + 1) → Shape) → ℝ≥0∞)
    (hs : ∀ z A, W (move z A) = W A)
    (hw : ∀ B A, W (Fin.cons B A) = cycleWeight L (shapes (Fin.cons B A)) * F A B) :
    anchored L β 0 W = anchored L β 0 (fun A => pathWeight L A *
      ∑' B, q L β (pathUnion A) B * (mergeRate L (A 0) B *
        mergeRate L (A (Fin.rev 0)) B * F A B)) := by
  rw [anchored_congr_root L β 0 (Fin.succ 0) W hs]
  unfold anchored
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Shape)
  rw [← e.tsum_eq, tsum_prod', tsum_comm]
  refine tsum_congr fun A => ?_
  simp only [e, Fin.consEquiv_apply, tupleEvent_cons, extension_measure, hw, cycle_cons,
    Fin.cons_succ, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, q]
  exact tsum_congr fun B => by ring

private theorem singleton_bound (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → ℝ≥0∞) :
    anchored L β (0 : Fin 1) (fun A => F (A 0)) ≤
      ∫⁻ ω, finLift F (cluster ω 0) ∂percolationMeasure L β := by
  have he := rootBracket_anchored hb (n := 0) (fun A => finLift F (A 0))
  simp only [shapes, finLift_coe] at he
  rw [← he]
  refine lintegral_mono fun ω => ?_
  let a : cycleTuples 1 ω (cluster ω 0) :=
    ⟨fun _ => cluster ω 0, fun _ => ⟨0, rfl⟩, fun _ _ _ => Subsingleton.elim _ _, rfl⟩
  have hu : ∀ b : cycleTuples 1 ω (cluster ω 0), b = a := by
    intro b
    refine Subtype.ext (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact b.2.2.2
  dsimp only
  rw [tsum_eq_single a (fun b h => (h (hu b)).elim), div_eq_mul_inv]
  have h : 1 ≤ ((cluster ω 0).encard : ℝ≥0∞) := by
    exact_mod_cast ENat.toENNReal_le.mpr
      (Set.one_le_encard_iff_nonempty.mpr ⟨0, mem_cluster_self ω 0⟩)
  exact mul_le_of_le_one_right (by simp) (ENNReal.inv_le_one.mpr h)

private theorem path_finite (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → ℝ≥0∞)
    (hf : ∀ k : ℕ, (∫⁻ ω, finLift (fun B => F B * (B.card : ℝ≥0∞) ^ k)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤)
    (m : ℕ) (a : Fin (m + 1) → ℕ) :
    anchored L β 0 (fun A => pathWeight L A * F (A 0) *
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i) < ⊤ := by
  induction m with
  | zero =>
    simpa [Fin.prod_univ_succ, pathWeight_one] using
      (singleton_bound hb (fun B => F B * (B.card : ℝ≥0∞) ^ a 0)).trans_lt (hf (a 0))
  | succ m ih =>
    let j := Fin.last m
    let k := a (Fin.last (m + 1))
    let b (i : Fin (m + 1)) := a i.castSucc + if i = j then 1 else 0
    let V (A : Fin (m + 1) → Shape) := pathWeight L A * F (A 0) *
        ∏ i, ((A i).card : ℝ≥0∞) ^ a i.castSucc
    have he (A : Fin (m + 1) → Shape) :
        pathWeight L A * F (A 0) * (∏ i, ((A i).card : ℝ≥0∞) ^ b i) =
          V A * (A j).card := by
      simp only [V, b, pow_add, Finset.prod_mul_distrib]
      simp [mul_assoc]
    specialize ih b
    simp_rw [he] at ih
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ih (volumeMoment_lt_top hb k))
    unfold anchored
    let e := Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => Shape)
    rw [← e.tsum_eq, tsum_prod', tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    let c := percolationMeasure L β (tupleEvent A) * V A * rootFactor 0 (A 0)
    refine le_trans (b := c * ((A j).card * volumeMoment L β k)) ?_ (by unfold c; exact le_of_eq (by ring))
    refine le_trans ?_ (mul_le_mul_right (row hb (pathUnion A) (A j) k) c)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun B => le_of_eq ?_
    have hz : (Fin.snoc A B : Fin (m + 1 + 1) → Shape) 0 = A 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    simp only [e, Fin.snocEquiv_apply, tupleEvent_snoc, extension_measure, hz,
      path_prod, c, V, Fin.prod_univ_castSucc, Fin.snoc_last,
      ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, j, k, q]
    ring

theorem cycle_finite (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → ℝ≥0∞)
    (hf : ∀ k : ℕ, (∫⁻ ω, finLift (fun B => F B * (B.card : ℝ≥0∞) ^ k)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤)
    (a : Fin (n + 1) → ℕ) :
    anchored L β 0 (fun A => cycleWeight L (shapes A) * F (A 0) *
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i) < ⊤ := by
  let j := Fin.last n
  let b (i : Fin (n + 1)) := a i + if i = j then 1 else 0
  refine lt_of_le_of_lt ?_ (path_finite hb F hf n b)
  unfold anchored
  refine tsum_le_tsum fun A => ?_
  apply mul_le_mul_left
  apply mul_le_mul_right
  have h := mergeRate_le_encard L (A j) (A 0)
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h
  dsimp only
  rw [cycleWeight, Fin.prod_univ_castSucc, finRotate_last, path_prod]
  simp only [rot, shapes, b, pow_add, Finset.prod_mul_distrib]
  simp
  unfold j at h ⊢
  rw [← mul_assoc _ (∏ i, ((A i).card : ℝ≥0∞) ^ a i)]
  refine le_trans ?_ (mul_le_mul_right h _)
  exact le_of_eq (by ring)

@[expose] noncomputable def spread (A : Shape) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ 2)

theorem spread_moments (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    (∫⁻ ω, finLift (fun B => spread B * (B.card : ℝ≥0∞) ^ k)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
  refine Foundations.lintegral_lt_top_of_ball_bound hb _ (by norm_num : (1 : ℝ) ≤ 6)
    (14 + 6 * k) fun ω m hm => ?_
  unfold finLift
  split_ifs with h
  · let A := h.toFinset
    have hc : (A.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 6 := by
      have ht := Foundations.encard_le_of_forall_norm_lt hm
      rw [← h.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at ht
      exact_mod_cast ht
    have ha (x : Site) (hx : x ∈ A) (i : Fin 6) : |(x i : ℝ)| ≤ m := by
      exact_mod_cast Foundations.abs_le_of_norm_lt (hm x (h.mem_toFinset.mp hx)) i
    have hp (x : Site) (hx : x ∈ A) (y : Site) (hy : y ∈ A) :
        ‖latticeEuclid (x - y)‖ ^ 2 ≤ 6 * (2 * (m : ℝ) + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans (Finset.sum_le_sum (g := fun _ => (2 * (m : ℝ) + 1) ^ 2)
        fun i _ => ?_) (by simp)
      simp only [latticeEuclid, WithLp.ofLp_toLp, Pi.sub_apply, Int.cast_sub,
        Real.norm_eq_abs, sq_abs]
      have hx' := abs_le.mp (ha x hx i)
      have hy' := abs_le.mp (ha y hy i)
      exact sq_le_sq' (by linarith) (by linarith)
    dsimp only
    rw [spread, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (∑ _x ∈ A, ∑ _y ∈ A, 6 * (2 * (m : ℝ) + 1) ^ 2) * (A.card : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x hx => Finset.sum_le_sum
          (hp x hx)) (by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine le_trans (b := ((2 * (m : ℝ) + 1) ^ 6 * ((2 * m + 1) ^ 6 *
          (6 * (2 * m + 1) ^ 2))) * ((2 * m + 1) ^ 6) ^ k) (by gcongr) ?_
        rw [pow_add, pow_mul]
        exact le_of_eq (by ring)
  · exact bot_le

@[expose] noncomputable def raw (L : ℕ) (β : ℝ≥0) (n : ℕ) (F : Shape → ℝ≥0∞) :=
  anchored L β (0 : Fin (n + 1)) fun A => cycleWeight L (shapes A) * F (A 0)

theorem raw_finite (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (F : Shape → ℝ≥0∞)
    (hf : ∀ k : ℕ, (∫⁻ ω, finLift (fun B => F B * (B.card : ℝ≥0∞) ^ k)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤) :
    raw L β n F < ⊤ := by
  simpa [raw] using cycle_finite hb F hf (fun _ : Fin (n + 1) => 0)

theorem card_moments (hb : (β : ℝ≥0∞) < criticalIntensity L) (p k : ℕ) :
    (∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^ p * (B.card : ℝ≥0∞) ^ k)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_)
    (lintegral_encard_pow_lt_top hb (p + k))
  unfold finLift
  split_ifs with h
  · dsimp only
    rw [← pow_add]
    conv_rhs => rw [← h.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  · exact bot_le

theorem raw_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ)
    (hx : xiSqReal L β = 0) : raw L β n spread = 0 := by
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  rw [xiSqReal, Real.toNNReal_coe, div_eq_zero_iff] at hx
  have hz := (ENNReal.toReal_eq_zero_iff _).mp (hx.resolve_right hχ.ne')
  have hs := hz.resolve_right (spatialSecondMoment_lt_top hb).ne
  rw [Auxiliary853.spatialSecondMoment_eq_tsum, tsum_eq_zero_iff] at hs
  refine tsum_eq_zero_iff.mpr fun A => ?_
  by_cases h0 : (0 : Site) ∈ A 0
  · by_cases he : percolationMeasure L β (tupleEvent A) = 0
    · simp [he]
    have hall (x : Site) (hx : x ∈ A 0) : x = 0 := by
      have ht : percolationMeasure L β (tupleEvent A) ≤ twoPoint L β x := by
        apply measure_mono
        intro ω hω
        obtain ⟨r, hr⟩ := hω.1 0
        change x ∈ cluster ω 0
        rw [cluster_eq_of_mem (show (0 : Site) ∈ cluster ω r from hr ▸ h0), hr]
        exact hx
      have hl := (mul_eq_zero.mp (hs x)).resolve_right (ne_of_gt (lt_of_lt_of_le
        (pos_of_ne_zero he) ht))
      have hn : latticeEuclid x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hl) (sq_nonneg _)))
      funext i
      simpa [latticeEuclid] using congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v i) hn
    have ha : A 0 = {0} := Finset.ext fun x => by
      simp only [Finset.mem_singleton]
      exact ⟨hall x, fun h => h.symm ▸ h0⟩
    simp [ha, spread, latticeEuclid]
    exact Or.inl (Or.inr (Or.inr rfl))
  · simp [rootFactor, h0]

theorem scaled (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ)
    (F Φ : Shape → ℝ≥0∞) (d : ℝ) (hd : 0 ≤ d)
    (hf : raw L β n F < ⊤) (hz : d = 0 → raw L β n F = 0)
    (he : ∀ A, ENNReal.ofReal (zetaReal L β ^ 2) * Φ A = ENNReal.ofReal d⁻¹ * F A) :
    closingCycleFunctional L β (n + 1) Φ < ⊤ ∧
    (raw L β n F).toReal = d * (closingCycleFunctional L β (n + 1) Φ).toReal := by
  have eq : closingCycleFunctional L β (n + 1) Φ = ENNReal.ofReal d⁻¹ * raw L β n F := by
    unfold closingCycleFunctional
    rw [rootBracket_anchored hb (n := n) (fun A => cycleWeight L A *
      ENNReal.ofReal (zetaReal L β ^ 2) * finLift Φ (A 0))]
    unfold raw anchored
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    dsimp only
    rw [show shapes A 0 = (A 0 : Set Site) from rfl, finLift_coe, mul_assoc (cycleWeight _ _), he]
    ring
  rw [eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd)]
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf, ?_⟩
  by_cases h : d = 0
  · simp [hz h, h]
  · field_simp

theorem cycle_move (L : ℕ) (z : Site) (A : Fin n → Shape) :
    cycleWeight L (shapes (move z A)) = cycleWeight L (shapes A) := by
  simp only [cycleWeight, shapes, move_coe, Auxiliary45.mergeRate_shift]

theorem raw_close [NeZero n] (L : ℕ) (β : ℝ≥0) (F : Shape → ℝ≥0∞)
    (hF : ∀ z A, F ((Equiv.addRight z).finsetCongr A) = F A) :
    raw L β n F = anchored L β (0 : Fin n) (fun A => pathWeight L A *
      ∑' B, q L β (pathUnion A) B * (mergeRate L (A 0) B *
        mergeRate L (A (Fin.rev 0)) B * F B)) := by
  exact close L β (fun _ B => F B) (fun A => cycleWeight L (shapes A) * F (A 0))
    (fun z A => by rw [cycle_move, show F (move z A 0) = F (A 0) from hF z _])
    (fun B A => by rw [Fin.cons_zero])

theorem spread_move (z : Site) (A : Shape) :
    spread ((Equiv.addRight z).finsetCongr A) = spread A := by
  change spread (A.map (Equiv.addRight z).toEmbedding) = _
  simp only [spread, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.coe_addRight,
    add_sub_add_right_eq_sub]

theorem marked_close [NeZero n] (hb : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    let C := cycleSum L β (n + 1) (markVector [0, 0, i.succ])
    C < ⊤ ∧ C = anchored L β (0 : Fin n) (fun A => pathWeight L A *
      ∑' B, q L β (pathUnion A) B * (mergeRate L (A 0) B *
        mergeRate L (A (Fin.rev 0)) B * ((B.card : ℝ≥0∞) ^ 2 * (A i).card))) := by
  intro C
  let a := markVector [0, 0, i.succ]
  have hc : C = anchored L β (0 : Fin (n + 1)) (fun A => cycleWeight L (shapes A) *
      ∏ j, ((A j).card : ℝ≥0∞) ^ a j) := by
    unfold C cycleSum
    rw [rootBracket_anchored hb (n := n) (fun A => cycleWeight L A *
      ∏ j, ((A j).encard : ℝ≥0∞) ^ a j)]
    simp only [shapes, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, a]
  rw [hc]
  constructor
  · refine cycle_finite hb (fun _ => 1) ?_ a |>.trans_eq' ?_
    · intro k
      simpa only [pow_zero] using card_moments hb 0 k
    · simp
  · apply close L β (fun A B => (B.card : ℝ≥0∞) ^ 2 * (A i).card)
    · intro z A
      rw [cycle_move]
      simp [move]
    · intro B A
      have ha (j : Fin (n + 1)) : a j = (if j = 0 then 2 else 0) +
          (if j = i.succ then 1 else 0) := by
        simp only [a, markVector, List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      simp only [ha, pow_add, Finset.prod_mul_distrib]
      simp

end Auxiliary574
end Z6
