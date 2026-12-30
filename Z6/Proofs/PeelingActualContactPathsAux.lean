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
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Peeling actual contact paths

Condition on the retained clusters and bound the exposed endpoint's attachment in the complement
of their union by the attachment with just its neighbor deleted.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary151

open Classical

abbrev Site := Fin 6 → ℤ
private abbrev Cfg := Bond → Bool
private abbrev Shape := Finset Site

private def shapes {m : ℕ} (A : Fin m → Shape) : Fin m → Set Site := fun i => A i

private def tupleEvent {m : ℕ} (A : Fin m → Shape) : Set Cfg :=
  {ω | (∀ j, (A j : Set Site) ∈ clusters ω) ∧ Function.Injective A}

private theorem clusterEvent_meas (A : Shape) :
    MeasurableSet {ω : Cfg | (A : Set Site) ∈ clusters ω} := by
  rw [show {ω : Cfg | (A : Set Site) ∈ clusters ω} =
    ⋃ x : Site, {ω : Cfg | cluster ω x = (A : Set Site)} by
      ext ω
      simp [clusters]]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x A

private theorem tupleEvent_meas {m : ℕ} (A : Fin m → Shape) :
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

private def union {m : ℕ} (A : Fin m → Shape) : Shape := Finset.univ.biUnion A

private theorem subset_union {m : ℕ} (A : Fin m → Shape) (j : Fin m) :
    A j ⊆ union A := fun _ hx => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩

private theorem outside_cluster_eq {m : ℕ} {A : Fin m → Shape} {ω : Cfg}
    (hA : ω ∈ tupleEvent A) {x : Site} (hx : x ∉ union A) :
    cluster (closeAt (union A) ω) x = cluster ω x := by
  refine (cluster_mono (Auxiliary13.closeAt_le _ _) x).antisymm ?_
  have hdisj : ∀ y ∈ cluster ω x, y ∉ union A := by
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
    (B : Set Site) ∈ clustersOff (union A) ω ↔
      (B : Set Site) ∈ clusters ω ∧ B ∉ Set.range A := by
  constructor
  · rintro ⟨x, hx, he⟩
    rw [outside_cluster_eq hA hx] at he
    refine ⟨⟨x, he.symm⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hxB : x ∈ (B : Set Site) := he ▸ mem_cluster_self ω x
    exact hx (subset_union A j (hj.symm ▸ hxB))
  · rintro ⟨⟨x, he⟩, hB⟩
    have hx : x ∉ union A := by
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
        percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff (union A) ω} := by
  let touch : Set Bond := {e | ∃ a ∈ union A, a ∈ e.1}
  have hex (ω : Cfg) : (B : Set Site) ∈ clustersOff (union A) ω ↔
      (B : Set Site) ∈ clusters (closeAt (union A) ω) ∧
        ∃ x ∈ B, x ∉ union A := by
    constructor
    · rintro ⟨x, hx, he⟩
      have hxB : x ∈ (B : Set Site) := he ▸ mem_cluster_self _ _
      exact ⟨⟨x, he.symm⟩, x, hxB, hx⟩
    · rintro ⟨⟨r, hr⟩, x, hxB, hx⟩
      exact ⟨x, hx, ((cluster_eq_of_mem (hr ▸ hxB)).trans hr).symm⟩
  have hm : MeasurableSet {ω : Cfg | (B : Set Site) ∈ clustersOff (union A) ω} := by
    by_cases hb : ∃ x ∈ B, x ∉ union A
    · simp only [hex, hb, and_true]
      exact (clusterEvent_meas B).preimage (measurable_closeAt (union A))
    · simpa only [hex, hb, and_false, Set.ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set Cfg))
  rw [show extensionEvent A B = tupleEvent A ∩
      {ω | (B : Set Site) ∈ clustersOff (union A) ω} by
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
    have he : closeAt (union A) ω = closeAt (union A) ω' := by
      funext e
      by_cases he : e ∈ touch
      · simp [closeAt, show ∃ a ∈ union A, a ∈ e.1 from he]
      · simp only [closeAt, ite_eq_right (show ¬ ∃ a ∈ union A, a ∈ e.1 from he)]
        exact h e he
    simp only [Set.mem_ofPred_eq, hex, he]

private theorem closeAt_antitone {A U : Shape} (hAU : A ⊆ U) (ω : Cfg) :
    closeAt U ω ≤ closeAt A ω := by
  intro e
  by_cases ht : ∃ a ∈ U, a ∈ e.1
  · simp [closeAt, ht, Bool.false_le]
  · have hta : ¬ ∃ a ∈ A, a ∈ e.1 := fun ⟨a, ha, he⟩ => ht ⟨a, hAU ha, he⟩
    simp [closeAt, ht, hta]

private theorem off_row_le (L : ℕ) (β : ℝ≥0) {A U : Shape} (hAU : A ⊆ U) :
    (∑' B : Shape, percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω} *
      ((B.card : ℝ≥0∞) * mergeRate L A B)) ≤ attachMoment L β A 1 := by
  let E (B : Shape) : Set Cfg := {ω | (B : Set Site) ∈ clustersOff U ω}
  have hE (B : Shape) : MeasurableSet (E B) := by
    rw [show E B = ⋃ x : {x : Site // x ∉ U}, {ω : Cfg |
      cluster (closeAt U ω) x = (B : Set Site)} by
      ext ω
      simp [E, clustersOff, eq_comm, and_comm]]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_cluster_eq x B).preimage (measurable_closeAt U)
  calc
    _ = ∫⁻ ω, ∑' B : Shape, (E B).indicator
        (fun _ => (B.card : ℝ≥0∞) * mergeRate L A B) ω ∂percolationMeasure L β := by
      rw [lintegral_tsum fun B => (measurable_const.indicator (hE B)).aemeasurable]
      exact tsum_congr fun B => by rw [lintegral_indicator_const (hE B), mul_comm]
    _ ≤ ∫⁻ ω, ∑' B : clustersOff U ω,
        (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have hit (B : Shape) :
          (E B).indicator (fun _ => (B.card : ℝ≥0∞) * mergeRate L A B) ω =
            {B : Shape | ω ∈ E B}.indicator
              (fun B => (B.card : ℝ≥0∞) * mergeRate L A B) B := by
        simp only [Set.indicator, Set.mem_ofPred_eq]
      simp_rw [hit]
      rw [← tsum_subtype]
      let e : {B : Shape // ω ∈ E B} → clustersOff U ω := fun B => ⟨B.1, B.2⟩
      have he : Function.Injective e := fun _ _ h => Subtype.ext
        (Finset.coe_injective (congrArg Subtype.val h))
      refine Eq.trans_le (tsum_congr fun b => ?_) (tsum_comp_le_tsum_of_injective he
        (fun (B : clustersOff U ω) => (B.1.encard : ℝ≥0∞) * mergeRate L A B.1))
      change (b.1.card : ℝ≥0∞) * mergeRate L A b.1 =
        ((b.1 : Set Site).encard : ℝ≥0∞) * mergeRate L A b.1
      rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    _ ≤ ∫⁻ ω, ∑' B : clustersOff A ω,
        (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have hrow : ∀ V : Shape, (∑' B : clustersOff V ω,
          (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) =
          ∑' x : {x : Site // x ∉ V},
            (cluster (closeAt V ω) x).encard.toENNReal * ENNReal.ofReal (attachWeight L A x) := by
        intro V
        simp_rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_left]
        exact Auxiliary49.tsum_clustersOff_vertices V ω
          (fun B x => (B.encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A x))
      rw [hrow U, hrow A]
      let e : {x : Site // x ∉ U} → {x : Site // x ∉ A} :=
        fun x => ⟨x, fun hx => x.2 (hAU hx)⟩
      refine (tsum_le_tsum fun x => ?_).trans
        (tsum_comp_le_tsum_of_injective (f := e)
          (fun x y he => Subtype.ext (congrArg (fun z : {x : Site // x ∉ A} => z.1) he)) _)
      exact mul_le_mul_left (ENat.toENNReal_mono
        (Set.encard_le_encard (cluster_mono (closeAt_antitone hAU ω) x))) _
    _ = _ := Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A

private theorem extension_row (L : ℕ) (β : ℝ≥0) {m : ℕ}
    (A : Fin m → Shape) (j : Fin m) :
    (∑' B : Shape, percolationMeasure L β (extensionEvent A B) *
      ((B.card : ℝ≥0∞) * mergeRate L (A j) B)) ≤
      percolationMeasure L β (tupleEvent A) * attachMoment L β (A j) 1 := by
  simp_rw [extension_measure, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (off_row_le L β (subset_union A j)) _

private noncomputable def rootFactor (x : Site) (A : Shape) : ℝ≥0∞ :=
  (A : Set Site).indicator (fun _ => (A.card : ℝ≥0∞)⁻¹) x

private theorem tsum_rootFactor (A : Shape) (ha : A.Nonempty) :
    (∑' x : Site, rootFactor x A) = 1 := by
  unfold rootFactor
  rw [← tsum_subtype, ENNReal.tsum_const, ENat.card_coe_set_eq,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast ha.card_pos.ne') (by simp)

private noncomputable def anchored (L : ℕ) (β : ℝ≥0) {m : ℕ} (j : Fin m)
    (W : (Fin m → Shape) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A, percolationMeasure L β (tupleEvent A) * W A * rootFactor 0 (A j)

private theorem rootBracket_anchored {L : ℕ} {β : ℝ≥0}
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

private def move {m : ℕ} (z : Site) : (Fin m → Shape) ≃ (Fin m → Shape) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

private theorem move_coe {m : ℕ} (z : Site) (A : Fin m → Shape) (j : Fin m) :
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

private theorem anchored_congr_root (L : ℕ) (β : ℝ≥0) {m : ℕ} (i j : Fin m)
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

noncomputable abbrev D (L : ℕ) (β : ℝ≥0) := finLift (attachRate L β 1)

theorem D_shift (L : ℕ) (β : ℝ≥0) (z : Site) (S : Set Site) :
    D L β ((· + z) '' S) = D L β S := by
  by_cases hS : S.Finite
  · obtain ⟨A, rfl⟩ := hS.exists_finset_coe
    rw [← Finset.coe_image, D, finLift_coe, finLift_coe]
    let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
      (q := fun x => x ∉ A.image (· + z)) (fun x => by simp)
    have hm : attachMoment L β (A.image (· + z)) 1 = attachMoment L β A 1 := by
      unfold attachMoment
      rw [← e.tsum_eq]
      exact tsum_congr fun x => by
        change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) * _ = _
        rw [Auxiliary276.attachWeight_image, show ((e x).1 : Site) = x.1 + z from rfl,
          Auxiliary276.offMoment_image]
    simp only [attachRate, hm, Finset.card_image_of_injective _ (add_left_injective z)]
  · have hi : ¬ ((· + z) '' S).Finite :=
      fun h => hS ((finite_image_iff (add_left_injective z).injOn).mp h)
    simp only [D, finLift, dite_eq_right hS, dite_eq_right hi]

private noncomputable def contactWeight (L : ℕ) {n : ℕ}
    (p : Fin (n + 1) → Set Site) : ℝ≥0∞ :=
  ∏ i : Fin n, mergeRate L (p i.castSucc) (p i.succ)

private noncomputable def pathWeight (L : ℕ) {n : ℕ}
    (p : Fin (n + 1) → Set Site) : ℝ≥0∞ :=
  (p 0).encard.toENNReal * (p (Fin.last n)).encard.toENNReal * contactWeight L p

@[expose] noncomputable def mass (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' p : cycleTuples (n + 1) ω A, (A.encard : ℝ≥0∞) *
      ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
      (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
    ENNReal.ofReal (cycleUnitT L β n)

private theorem mass_anchored {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    mass L β n test =
      anchored L β 0 (fun A => pathWeight L (shapes A) * test (shapes A)) /
        ENNReal.ofReal (cycleUnitT L β n) := by
  unfold mass
  rw [← rootBracket_anchored hb (fun p => pathWeight L p * test p)]
  congr 1
  unfold rootBracket
  exact lintegral_congr fun ω => congrArg (fun x => x / _) (tsum_congr fun p => by
    rw [pathWeight, p.2.2.2, contactWeight])

private theorem contactWeight_shift (L : ℕ) {n : ℕ} (p : Fin (n + 1) → Set Site)
    (z : Site) : contactWeight L (fun i => (· + z) '' p i) = contactWeight L p := by
  simp only [contactWeight, Auxiliary45.mergeRate_shift]

private theorem pathWeight_shift (L : ℕ) {n : ℕ} (p : Fin (n + 1) → Set Site)
    (z : Site) : pathWeight L (fun i => (· + z) '' p i) = pathWeight L p := by
  simp only [pathWeight, (add_left_injective z).encard_image, contactWeight_shift]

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

private theorem attachMoment_eq {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (A : Shape) :
    attachMoment L β A 1 = (A.card : ℝ≥0∞) *
      ENNReal.ofReal (D L β A) * ENNReal.ofReal (flowG L β * chiReal L β) := by
  by_cases hA : A.Nonempty
  · have ht : attachMoment L β A 1 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hb).ne)
        (Auxiliary49.attachMoment_one_le hL β A)
    have hc : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hden : 0 < flowG L β * (A.card : ℝ) * chiReal L β := by positivity
    have hD : 0 ≤ attachRate L β 1 A := by
      rw [attachRate, volumeMoment_one, ← chiReal_coe]
      exact div_nonneg ENNReal.toReal_nonneg hden.le
    calc
      _ = ENNReal.ofReal (attachMoment L β A 1).toReal := (ENNReal.ofReal_toReal ht).symm
      _ = ENNReal.ofReal ((A.card : ℝ) * attachRate L β 1 A *
          (flowG L β * chiReal L β)) := by
        congr 1
        rw [attachRate, volumeMoment_one, ← chiReal_coe]
        field_simp
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc.le hD), ENNReal.ofReal_mul hc.le, D, finLift_coe]
        simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp [attachMoment, attachWeight]

private theorem anchored_extend {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    {m : ℕ} (i : Fin (m + 1)) (k j : Fin m)
    (e : Shape × (Fin m → Shape) ≃ (Fin (m + 1) → Shape))
    (W : (Fin (m + 1) → Shape) → ℝ≥0∞) (V : (Fin m → Shape) → ℝ≥0∞)
    (he : ∀ B A, tupleEvent (e (B, A)) = extensionEvent A B)
    (hi : ∀ B A, e (B, A) i = A k)
    (hW : ∀ B A, W (e (B, A)) = ((B.card : ℝ≥0∞) * mergeRate L (A j) B) * V A) :
    anchored L β i W ≤ ENNReal.ofReal (flowG L β * chiReal L β) *
      anchored L β k (fun A => ((A j).card : ℝ≥0∞) * V A * ENNReal.ofReal (D L β (A j))) := by
  calc
    _ = ∑' A, (∑' B, percolationMeasure L β (extensionEvent A B) *
          ((B.card : ℝ≥0∞) * mergeRate L (A j) B)) * (V A * rootFactor 0 (A k)) := by
      unfold anchored
      rw [← e.tsum_eq, tsum_prod (f := fun (B : Shape) (A : Fin m → Shape) =>
        percolationMeasure L β (tupleEvent (e (B, A))) * W (e (B, A)) *
          rootFactor 0 (e (B, A) i)), tsum_comm]
      refine tsum_congr fun A => ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun B => by rw [he, hi, hW]; ring
    _ ≤ ∑' A, (percolationMeasure L β (tupleEvent A) * attachMoment L β (A j) 1) *
          (V A * rootFactor 0 (A k)) :=
      tsum_le_tsum fun A => mul_le_mul_left (extension_row L β A j) _
    _ = _ := by
      unfold anchored
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun A => ?_
      rw [attachMoment_eq hL hb hG hχ]
      ring

private theorem unit_succ (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) :
    ENNReal.ofReal (cycleUnitT L β (n + 1)) =
      ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (cycleUnitT L β n) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le)]
  congr 1
  simp only [cycleUnitT, pow_succ]
  ring

private theorem normalized_extend {L : ℕ} {β : ℝ≥0} {n : ℕ}
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    {u v : ℝ≥0∞} (h : u ≤ ENNReal.ofReal (flowG L β * chiReal L β) * v) :
    u / ENNReal.ofReal (cycleUnitT L β (n + 1)) ≤ v / ENNReal.ofReal (cycleUnitT L β n) := by
  have h0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  rw [unit_succ L β n hG hχ]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc]
  refine mul_le_mul_left ((mul_le_mul_left h _).trans_eq ?_) _
  rw [mul_right_comm, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

theorem peel_left {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞)
    (ht : ∀ z p, test (fun i => (· + z) '' p i) = test p) :
    mass L β (n + 1) (fun p => test (fun j => p j.succ)) ≤
      mass L β n (fun p => ENNReal.ofReal (D L β (p 0)) * test p) := by
  rw [mass_anchored hb, mass_anchored hb]
  apply normalized_extend hG hχ
  let W (A : Fin (n + 1 + 1) → Shape) :=
    pathWeight L (shapes A) * test (fun j => shapes A j.succ)
  have hshift (z : Site) (A : Fin (n + 1 + 1) → Shape) : W (move z A) = W A := by
    have he : shapes (move z A) = fun i => (· + z) '' shapes A i :=
      funext (move_coe z A)
    simp only [W, he, pathWeight_shift, ht]
  rw [anchored_congr_root L β 0 (Fin.succ 0) W hshift]
  let V (A : Fin (n + 1) → Shape) :=
    ((A (Fin.last n)).card : ℝ≥0∞) * contactWeight L (shapes A) * test (shapes A)
  have hh := anchored_extend hL hb hG hχ (Fin.succ 0) 0 0
    (Fin.consEquiv (fun _ : Fin (n + 1 + 1) => Shape)) W V
    (fun B A => tupleEvent_cons A B) (fun _ _ => rfl)
    (fun B A => by
      simp only [Fin.consEquiv_apply, W, pathWeight, contactWeight, V, shapes, ← Fin.succ_last,
        Fin.cons_zero, Fin.cons_succ, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        Fin.prod_univ_succ, ← Fin.succ_castSucc, Fin.castSucc_zero]
      rw [Auxiliary45.mergeRate_symm L B (A 0)]
      ring; rfl)
  refine hh.trans_eq ?_
  congr 1
  unfold anchored
  exact tsum_congr fun A => by
    simp only [V, pathWeight, shapes, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    ring

theorem peel_right {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    mass L β (n + 1) (fun p => test (fun j => p j.castSucc)) ≤
      mass L β n (fun p => ENNReal.ofReal (D L β (p (Fin.last n))) * test p) := by
  rw [mass_anchored hb, mass_anchored hb]
  apply normalized_extend hG hχ
  let W (A : Fin (n + 1 + 1) → Shape) :=
    pathWeight L (shapes A) * test (fun j => shapes A j.castSucc)
  let V (A : Fin (n + 1) → Shape) :=
    ((A 0).card : ℝ≥0∞) * contactWeight L (shapes A) * test (shapes A)
  have hz (B : Shape) (A : Fin (n + 1) → Shape) :
      (Fin.snoc A B : Fin (n + 1 + 1) → Shape) 0 = A 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have hh := anchored_extend hL hb hG hχ 0 0 (Fin.last n)
    (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => Shape)) W V
    (fun B A => tupleEvent_snoc A B) hz
    (fun B A => by
      simp only [Fin.snocEquiv_apply, W, pathWeight, contactWeight, V, shapes, hz, Fin.snoc_last,
        Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Fin.prod_univ_castSucc,
        ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last]
      ring; rfl)
  refine hh.trans_eq ?_
  congr 1
  unfold anchored
  exact tsum_congr fun A => by
    simp only [V, pathWeight, shapes, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    ring

theorem mass_mono {L : ℕ} {β : ℝ≥0} {n : ℕ}
    {F H : (Fin (n + 1) → Set Site) → ℝ≥0∞} (h : ∀ p, F p ≤ H p) :
    mass L β n F ≤ mass L β n H := by
  unfold mass rootBracket
  apply ENNReal.div_le_div_right
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  exact tsum_le_tsum fun (p : cycleTuples (n + 1) ω (cluster ω 0)) =>
    mul_le_mul_right (h p.1) _

theorem mass_add {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (F H : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    mass L β n (fun p => F p + H p) = mass L β n F + mass L β n H := by
  simp only [mass_anchored hb, anchored, mul_add, add_mul, tsum_add, ENNReal.add_div]

theorem mass_const_mul {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (a : ℝ≥0∞) (F : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    mass L β n (fun p => a * F p) = a * mass L β n F := by
  simp only [mass_anchored hb, anchored, div_eq_mul_inv]
  rw [← mul_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun A => by ring

theorem mass_zero {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) :
    mass L β 0 (fun p => f (p 0)) = volumeBiased L β f := by
  rw [← volumeBiasedConfig_cluster, volumeBiasedConfig_eq hb]
  unfold mass
  rw [show ENNReal.ofReal (cycleUnitT L β 0) = susceptibility L β by
    simp only [cycleUnitT, pow_zero, mul_one, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]]
  congr 1
  unfold rootBracket
  refine lintegral_congr fun ω => ?_
  let p : cycleTuples 1 ω (cluster ω 0) :=
    ⟨fun _ => cluster ω 0, fun _ => ⟨0, rfl⟩, fun _ _ _ => Subsingleton.elim _ _, rfl⟩
  have hp (q : cycleTuples 1 ω (cluster ω 0)) : q = p := by
    refine Subtype.ext (funext fun j => ?_)
    rw [show j = 0 from Subsingleton.elim _ _]
    exact q.2.2.2
  congr 1
  beta_reduce
  rw [tsum_eq_single p (fun q hq => (hq (hp q)).elim)]
  simp [p, pow_two]

end Auxiliary151

end Z6

end
