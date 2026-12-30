module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux3
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-! # Conditioning and rerooting the attachment terms -/
public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary1102

@[expose] noncomputable def exteriorAttachment
    (L : ℕ) (β : ℝ≥0) (A U : Finset Site) (m : ℕ) : ℝ≥0∞ :=
  ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * offMoment L β U m x

private theorem tuple_exterior_independent {r : ℕ} (L : ℕ) (β : ℝ≥0)
    (A : Fin r → Finset Site) (U : Finset Site) (hU : ∀ j, A j ⊆ U)
    {E : Set (Bond → Bool)} (hE : MeasurableSet E) :
    percolationMeasure L β (tupleEvent A ∩ closeAt U ⁻¹' E) =
      percolationMeasure L β (tupleEvent A) * percolationMeasure L β (closeAt U ⁻¹' E) := by
  classical
  open PercLib.Probability in
  let e := openSetEquiv Bond
  open PercLib.Probability in
  have hmap : MeasurePreserving e (percolationMeasure L β) (prodBernoulli (percolationProfile L β)) :=
    ⟨e.measurable, map_openSetEquiv_bernoulliPi _⟩
  let H : Set Bond := {b | ∃ x ∈ U, x ∈ b.1}
  let E₁ := e.symm ⁻¹' tupleEvent A
  let E₂ := e.symm ⁻¹' (closeAt U ⁻¹' E)
  have h₁ : MeasurableSet E₁ := (measurableSet_tupleEvent A).preimage e.symm.measurable
  have h₂ : MeasurableSet E₂ := (hE.preimage (measurable_closeAt U)).preimage e.symm.measurable
  have hm (S : Set (Set Bond)) (hS : MeasurableSet S) :
      percolationMeasure L β (e ⁻¹' S) = prodBernoulli (percolationProfile L β) S :=
    hmap.measure_preimage hS.nullMeasurableSet
  have he (s : Set (Bond → Bool)) : e ⁻¹' (e.symm ⁻¹' s) = s := by ext ω; simp
  have he' (s : Set Bond) (b : Bond) : e.symm s b = true ↔ b ∈ s := by
    change b ∈ e (e.symm s) ↔ b ∈ s
    rw [e.apply_symm_apply]
  have he₁ : ∀ s, s ∈ E₁ ↔ s ∩ H ∈ E₁ := by
    intro s
    simp only [E₁, mem_preimage, tupleEvent, mem_ofPred_eq]
    have hcon : ∀ j, (A j : Set Site) ∈ clusters (e.symm s) ↔
        (A j : Set Site) ∈ clusters (e.symm (s ∩ H)) := by
      intro j
      have heq (b : Bond) (hb : ∃ x ∈ A j, x ∈ b.1) : e.symm (s ∩ H) b = e.symm s b := by
        obtain ⟨x, hx, hb⟩ := hb
        have h : b ∈ H := ⟨x, hU j hx, hb⟩
        exact Bool.eq_iff_iff.mpr (by simp only [he', mem_inter_iff, h, and_true])
      constructor <;> rintro ⟨x, hx⟩
      · exact ⟨x, (Auxiliary59.cluster_eq_of_agree_touching (A j) x
          (Finset.mem_coe.mp (hx ▸ mem_cluster_self _ x)) _ _ (fun b hb => (heq b hb).symm)).mp hx⟩
      · exact ⟨x, (Auxiliary59.cluster_eq_of_agree_touching (A j) x
          (Finset.mem_coe.mp (hx ▸ mem_cluster_self _ x)) _ _ heq).mp hx⟩
    simp only [hcon]
  have he₂ : ∀ s, s ∈ E₂ ↔ s ∩ Hᶜ ∈ E₂ := by
    intro s
    change closeAt U (e.symm s) ∈ E ↔ closeAt U (e.symm (s ∩ Hᶜ)) ∈ E
    have hs : closeAt U (e.symm s) = closeAt U (e.symm (s ∩ Hᶜ)) := by
      funext b
      by_cases h : ∃ a ∈ U, a ∈ b.1
      · simp only [closeAt, ite_eq_left h]
      · simp only [closeAt, ite_eq_right h]
        have hh : b ∉ H := h
        exact Bool.eq_iff_iff.mpr (by simp only [he', mem_inter_iff, mem_compl_iff, hh,
          not_false_eq_true, and_true])
    rw [hs]
  have hprod := PercLib.Probability.prodBernoulli_inter_of_determined_inter
    (percolationProfile L β) H Hᶜ disjoint_compl_right h₁ h₂ he₁ he₂
  rw [← hm _ (h₁.inter h₂), ← hm _ h₁, ← hm _ h₂, preimage_inter] at hprod
  simpa only [E₁, E₂, he] using hprod

private theorem cluster_off_tuple {r : ℕ} {ω : Bond → Bool} {A : Fin r → Finset Site}
    (hA : ω ∈ tupleEvent A) {x : Site}
    (hx : x ∉ Finset.univ.biUnion A) :
    cluster (closeAt (Finset.univ.biUnion A) ω) x = cluster ω x := by
  classical
  have havoid (y : Site) (hy : y ∈ cluster ω x) : y ∉ Finset.univ.biUnion A := by
    intro hyU
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyU
    have hcl := (cluster_eq_of_mem hy).symm.trans (cluster_eq_of_mem_tuple hA hyj)
    exact hx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_coe.mp (hcl ▸ mem_cluster_self ω x)⟩)
  apply le_antisymm (cluster_mono (Auxiliary13.closeAt_le _ ω) x)
  intro y hy
  induction hy with
  | refl => exact .refl
  | @tail u v hu huv IH =>
    obtain ⟨hne, hop⟩ := huv
    have hh : ¬∃ z ∈ Finset.univ.biUnion A, z ∈ s(u, v) := by
      rintro ⟨z, hz, hb⟩
      obtain hzu | hzv := Sym2.mem_iff.mp hb
      · exact havoid u hu (hzu ▸ hz)
      · exact havoid v (hu.tail ⟨hne, hop⟩) (hzv ▸ hz)
    exact IH.tail ⟨hne, by simpa only [closeAt, ite_eq_right hh] using hop⟩

private theorem tuple_exterior_moment {r : ℕ} (L : ℕ) (β : ℝ≥0)
    (A : Fin r → Finset Site) (m : ℕ) (x : Site) (hx : x ∉ Finset.univ.biUnion A) :
    (∫⁻ ω in tupleEvent A, ((cluster ω x).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β) =
      percolationMeasure L β (tupleEvent A) * offMoment L β (Finset.univ.biUnion A) m x := by
  let U := Finset.univ.biUnion A
  let μ := percolationMeasure L β
  have hmap : Measure.map (closeAt U) (μ.restrict (tupleEvent A)) =
      μ (tupleEvent A) • Measure.map (closeAt U) μ := by
    ext E hE
    rw [Measure.map_apply (measurable_closeAt U) hE, smul_apply,
      Measure.map_apply (measurable_closeAt U) hE, Measure.restrict_apply
        (hE.preimage (measurable_closeAt U)), smul_eq_mul, inter_comm]
    exact tuple_exterior_independent L β A U (fun j y hy =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩) hE
  let f (ω : Bond → Bool) : ℝ≥0∞ := ((cluster ω x).encard : ℝ≥0∞) ^ m
  have hf : Measurable f := (Auxiliary2965.measurable_size x).pow_const m
  calc
    _ = ∫⁻ ω in tupleEvent A, f (closeAt U ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_tupleEvent A)] with ω hω
      exact congrArg (fun K : Set Site => (K.encard : ℝ≥0∞) ^ m) (cluster_off_tuple hω hx).symm
    _ = _ := by
      rw [← lintegral_map hf (measurable_closeAt U), hmap, lintegral_smul_measure,
        lintegral_map hf (measurable_closeAt U), smul_eq_mul, offMoment]
      simp only [clusterOff_of_notMem hx, f, U, μ]

private theorem tupleEvent_snoc {r : ℕ} (A : Fin r → Finset Site) (B : Finset Site)
    (ω : Bond → Bool) :
    ω ∈ tupleEvent (Fin.snoc A B) ↔ ω ∈ tupleEvent A ∧
      (B : Set Site) ∈ clusters ω ∧ ∀ i, A i ≠ B := by
  have he : (fun i => (Fin.snoc (α := fun _ => Finset Site) A B i : Set Site)) =
      Fin.snoc (α := fun _ => Set Site) (fun i => (A i : Set Site)) (B : Set Site) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have hAll : (∀ i, (Fin.snoc (α := fun _ => Finset Site) A B i : Set Site) ∈ clusters ω) ↔
      (∀ i, (A i : Set Site) ∈ clusters ω) ∧ (B : Set Site) ∈ clusters ω := by
    constructor
    · intro h
      exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last r)⟩
    · rintro h i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h.2
      · simpa using h.1 i
  have hn : (B : Set Site) ∉ Set.range (fun i => (A i : Set Site)) ↔ ∀ i, A i ≠ B := by
    simp [Set.mem_range, Finset.coe_injective.eq_iff]
  simp only [tupleEvent, mem_ofPred_eq, hAll, he, Fin.snoc_injective_iff, hn]
  tauto

private noncomputable def exteriorScore {r : ℕ} (L : ℕ) (j : Fin r) (m : ℕ)
    (A : Fin r → Finset Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Finset Site // (B : Set Site) ∈ clusters ω ∧ ∀ i, A i ≠ B},
    mergeRate L (A j) B.val * (B.val.card : ℝ≥0∞) ^ m

private theorem exteriorScore_rows {r : ℕ} (L : ℕ) (j : Fin r) (m : ℕ)
    (A : Fin r → Finset Site) {ω : Bond → Bool} (hA : ω ∈ tupleEvent A)
    (hω : ∀ x, (cluster ω x).Finite) :
    exteriorScore L j m A ω =
      ∑' x : {x : Site // x ∉ Finset.univ.biUnion A},
        ENNReal.ofReal (attachWeight L (A j) x) * ((cluster ω x).encard : ℝ≥0∞) ^ m := by
  classical
  let U := Finset.univ.biUnion A
  let S : Set (Finset Site) := {B | (B : Set Site) ∈ clusters ω ∧ ∀ i, A i ≠ B}
  have hdiff (B : Finset Site) (x : Site) (hx : cluster ω x = (B : Set Site)) :
      x ∉ U ↔ ∀ i, A i ≠ B := by
    constructor
    · intro h i hi
      exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        (hi.symm ▸ Finset.mem_coe.mp (hx ▸ mem_cluster_self ω x))⟩)
    · intro h hxU
      obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
      exact h i (Finset.coe_injective ((cluster_eq_of_mem_tuple hA hxi).symm.trans hx))
  have hmem (B : Finset Site) : B ∈ S ↔ (B : Set Site) ∈ clustersOff U ω := by
    constructor
    · rintro ⟨⟨x, hx⟩, hn⟩
      have hxU := (hdiff B x hx).mpr hn
      exact ⟨x, hxU, hx.symm.trans (cluster_off_tuple hA hxU).symm⟩
    · rintro ⟨x, hxU, hx⟩
      have he := (cluster_off_tuple hA hxU).symm.trans hx.symm
      exact ⟨⟨x, he⟩, (hdiff B x he).mp hxU⟩
  let e : S ≃ clustersOff U ω :=
    { toFun := fun B => ⟨(B.val : Set Site), (hmem B.val).mp B.property⟩
      invFun := fun C => by
        have hfin : C.val.Finite := by
          obtain ⟨x, hx, hC⟩ := C.property
          rw [hC, cluster_off_tuple hA hx]
          exact hω x
        exact ⟨hfin.toFinset, (hmem hfin.toFinset).mpr (by simpa only [Set.Finite.coe_toFinset] using C.property)⟩
      left_inv := fun B => Subtype.ext (Finset.coe_injective (by simp))
      right_inv := fun C => Subtype.ext (by simp) }
  change (∑' B : S, mergeRate L (A j) B.val * (B.val.card : ℝ≥0∞) ^ m) = _
  calc
    _ = ∑' C : clustersOff U ω, mergeRate L (A j) C.val * (C.val.encard : ℝ≥0∞) ^ m := by
      have he := e.tsum_eq (fun C => mergeRate L (A j) C.val * (C.val.encard : ℝ≥0∞) ^ m)
      simpa only [e, Equiv.coe_fn_mk, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using he
    _ = ∑' C : clustersOff U ω, ∑' x : C.val,
        (C.val.encard : ℝ≥0∞) ^ m * ENNReal.ofReal (attachWeight L (A j) x) := by
      simp_rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_left, mul_comm]
    _ = _ := by
      rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun B x => (B.encard : ℝ≥0∞) ^ m *
        ENNReal.ofReal (attachWeight L (A j) x))]
      refine tsum_congr fun x => ?_
      rw [cluster_off_tuple hA x.property, mul_comm]

private theorem attachmentScore_sum {r : ℕ} [NeZero r] (L : ℕ)
    (a : Fin r → ℕ) (j : Fin r) (m : ℕ) (ω : Bond → Bool) :
    tupleSum (attachmentScore L a j m) ω =
      ∑' A, (tupleEvent A).indicator (fun _ => cycleScore L a A * exteriorScore L j m A ω) ω := by
  classical
  let e : ((Fin r → Finset Site) × Finset Site) ≃ (Fin (r + 1) → Finset Site) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Finset Site))
  unfold tupleSum
  rw [← e.tsum_eq]
  refine (tsum_prod (f := fun A B =>
    (tupleEvent (e (A, B))).indicator (fun _ => attachmentScore L a j m (e (A, B))) ω)).trans ?_
  refine tsum_congr fun A => ?_
  have he (B : Finset Site) : e (A, B) = Fin.snoc A B := rfl
  simp only [he, attachmentScore, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last,
    Set.indicator_apply, tupleEvent_snoc]
  by_cases hA : ω ∈ tupleEvent A
  · simp only [hA, true_and, ite_true]
    let S : Set (Finset Site) := {B | (B : Set Site) ∈ clusters ω ∧ ∀ i, A i ≠ B}
    let f (B : Finset Site) := mergeRate L (A j) B * (B.card : ℝ≥0∞) ^ m
    change (∑' B, if B ∈ S then cycleScore L a A * f B else 0) =
      cycleScore L a A * ∑' B : S, f B
    rw [tsum_subtype S f, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun B => by by_cases h : B ∈ S <;> simp [h]
  · simp [hA]

private theorem integral_attachmentScore {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {r : ℕ} [NeZero r]
    (a : Fin r → ℕ) (j : Fin r) {m : ℕ} (hm : m ≠ 0) :
    (∫⁻ ω, tupleSum (attachmentScore L a j m) ω ∂percolationMeasure L β) =
      ∫⁻ ω, tupleSum (fun A => cycleScore L a A *
         exteriorAttachment L β (A j) (Finset.univ.biUnion A) m) ω ∂percolationMeasure L β := by
  classical
  let U (A : Fin r → Finset Site) := Finset.univ.biUnion A
  let row (A : Fin r → Finset Site) (ω : Bond → Bool) :=
    ∑' x : {x : Site // x ∉ U A}, ENNReal.ofReal (attachWeight L (A j) x) *
      ((cluster ω x).encard : ℝ≥0∞) ^ m
  have hrow (A : Fin r → Finset Site) : Measurable (row A) :=
    Measurable.tsum fun x => measurable_const.mul ((Auxiliary2965.measurable_size x).pow_const m)
  calc
    _ = ∫⁻ ω, ∑' A, (tupleEvent A).indicator (fun ω => cycleScore L a A * row A ω) ω
        ∂percolationMeasure L β := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
      rw [attachmentScore_sum]
      refine tsum_congr fun A => ?_
      by_cases hA : ω ∈ tupleEvent A
      · rw [indicator_of_mem hA, indicator_of_mem hA, exteriorScore_rows L j m A hA hω]
      · simp [hA]
    _ = _ := by
      unfold tupleSum
      have hmeas (A : Fin r → Finset Site) : AEMeasurable
          (fun ω => (tupleEvent A).indicator (fun ω => cycleScore L a A * row A ω) ω)
          (percolationMeasure L β) :=
        ((measurable_const.mul (hrow A)).indicator (measurableSet_tupleEvent A)).aemeasurable
      rw [lintegral_tsum hmeas,
        lintegral_tsum (fun A => (measurable_const.indicator (measurableSet_tupleEvent A)).aemeasurable)]
      refine tsum_congr fun A => ?_
      rw [lintegral_indicator (measurableSet_tupleEvent A),
        lintegral_indicator_const (measurableSet_tupleEvent A), lintegral_const_mul _ (hrow A)]
      have hs : (∫⁻ ω in tupleEvent A, row A ω ∂percolationMeasure L β) =
          percolationMeasure L β (tupleEvent A) * exteriorAttachment L β (A j) (U A) m := by
        unfold row exteriorAttachment
        let f (x : Site) := ENNReal.ofReal (attachWeight L (A j) x) * offMoment L β (U A) m x
        have hf : (∑' x : {x : Site // x ∉ U A}, f x) = ∑' x, f x := by
          have he := tsum_subtype {x : Site | x ∉ U A} f
          refine he.trans (tsum_congr fun x => ?_)
          by_cases h : x ∈ U A <;> simp [f, h, offMoment_of_mem L β, hm]
        change _ = percolationMeasure L β (tupleEvent A) * ∑' x, f x
        rw [← hf, ← ENNReal.tsum_mul_left]
        have hxmeas (x : {x : Site // x ∉ U A}) : Measurable
            (fun ω => ENNReal.ofReal (attachWeight L (A j) x) *
              ((cluster ω x).encard : ℝ≥0∞) ^ m) :=
          measurable_const.mul ((Auxiliary2965.measurable_size x).pow_const m)
        rw [lintegral_tsum fun x => (hxmeas x).aemeasurable]
        refine tsum_congr fun x => ?_
        rw [lintegral_const_mul _ ((Auxiliary2965.measurable_size x).pow_const m),
          tuple_exterior_moment L β A m x x.property]
        dsimp only [f]
        ac_rfl
      rw [hs]
      ac_rfl

private theorem exteriorAttachment_image (L : ℕ) (β : ℝ≥0)
    (A U : Finset Site) (m : ℕ) (z : Site) :
    exteriorAttachment L β (A.image (· + z)) (U.image (· + z)) m =
      exteriorAttachment L β A U m := by
  unfold exteriorAttachment
  rw [← (Equiv.addRight z).tsum_eq]
  exact tsum_congr fun x => by simp only [Equiv.coe_addRight, Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]

private theorem translateTuple_union {r : ℕ} (A : Fin r → Finset Site) (z : Site) :
    Finset.univ.biUnion (translateTuple z A) = (Finset.univ.biUnion A).image (· + z) := by
  classical
  ext y
  simp only [translateTuple, Equiv.arrowCongr_apply, Equiv.refl_symm, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  aesop

private theorem reroot_cycle_score_mul (L : ℕ) (β : ℝ≥0) {r : ℕ} [NeZero r]
    (a : Fin r → ℕ) (w : (Fin r → Finset Site) → ℝ≥0∞)
    (hw : ∀ z A, w (translateTuple z A) = w A) :
    (∫⁻ ω, tupleSum (fun A => cycleScore L a A * w A) ω ∂percolationMeasure L β) =
      ∫⁻ ω, tupleSum (fun A => if (0 : Site) ∈ A 0 then
        cycleWeight L (fun j => (A j : Set Site)) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) *
          w A / (A 0).card else 0) ω ∂percolationMeasure L β := by
  classical
  let b (x : Site) (A : Fin r → Finset Site) :=
    rootedProduct L x A * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * w A
  have hzero (x : Site) (A : Fin r → Finset Site) (hx : x ∉ A 0) : b x A = 0 := by
    simp [b, rootedProduct_eq_zero L x A hx]
  have ht (z x : Site) (A : Fin r → Finset Site) : b (x + z) (translateTuple z A) = b x A := by
    simp only [b, rootedProduct_translate, hw]
    have hcard (j : Fin r) : (translateTuple z A j).card = (A j).card := by
      simp [translateTuple, Equiv.arrowCongr_apply]
    simp only [hcard]
  have hs (A : Fin r → Finset Site) : ∑ x ∈ A 0, b x A =
      cycleWeight L (fun j => (A j : Set Site)) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * w A := by
    simp only [b, ← Finset.sum_mul, sum_rootedProduct]
  have h := reroot_tupleSum L β b hzero ht
  simp only [hs] at h
  exact h.symm

private theorem root_tuple_sum {r : ℕ} [NeZero r] {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (F : (Fin r → Finset Site) → R) (ω : Bond → Bool) :
    (∑' A : {A : Fin r → Finset Site //
      (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}, F A.val) =
      ∑' A, (tupleEvent A).indicator (fun _ => if (0 : Site) ∈ A 0 then F A else 0) ω := by
  classical
  let S : Set (Fin r → Finset Site) := {A |
    (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}
  change (∑' A : S, F A) = _
  rw [tsum_subtype S F]
  refine tsum_congr fun A => ?_
  have hA : A ∈ S ↔ ω ∈ tupleEvent A ∧ (0 : Site) ∈ A 0 := by
    constructor
    · intro h
      have he : (A 0 : Set Site) = cluster ω 0 := h.2.2
      exact ⟨⟨h.1, h.2.1⟩, Finset.mem_coe.mp (he.symm ▸ mem_cluster_self ω 0)⟩
    · rintro ⟨h, h₀⟩
      exact ⟨h.1, h.2, (cluster_eq_of_mem_tuple h h₀).symm⟩
  simp only [Set.indicator_apply, hA]
  by_cases h : ω ∈ tupleEvent A <;> simp [h]

@[expose] noncomputable def positiveRootScore {r : ℕ} [NeZero r]
    (W : (Fin r → Finset Site) → ℝ≥0∞) (ω : Bond → Bool) : ℝ≥0∞ :=
  (∑' A : {A : Fin r → Finset Site //
    (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}, W A.val) /
      ((cluster ω 0).encard : ℝ≥0∞)

@[expose] noncomputable def realRootScore {r : ℕ} [NeZero r]
    (W : (Fin r → Finset Site) → ℝ) (ω : Bond → Bool) : ℝ :=
  (∑' A : {A : Fin r → Finset Site //
    (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}, W A.val) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal

private theorem positiveRootScore_measurable {r : ℕ} [NeZero r]
    (W : (Fin r → Finset Site) → ℝ≥0∞) : Measurable (positiveRootScore W) := by
  change Measurable (fun ω => positiveRootScore W ω)
  simp only [positiveRootScore, root_tuple_sum]
  exact (Measurable.tsum fun A => measurable_const.indicator
    (measurableSet_tupleEvent A)).div measurable_encard_cluster

private theorem rootSum_ne_top {r : ℕ} [NeZero r] (W : (Fin r → Finset Site) → ℝ≥0∞)
    {ω : Bond → Bool} (hω : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤)
    (hW : positiveRootScore W ω ≠ ⊤) :
    (∑' A : {A : Fin r → Finset Site //
    (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}, W A.val) ≠ ⊤ := by
  have h₀ : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  rw [← show positiveRootScore W ω * ((cluster ω 0).encard : ℝ≥0∞) = _ from
    ENNReal.div_mul_cancel h₀ hω]
  exact ENNReal.mul_ne_top hW hω

theorem root_integral_difference {r : ℕ} [NeZero r] {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : (Fin r → Finset Site) → ℝ) (W V : (Fin r → Finset Site) → ℝ≥0∞)
    (hW : (∫⁻ ω, positiveRootScore W ω ∂percolationMeasure L β) ≠ ⊤)
    (hV : (∫⁻ ω, positiveRootScore V ω ∂percolationMeasure L β) ≠ ⊤)
    (hF : ∀ A, (∀ i, (A i).Nonempty) → F A = (W A).toReal - (V A).toReal) :
    Integrable (realRootScore F) (percolationMeasure L β) ∧
      (∫ ω, realRootScore F ω ∂percolationMeasure L β) =
        (∫⁻ ω, positiveRootScore W ω ∂percolationMeasure L β).toReal -
          (∫⁻ ω, positiveRootScore V ω ∂percolationMeasure L β).toReal := by
  let μ := percolationMeasure L β
  have hWm := (positiveRootScore_measurable W).aemeasurable (μ := μ)
  have hVm := (positiveRootScore_measurable V).aemeasurable (μ := μ)
  have hWint := integrable_toReal_of_lintegral_ne_top hWm hW
  have hVint := integrable_toReal_of_lintegral_ne_top hVm hV
  have hWae := ae_lt_top' hWm hW
  have hVae := ae_lt_top' hVm hV
  have he : realRootScore F =ᵐ[μ]
      fun ω => (positiveRootScore W ω).toReal - (positiveRootScore V ω).toReal := by
    filter_upwards [ae_encard_cluster_ne_top hβ, hWae, hVae] with ω hω hw hv
    have hw' := rootSum_ne_top W hω hw.ne
    have hv' := rootSum_ne_top V hω hv.ne
    have hpoint (A : {A : Fin r → Finset Site //
        (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}) :
        F A.val = (W A.val).toReal - (V A.val).toReal := by
      apply hF
      intro i
      obtain ⟨x, hx⟩ := A.property.1 i
      change cluster ω x = (A.val i : Set Site) at hx
      exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self ω x)⟩
    simp only [realRootScore, positiveRootScore, hpoint, ENNReal.toReal_div]
    rw [(ENNReal.summable_toReal hw').tsum_sub (ENNReal.summable_toReal hv'),
      ENNReal.tsum_toReal_eq (fun A => ne_top_of_le_ne_top hw' (le_tsum _ A)),
      ENNReal.tsum_toReal_eq (fun A => ne_top_of_le_ne_top hv' (le_tsum _ A)), sub_div]
  refine ⟨(hWint.sub hVint).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hWint hVint,
    integral_toReal hWm hWae, integral_toReal hVm hVae]

private theorem positiveRootScore_eq_tuples {r : ℕ} [NeZero r]
    (W : (Fin r → Finset Site) → ℝ≥0∞) (ω : Bond → Bool) :
    positiveRootScore W ω =
      tupleSum (fun A => if (0 : Site) ∈ A 0 then W A / (A 0).card else 0) ω := by
  classical
  unfold positiveRootScore tupleSum
  rw [root_tuple_sum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases hA : ω ∈ tupleEvent A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
    by_cases h₀ : (0 : Site) ∈ A 0
    · rw [ite_eq_left h₀, cluster_eq_of_mem_tuple hA h₀]
      simp [h₀, div_eq_mul_inv, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    · simp [h₀]
  · simp [hA]

theorem integral_positiveRootScore_sum {r : ℕ} [NeZero r] {ι : Type*}
    (L : ℕ) (β : ℝ≥0) (S : Finset ι) (W : ι → (Fin r → Finset Site) → ℝ≥0∞) :
    ∫⁻ ω, positiveRootScore (fun A => ∑ i ∈ S, W i A) ω ∂percolationMeasure L β =
      ∑ i ∈ S, ∫⁻ ω, positiveRootScore (W i) ω ∂percolationMeasure L β := by
  have he (ω : Bond → Bool) : positiveRootScore (fun A => ∑ i ∈ S, W i A) ω =
      ∑ i ∈ S, positiveRootScore (W i) ω := by
    simp only [positiveRootScore, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      div_eq_mul_inv, Finset.sum_mul]
  simp_rw [he]
  exact lintegral_finsetSum S fun i _ => positiveRootScore_measurable (W i)

theorem integral_positiveRootScore_mul {r : ℕ} [NeZero r]
    (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (W : (Fin r → Finset Site) → ℝ≥0∞) :
    ∫⁻ ω, positiveRootScore (fun A => c * W A) ω ∂percolationMeasure L β =
      c * ∫⁻ ω, positiveRootScore W ω ∂percolationMeasure L β := by
  have he (ω : Bond → Bool) :
      positiveRootScore (fun A => c * W A) ω = c * positiveRootScore W ω := by
    simp [positiveRootScore, ENNReal.tsum_mul_left, div_eq_mul_inv, mul_assoc]
  simp_rw [he]
  exact lintegral_const_mul c (positiveRootScore_measurable W)

@[expose] noncomputable def rootMass {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (W : (Fin r → Finset Site) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, positiveRootScore W ω ∂percolationMeasure L β

@[expose] noncomputable def attachmentWeight {r : ℕ} (L : ℕ) (β : ℝ≥0)
    (a : Fin r → ℕ) (j : Fin r) (k : ℕ) (A : Fin r → Finset Site) : ℝ≥0∞ :=
  Auxiliary155.markedWeight L (reduceMark a j k) A *
    exteriorAttachment L β (A j) (Finset.univ.biUnion A) k

private theorem rootMass_reroot {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (a : Fin r → ℕ) (w : (Fin r → Finset Site) → ℝ≥0∞)
    (hw : ∀ z A, w (translateTuple z A) = w A) :
    rootMass L β (fun A => Auxiliary155.markedWeight L a A * w A) =
      ∫⁻ ω, tupleSum (fun A => cycleScore L a A * w A) ω ∂percolationMeasure L β := by
  simp only [rootMass, positiveRootScore_eq_tuples, Auxiliary155.markedWeight]
  exact (reroot_cycle_score_mul L β a w hw).symm

theorem rootMass_cycle {r : ℕ} [NeZero r] {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) :
    rootMass L β (Auxiliary155.markedWeight L a) = cycleSum L β r a := by
  rw [cycleSum_eq_rooted hβ]
  simpa only [mul_one, cycleScore] using rootMass_reroot L β a (fun _ => 1) (fun _ _ => rfl)

theorem rootMass_attachment {r : ℕ} [NeZero r] {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) (j : Fin r) (k : ℕ) (hk : 0 < k) :
    rootMass L β (attachmentWeight L β a j k) =
      ∫⁻ ω, tupleSum (attachmentScore L (reduceMark a j k) j k) ω ∂percolationMeasure L β := by
  rw [integral_attachmentScore hβ _ _ hk.ne']
  unfold attachmentWeight
  apply rootMass_reroot
  intro z A
  have h : translateTuple z A j = (A j).image (· + z) := by
    simp [translateTuple, Equiv.arrowCongr_apply, Equiv.finsetCongr, Finset.map_eq_image]
  rw [h, translateTuple_union, exteriorAttachment_image]

@[expose] noncomputable def chordWeight {r : ℕ} (L : ℕ) (a : Fin r → ℕ)
    (i j : Fin r) (A : Fin r → Finset Site) : ℝ≥0∞ :=
  Auxiliary155.markedWeight L a A * mergeRate L (A i) (A j)

theorem rootMass_chord {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (a : Fin r → ℕ) (i j : Fin r) :
    rootMass L β (chordWeight L a i j) =
      ∫⁻ ω, tupleSum (fun A => cycleScore L a A * mergeRate L (A i) (A j)) ω
        ∂percolationMeasure L β := by
  unfold chordWeight
  apply rootMass_reroot
  intro z A
  rw [translateTuple_coe, translateTuple_coe, Auxiliary45.mergeRate_shift]

theorem derivative_cycle_of_lattice {r d : ℕ} [NeZero r] {L : ℕ} {β β₂ : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hlt : β < β₂) (m : Fin d → Fin r)
    (hraw :
      let a := markVector (List.ofFn m)
      HasDerivWithinAt (fun b : ℝ => latticeMoment L b (cycleScore L a))
        ((∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            latticeMoment L β (cycleScore L (markVector (List.ofFn (splitPosition m j S))))) +
          (∑ j, ((a j : ℝ) * latticeMoment L β (attachmentScore L (reduceMark a j 1) j 1) +
            if a j = 2 then latticeMoment L β (attachmentScore L (reduceMark a j 2) j 2) else 0)) -
          (∑ i, ∑ j, if i < j then
            latticeMoment L β (fun A => cycleScore L a A * mergeRate L (A i) (A j)) else 0))
        (Ici 0) β) :
    let a := markVector (List.ofFn m)
    HasDerivWithinAt (fun b : ℝ => (cycleSum L b.toNNReal r a).toReal)
      ((∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
          (cycleSum L β (r+1) (markVector (List.ofFn (splitPosition m j S)))).toReal) +
        ((∑ j, ((a j : ℝ) * (rootMass L β (attachmentWeight L β a j 1)).toReal +
          if a j = 2 then (rootMass L β (attachmentWeight L β a j 2)).toReal else 0)) -
        (∑ i, ∑ j, if i < j then (rootMass L β (chordWeight L a i j)).toReal else 0)))
      (Ici 0) β := by
  intro a
  have hc (k : ℕ) [NeZero k] (b : ℝ) (hb : (b.toNNReal : ℝ≥0∞) < criticalIntensity L)
      (a' : Fin k → ℕ) :
      (cycleSum L b.toNNReal k a').toReal = latticeMoment L b (cycleScore L a') := by
    rw [cycleSum_eq_rooted hb]
    rfl
  refine (hraw.congr_of_eventuallyEq_of_mem ?_ (NNReal.coe_nonneg β)).congr_deriv ?_
  · have hnear : Set.Iio (β₂ : ℝ) ∈ 𝓝[Ici (0 : ℝ)] (β : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by exact_mod_cast hlt))
    filter_upwards [hnear] with b hb
    have h : b.toNNReal ≤ β₂ := (Real.toNNReal_le_iff_le_coe).2 hb.le
    exact hc r b ((ENNReal.coe_le_coe.mpr h).trans_lt hβ₂) a
  · rw [add_sub_assoc]
    have hcs (n : ℕ) [NeZero n] (a' : Fin n → ℕ) :
        latticeMoment L β (cycleScore L a') = (cycleSum L β n a').toReal := by
      simpa only [Real.toNNReal_coe] using
        (hc n β (by simpa only [Real.toNNReal_coe] using hβ) a').symm
    have hAtt (j : Fin r) (k : ℕ) (hk : 0 < k) :
        latticeMoment L β (attachmentScore L (reduceMark a j k) j k) =
          (rootMass L β (attachmentWeight L β a j k)).toReal := by
      simp only [latticeMoment, Real.toNNReal_coe, rootMass_attachment hβ a j k hk]
    have hChord (i j : Fin r) :
        latticeMoment L β (fun A => cycleScore L a A * mergeRate L (A i) (A j)) =
          (rootMass L β (chordWeight L a i j)).toReal := by
      simp only [latticeMoment, Real.toNNReal_coe, rootMass_chord]
    dsimp only [a] at hAtt hChord ⊢
    simp only [hcs, hAtt _ _ (by decide : 0 < (1 : ℕ)), hAtt _ _ (by decide : 0 < (2 : ℕ)), hChord]

end Z6.Auxiliary1102
