module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import all Z6.Proofs.OddFirstDistinctGraphComparisonC1Aux
import PercLib.Probability.DeterminedIndependence

/-!
# The odd-first comparison `G ≤ J^o`

cyc:comparison
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6

namespace Auxiliary2411

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

/-- Domain Markov property: an event determined by the bonds touching `U` is independent of the
configuration off `U`. -/
theorem indep_touching (L : ℕ) (β : ℝ≥0) (U : Finset Site) (E : Set Config)
    (hE : MeasurableSet E)
    (hdet : ∀ ω ω' : Config, (∀ e : Bond, (∃ z ∈ U, z ∈ e.1) → ω e = ω' e) → ω ∈ E → ω' ∈ E)
    (X : Set Config) (hX : MeasurableSet X) :
    percolationMeasure L β (E ∩ closeAt U ⁻¹' X) =
      percolationMeasure L β E * percolationMeasure L β (closeAt U ⁻¹' X) := by
  let S : Set (Sym2 Site) := {e | ∃ z ∈ U, z ∈ e}
  have agree {T : Set (Sym2 Site)} {ω ω' : Set (Sym2 Site)} (h : ω ∩ T = ω' ∩ T)
      (e : Bond) (he : e.1 ∈ T) : Bridge.toBondConfig ω e = Bridge.toBondConfig ω' e := by
    apply Bool.eq_iff_iff.mpr
    rw [Bridge.toBondConfig_apply, Bridge.toBondConfig_apply]
    simpa only [Set.mem_inter_iff, he, and_true] using
      (show e.1 ∈ ω ∩ T ↔ e.1 ∈ ω' ∩ T by rw [h])
  have det (ω ω' : Set (Sym2 Site)) (h : ω ∩ S = ω' ∩ S) :
      Bridge.toBondConfig ω ∈ E → Bridge.toBondConfig ω' ∈ E :=
    hdet _ _ fun e he => agree h e he
  have hm := hX.preimage (measurable_closeAt U)
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
    (hE.inter hm), Measure.map_apply Bridge.measurable_toBondConfig hE,
    Measure.map_apply Bridge.measurable_toBondConfig hm, Set.preimage_inter]
  apply PercLib.Probability.prodBernoulli_inter_of_determined _ (disjoint_compl_right (a := S))
    (hE.preimage Bridge.measurable_toBondConfig) (hm.preimage Bridge.measurable_toBondConfig)
  · exact fun ω ω' h => ⟨det ω ω' h, det ω' ω h.symm⟩
  · intro ω ω' h
    change closeAt U (Bridge.toBondConfig ω) ∈ X ↔ closeAt U (Bridge.toBondConfig ω') ∈ X
    have he : closeAt U (Bridge.toBondConfig ω) = closeAt U (Bridge.toBondConfig ω') := by
      funext e
      unfold closeAt
      split_ifs with hs
      · rfl
      · exact agree h e hs
    rw [he]

/-- A full-space cell is determined by the bonds touching its shape. -/
private theorem cell_univ_det {U A : Finset Site} (hAU : A ⊆ U) (B : Finset Bond) (ω ω' : Config)
    (hag : ∀ e : Bond, (∃ z ∈ U, z ∈ e.1) → ω e = ω' e)
    (h : ω ∈ Auxiliary164.Ex.cell Set.univ A B) : ω' ∈ Auxiliary164.Ex.cell Set.univ A B := by
  rw [Auxiliary164.Ex.mem_cell] at h ⊢
  simp only [Auxiliary164.Ex.hit, Auxiliary164.Ex.cut_all] at h ⊢
  obtain ⟨⟨-, hc⟩, hr⟩ := h
  have hp : Auxiliary164.Ex.pick A ∈ A := by
    have := mem_cluster_self ω (Auxiliary164.Ex.pick A)
    rw [hc] at this
    exact this
  have hagA : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = ω' e :=
    fun e ⟨a, ha, he⟩ => hag e ⟨a, hAU ha, he⟩
  refine ⟨⟨Set.mem_univ _, (Auxiliary59.cluster_eq_of_agree_touching A _ hp ω ω' hagA).mp hc⟩, ?_⟩
  intro e
  rw [hr e]
  refine and_congr_right fun hin => ?_
  obtain ⟨z, hz⟩ : ∃ z, z ∈ e.1 := ⟨e.1.out.1, Sym2.out_fst_mem e.1⟩
  rw [hagA e ⟨z, hin z hz, hz⟩]

abbrev FS := Finset Site × Finset Bond

section Atoms

variable {ι : Type} [Fintype ι]

/-- All positions are distinct full-space clusters with the given internal bonds. -/
private def gAtom (S : ι → FS) : Set Config :=
  {ω | Function.Injective (fun i => (S i).1) ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (S i).1 (S i).2}

/-- The positions in `q` are distinct full-space clusters with the given internal bonds. -/
private def qAtom (q : ι → Prop) (S : ι → FS) : Set Config :=
  {ω | (∀ i j, q i → q j → (S i).1 = (S j).1 → i = j) ∧
    ∀ i, q i → ω ∈ Auxiliary164.Ex.cell Set.univ (S i).1 (S i).2}

/-- The union of the shapes in `q`. -/
private noncomputable def qUnion (q : ι → Prop) (S : ι → FS) : Finset Site :=
  (Finset.univ.filter q).biUnion (fun i => (S i).1)

/-- The positions off `q` are distinct clusters off the union of the shapes in `q`. -/
private def rAtom (q : ι → Prop) (S : ι → FS) : Set Config :=
  {ω | (∀ i j, ¬ q i → ¬ q j → (S i).1 = (S j).1 → i = j) ∧
    ∀ i, ¬ q i → ω ∈ Auxiliary164.Ex.cell (Set.univ \ (qUnion q S : Set Site)) (S i).1 (S i).2}

private theorem closeAt_idem (U : Finset Site) (ω : Config) : closeAt U (closeAt U ω) = closeAt U ω := by
  funext e
  unfold closeAt
  split_ifs <;> rfl

private theorem closeAt_eq_of_inside {U A : Finset Site} (h : Disjoint A U) (ω : Config) (e : Bond)
    (he : ∀ x ∈ e.1, x ∈ A) : closeAt U ω e = ω e := by
  unfold closeAt
  rw [ite_eq_right_iff.mpr (fun h => ?_)]
  exfalso
  revert h
  rintro ⟨z, hz, hze⟩
  exact Finset.disjoint_left.mp h (he z hze) hz

private theorem records_transfer {U A : Finset Site} (h : Disjoint A U) (B : Finset Bond) (ω : Config) :
    Auxiliary164.Ex.records A B (closeAt U ω) ↔ Auxiliary164.Ex.records A B ω := by
  unfold Auxiliary164.Ex.records
  refine forall_congr' fun e => ?_
  refine iff_congr Iff.rfl (and_congr_right fun he => ?_)
  rw [closeAt_eq_of_inside h ω e he]

private theorem pick_mem {ω : Config} {A : Finset Site}
    (h : cluster ω (Auxiliary164.Ex.pick A) = (A : Set Site)) : Auxiliary164.Ex.pick A ∈ A := by
  have := mem_cluster_self ω (Auxiliary164.Ex.pick A)
  rw [h] at this
  exact this

private theorem rAtom_closeAt (q : ι → Prop) (S : ι → FS) (ω : Config) :
    ω ∈ rAtom q S ↔ closeAt (qUnion q S) ω ∈ rAtom q S := by
  unfold rAtom
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  unfold Auxiliary164.Ex.cell
  simp only [Set.mem_ofPred_eq, Auxiliary164.Ex.cut_off, closeAt_idem]

private theorem gAtom_eq (q : ι → Prop) (S : ι → FS) :
    gAtom S = qAtom q S ∩ rAtom q S := by
  ext ω
  simp only [gAtom, qAtom, rAtom, Set.mem_inter_iff, Set.mem_ofPred_eq, Auxiliary164.Ex.cell,
    Auxiliary164.Ex.cut_all, Auxiliary164.Ex.cut_off, Set.mem_univ, true_and, Set.mem_sdiff]
  -- the shapes in `q` lie in the union
  have hsub (i : ι) (hi : q i) : (S i).1 ⊆ qUnion q S := fun x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hx⟩
  constructor
  · rintro ⟨hinj, hc⟩
    refine ⟨⟨fun i j _ _ h => hinj h, fun i _ => hc i⟩, fun i j _ _ h => hinj h, fun i hi => ?_⟩
    obtain ⟨hcl, hrec⟩ := hc i
    have hpm := pick_mem hcl
    -- the shape avoids the union
    have hdis : Disjoint (S i).1 (qUnion q S) := by
      rw [Finset.disjoint_left]
      intro z hz hzU
      obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hzU
      have hj' : q j := (Finset.mem_filter.mp hj).2
      have h1 : cluster ω z = (S i).1 := by
        rw [← hcl]; exact cluster_eq_of_mem (by rw [hcl]; exact hz)
      have h2 : cluster ω z = (S j).1 := by
        rw [← (hc j).1]; exact cluster_eq_of_mem (by rw [(hc j).1]; exact hzj)
      have hij : i = j := hinj (Finset.coe_injective (h1.symm.trans h2))
      exact hi (hij ▸ hj')
    refine ⟨fun hpU => Finset.disjoint_left.mp hdis hpm hpU, ?_, ?_⟩
    · rw [Auxiliary270.closeAt_preserves_cluster _ _ _ ?_]
      · exact hcl
      intro v hv hvU
      rw [hcl] at hv
      exact Finset.disjoint_left.mp hdis hv hvU
    · exact (records_transfer hdis _ ω).mpr hrec
  · rintro ⟨⟨hqi, hqc⟩, hri, hrc⟩
    -- the shapes off `q`
    have hoff (i : ι) (hi : ¬ q i) :
        cluster ω (Auxiliary164.Ex.pick (S i).1) = (S i).1 ∧ Disjoint (S i).1 (qUnion q S) ∧
          Auxiliary164.Ex.records (S i).1 (S i).2 ω := by
      obtain ⟨hpU, hcl, hrec⟩ := hrc i hi
      have hdis : Disjoint (S i).1 (qUnion q S) := by
        rw [Finset.disjoint_left]
        intro z hz hzU
        have hz' : z ∈ cluster (closeAt (qUnion q S) ω) (Auxiliary164.Ex.pick (S i).1) := by
          rw [hcl]; exact hz
        exact Auxiliary49.not_mem_of_mem_cluster_closeAt hpU hz' hzU
      have hav : ∀ v ∈ cluster ω (Auxiliary164.Ex.pick (S i).1), v ∉ qUnion q S := by
        intro v hv hvU
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvU
        have hj' : q j := (Finset.mem_filter.mp hj).2
        have h1 : cluster ω v = (S j).1 := by
          rw [← (hqc j hj').1]; exact cluster_eq_of_mem (by rw [(hqc j hj').1]; exact hvj)
        have h2 : cluster ω v = cluster ω (Auxiliary164.Ex.pick (S i).1) := cluster_eq_of_mem hv
        have : Auxiliary164.Ex.pick (S i).1 ∈ ((S j).1 : Set Site) := by
          rw [← h1, h2]; exact mem_cluster_self _ _
        exact hpU (hsub j hj' this)
      refine ⟨?_, hdis, (records_transfer hdis _ ω).mp hrec⟩
      rw [← Auxiliary270.closeAt_preserves_cluster _ _ _ hav]
      exact hcl
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hi : q i <;> by_cases hj : q j
      · exact hqi i j hi hj hij
      · exfalso
        have hij' : (S i).1 = (S j).1 := hij
        have h := hoff j hj
        have hp := pick_mem h.1
        have hp' : Auxiliary164.Ex.pick (S j).1 ∈ (S i).1 := hij' ▸ hp
        exact Finset.disjoint_left.mp h.2.1 hp (hsub i hi hp')
      · exfalso
        have hij' : (S i).1 = (S j).1 := hij
        have h := hoff i hi
        have hp := pick_mem h.1
        have hp' : Auxiliary164.Ex.pick (S i).1 ∈ (S j).1 := hij' ▸ hp
        exact Finset.disjoint_left.mp h.2.1 hp (hsub j hj hp')
      · exact hri i j hi hj hij
    · by_cases hi : q i
      · exact hqc i hi
      · exact ⟨(hoff i hi).1, (hoff i hi).2.2⟩

private theorem meas_qAtom (q : ι → Prop) (S : ι → FS) : MeasurableSet (qAtom q S) := by
  unfold qAtom
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => Auxiliary164.Ex.meas_cell _ _ _

private theorem meas_rAtom (q : ι → Prop) (S : ι → FS) : MeasurableSet (rAtom q S) := by
  unfold rAtom
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => Auxiliary164.Ex.meas_cell _ _ _

/-- Conditioning on the shapes in `q`. -/
private theorem gAtom_factor (L : ℕ) (β : ℝ≥0) (q : ι → Prop) (S : ι → FS) :
    percolationMeasure L β (gAtom S) =
      percolationMeasure L β (qAtom q S) * percolationMeasure L β (rAtom q S) := by
  have hr : rAtom q S = closeAt (qUnion q S) ⁻¹' rAtom q S :=
    Set.ext fun ω => rAtom_closeAt q S ω
  rw [gAtom_eq q S]
  conv_lhs => rw [hr]
  conv_rhs => rw [hr]
  refine indep_touching L β _ _ (meas_qAtom q S) ?_ _ (meas_rAtom q S)
  intro ω ω' hag h
  refine ⟨h.1, fun i hi => cell_univ_det ?_ _ ω ω' hag (h.2 i hi)⟩
  exact fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hx⟩

end Atoms

private theorem cutoff_mono (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) :
    Monotone (cutoffWeight L β g γ) := by
  intro A A' h
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  have hv : normalizedVolume L β (A i : Set Site) ≤ normalizedVolume L β (A' i : Set Site) := by
    unfold normalizedVolume
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) ?_
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact ENNReal.coe_ne_top
    · exact_mod_cast Set.encard_le_encard (Finset.coe_subset.mpr (h i))
    · unfold zetaReal
      exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hv) h2
  · exact zero_le
  · exact le_rfl

/-- The genuine law of `G`. -/
abbrev gLaw (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A

/-- The graph `g` with every position odd: its odd-first law is the genuine law. -/
private def allOdd (g : ContactGraph) : ContactGraph := { g with odd := fun _ => true }

/-- Expansion of the genuine exposure sum over finite marked shapes. -/
private theorem g_expand (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a) (hH : Auxiliary164.Ex.Internal H) :
    exposureSum L β g root (gLaw g) (fun ω _ _ => ω none) a H =
      ∑' A : Fin g.n → Finset Site, ∑' B : Fin g.n → Finset Bond, Auxiliary164.Ex.coeff L root H A B *
        percolationMeasure L β (gAtom (fun i => (A i, B i))) := by
  have h := Auxiliary164.Ex.expand (g := allOdd g) L β root H hH (fun _ => Set.univ) (fun _ => Set.univ)
    (gLaw g) (fun ω _ _ => ω none) ?_ ?_
  · refine h.trans (tsum_congr fun A => tsum_congr fun B => ?_)
    congr 1
    unfold Auxiliary164.Ex.lawMeasure Auxiliary164.Ex.atom
    rw [Measure.pi_pi, Fintype.prod_option]
    simp only [Auxiliary164.Ex.sides, allOdd, Bool.true_eq_false, ite_false, measure_univ,
      Finset.prod_const_one, mul_one]
    congr 1
    ext ω
    simp only [Auxiliary164.Ex.joint, gAtom, Set.mem_ofPred_eq, ContactGraph.parityClass,
      Finset.filter_true, Finset.coe_univ, Finset.mem_univ, true_implies]
    exact and_congr_left fun _ => Set.injOn_univ
  · intro ω A
    simp only [Auxiliary164.Ex.valid, Auxiliary164.Ex.hit_all, gLaw, ContactGraph.parityClass, allOdd,
      Finset.filter_true, Bool.true_eq_false, Finset.filter_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => h1 i,
        fun x _ y _ hxy => h2 hxy⟩,
      fun ⟨_, h1, h2⟩ => ⟨fun i => h1 i (Finset.mem_univ i), fun x y hxy =>
        h2 (Finset.mem_coe.mpr (Finset.mem_univ x)) (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy⟩⟩
  · intro ω A
    funext i
    simp only [Auxiliary164.Ex.effective, allOdd, ite_true, Auxiliary164.Ex.cut_all]

private theorem oddUnion_eq (g : ContactGraph) (A : Fin g.n → Finset Site)
    (B : Fin g.n → Finset Bond) :
    g.oddUnion A = qUnion (fun i => g.odd i = true) (fun i => (A i, B i)) := by
  unfold ContactGraph.oddUnion qUnion
  congr

private theorem jo_atom (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (A : Fin g.n → Finset Site)
    (B : Fin g.n → Finset Bond) :
    Auxiliary164.Ex.lawMeasure g L β (Auxiliary164.Ex.atom g (Set.univ \ (g.oddUnion A : Set Site)) Set.univ A B) =
      percolationMeasure L β (qAtom (fun i => g.odd i = true) (fun i => (A i, B i))) *
        ∏ i, (if g.odd i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (qUnion (fun i => g.odd i = true) (fun i => (A i, B i)) : Set Site))
            (A i) (B i)) else 1) := by
  unfold Auxiliary164.Ex.lawMeasure Auxiliary164.Ex.atom
  rw [Measure.pi_pi, Fintype.prod_option]
  congr 1
  · congr 1
    ext ω
    simp only [Auxiliary164.Ex.sides, Auxiliary164.Ex.joint, qAtom, Set.mem_ofPred_eq, ContactGraph.parityClass,
      Finset.coe_filter, Finset.mem_univ, true_and]
    refine and_congr ⟨fun h i j hi hj hij => h hi hj hij, fun h i hi j hj hij => h i j hi hj hij⟩
      (forall_congr' fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Auxiliary164.Ex.sides]
    split_ifs
    · rw [oddUnion_eq g A B]
    · exact measure_univ

/-- The conditioned positions: the odd positions and the root. -/
private def qq (g : ContactGraph) (root : Fin g.n) (i : Fin g.n) : Prop :=
  g.odd i = true ∨ i = root

private theorem qAtom_sub {ι : Type} [Fintype ι] (q : ι → Prop) (S : ι → FS) :
    qAtom q S = gAtom (fun i : {i // q i} => S i) := by
  ext ω
  simp only [qAtom, gAtom, Set.mem_ofPred_eq]
  refine and_congr ⟨fun h i j hij => Subtype.ext (h i j i.2 j.2 hij),
    fun h i j hi hj hij => congrArg Subtype.val (@h ⟨i, hi⟩ ⟨j, hj⟩ hij)⟩
    ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private theorem qAtom_congr {ι : Type} [Fintype ι] (q : ι → Prop) (S S' : ι → FS)
    (h : ∀ i, q i → S i = S' i) : qAtom q S = qAtom q S' := by
  rw [qAtom_sub, qAtom_sub]
  congr 1
  exact funext fun i => h i i.2

private theorem qUnion_congr {ι : Type} [Fintype ι] (q : ι → Prop) (S S' : ι → FS)
    (h : ∀ i, q i → S i = S' i) : qUnion q S = qUnion q S' := by
  unfold qUnion
  exact Finset.biUnion_congr rfl fun i hi => by rw [h i (Finset.mem_filter.mp hi).2]

private theorem qAtom_restrict {ι : Type} [Fintype ι] (p q : ι → Prop) (hpq : ∀ i, p i → q i)
    (S : ι → FS) : qAtom (fun i : {i // q i} => p i) (fun i => S i) = qAtom p S := by
  ext ω
  simp only [qAtom, Set.mem_ofPred_eq]
  refine and_congr ⟨fun h i j hi hj hij => congrArg Subtype.val
      (h ⟨i, hpq i hi⟩ ⟨j, hpq j hj⟩ hi hj hij), fun h i j hi hj hij => Subtype.ext (h i j hi hj hij)⟩
    ⟨fun h i hi => h ⟨i, hpq i hi⟩ hi, fun h i hi => h i hi⟩

private theorem qUnion_restrict {ι : Type} [Fintype ι] (p q : ι → Prop) (hpq : ∀ i, p i → q i)
    (S : ι → FS) : qUnion (fun i : {i // q i} => p i) (fun i => S i) = qUnion p S := by
  ext x
  simp only [qUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hpq i hi⟩, hi, hx⟩⟩

private theorem qUnion_mono {ι : Type} [Fintype ι] (p q : ι → Prop) (hpq : ∀ i, p i → q i)
    (S : ι → FS) : qUnion p S ⊆ qUnion q S := by
  intro x hx
  simp only [qUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨i, hpq i hi, hx⟩

private noncomputable def rootFac (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (S : Fin g.n → FS) : ℝ≥0∞ :=
  if g.odd root = false then percolationMeasure L β (Auxiliary164.Ex.cell
    (Set.univ \ (qUnion (fun i => g.odd i = true) S : Set Site)) (S root).1 (S root).2) else 1

private theorem qq_measure (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (S : Fin g.n → FS) :
    percolationMeasure L β (qAtom (qq g root) S) =
      percolationMeasure L β (qAtom (fun i => g.odd i = true) S) * rootFac L β g root S := by
  have hpq : ∀ i, g.odd i = true → qq g root i := fun i h => Or.inl h
  rw [qAtom_sub, gAtom_factor L β (fun i : {i // qq g root i} => g.odd i.val = true),
    qAtom_restrict _ _ hpq]
  congr 1
  unfold rootFac rAtom
  rw [qUnion_restrict _ _ hpq]
  split_ifs with hr
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hroot : ∀ i : {i // qq g root i}, ¬ g.odd i.val = true → i.val = root := by
      intro i hi
      rcases i.2 with h | h
      · exact absurd h hi
      · exact h
    constructor
    · intro h
      exact h.2 ⟨root, Or.inr rfl⟩ (by simp [hr])
    · intro h
      refine ⟨fun i j hi hj _ => Subtype.ext ((hroot i hi).trans (hroot j hj).symm),
        fun i hi => ?_⟩
      rw [hroot i hi]
      exact h
  · have he : {ω : Config | (∀ i j : {i // qq g root i}, ¬ g.odd i.val = true →
        ¬ g.odd j.val = true → (S i).1 = (S j).1 → i = j) ∧
        ∀ i : {i // qq g root i}, ¬ g.odd i.val = true → ω ∈ Auxiliary164.Ex.cell
          (Set.univ \ (qUnion (fun i => g.odd i = true) S : Set Site)) (S i).1 (S i).2} =
        Set.univ := by
      have hodd : ∀ i : {i // qq g root i}, g.odd i.val = true := by
        intro i
        rcases i.2 with h | h
        · exact h
        · rw [h]; simpa using hr
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨fun i _ hi => absurd (hodd i) hi, fun i hi => absurd (hodd i) hi⟩
    rw [he, measure_univ]

private theorem prod_split (g : ContactGraph) (root : Fin g.n) (X : Fin g.n → ℝ≥0∞) :
    ∏ i, (if g.odd i = false then X i else 1) =
      (if g.odd root = false then X root else 1) * ∏ i : {i // ¬ qq g root i}, X i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (qq g root)]
  congr 1
  · rw [Finset.prod_eq_single (⟨root, Or.inr rfl⟩ : {i // qq g root i})]
    · intro b _ hb
      have hbo : g.odd b.val = true := by
        rcases b.2 with h | h
        · exact h
        · exact absurd (Subtype.ext h) hb
      simp [hbo]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : g.odd i.val = false := by
      have := i.2
      simp only [qq, not_or] at this
      simpa using this.1
    simp [this]

/-- The comparison at fixed labels: condition on the odd positions and the root, then apply the
sequential comparison to the remaining even positions. -/
private theorem per_label {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (root : Fin g.n) (r : Fin g.n → Site) (w : (Fin g.n → FS) → ℝ≥0∞)
    (hw1 : ∀ S S', (∀ i, qq g root i → S i = S' i) → (∀ i, S i ≤ S' i) → w S ≤ w S')
    (hw2 : ∀ S, w S ≠ 0 → ∀ i, ¬ qq g root i → r i ∈ (S i).1) :
    (∑' S, w S * percolationMeasure L β (gAtom S)) ≤
      ∑' S, w S * (percolationMeasure L β (qAtom (fun i => g.odd i = true) S) *
        ∏ i, (if g.odd i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (qUnion (fun i => g.odd i = true) S : Set Site))
            (S i).1 (S i).2) else 1)) := by
  let q := qq g root
  let K := fun S : Fin g.n → FS =>
    percolationMeasure L β (qAtom (fun i => g.odd i = true) S) * rootFac L β g root S
  have hl : ∀ S, percolationMeasure L β (gAtom S) = K S * percolationMeasure L β (rAtom q S) := by
    intro S
    rw [gAtom_factor L β q, qq_measure]
  have hr : ∀ S, percolationMeasure L β (qAtom (fun i => g.odd i = true) S) *
      ∏ i, (if g.odd i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (qUnion (fun i => g.odd i = true) S : Set Site))
            (S i).1 (S i).2) else 1) =
      K S * ∏ i : {i // ¬ q i}, percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (qUnion (fun i => g.odd i = true) S : Set Site))
            (S i).1 (S i).2) := by
    intro S
    rw [prod_split g root, ← mul_assoc]
    rfl
  simp_rw [hl, hr]
  let e := Equiv.piEquivPiSubtypeProd q (fun _ => FS)
  have he1 : ∀ B C (i : {i // q i}), e.symm (B, C) i = B i := by
    intro B C i
    simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  have he2 : ∀ B C (i : {i // ¬ q i}), e.symm (B, C) i = C i := by
    intro B C i
    simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  rw [← e.symm.tsum_eq, ← e.symm.tsum_eq, tsum_prod', tsum_prod']
  refine tsum_le_tsum fun B => ?_
  let C₀ : {i // ¬ q i} → FS := fun _ => (∅, ∅)
  have hagree : ∀ C, ∀ i, q i → e.symm (B, C) i = e.symm (B, C₀) i :=
    fun C i hi => (he1 B C ⟨i, hi⟩).trans (he1 B C₀ ⟨i, hi⟩).symm
  have hK : ∀ C, K (e.symm (B, C)) = K (e.symm (B, C₀)) := by
    intro C
    have hU := qUnion_congr (fun i => g.odd i = true) _ _ fun i hi => hagree C i (Or.inl hi)
    simp only [K, rootFac, hU, qAtom_congr (fun i => g.odd i = true) _ _
      fun i hi => hagree C i (Or.inl hi), hagree C root (Or.inr rfl)]
  have hUq : ∀ C, qUnion q (e.symm (B, C)) = qUnion q (e.symm (B, C₀)) :=
    fun C => qUnion_congr q _ _ (hagree C)
  have hUo : ∀ C, qUnion (fun i => g.odd i = true) (e.symm (B, C)) =
      qUnion (fun i => g.odd i = true) (e.symm (B, C₀)) :=
    fun C => qUnion_congr _ _ _ fun i hi => hagree C i (Or.inl hi)
  simp_rw [hK, mul_left_comm _ (K (e.symm (B, C₀)))]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  have hrA : ∀ C, rAtom q (e.symm (B, C)) =
      distinctCellsI (Set.univ \ (qUnion q (e.symm (B, C₀)) : Set Site)) C := by
    intro C
    ext ω
    simp only [rAtom, distinctCellsI, Set.mem_ofPred_eq, hUq C]
    refine and_congr ⟨fun h i j hij => Subtype.ext (h i j i.2 j.2 (by
        rw [he2 B C i, he2 B C j]; exact hij)), fun h i j hi hj hij => ?_⟩
      ⟨fun h i => by rw [← he2 B C i]; exact h i i.2, fun h i hi => ?_⟩
    · have := @h ⟨i, hi⟩ ⟨j, hj⟩ (by
        change (C ⟨i, hi⟩).1 = (C ⟨j, hj⟩).1
        rw [← he2 B C ⟨i, hi⟩, ← he2 B C ⟨j, hj⟩]; exact hij)
      exact congrArg Subtype.val this
    · have := h ⟨i, hi⟩
      rw [← he2 B C ⟨i, hi⟩] at this
      exact this
  simp_rw [hrA, hUo]
  have hc := compare_marked (L := L) (β := β) hβ
    (Set.univ \ (qUnion q (e.symm (B, C₀)) : Set Site))
    (fun _ : {i // ¬ q i} => Set.univ \
      (qUnion (fun i => g.odd i = true) (e.symm (B, C₀)) : Set Site))
    (fun _ => Set.sdiff_subset_sdiff_right
      (Finset.coe_subset.mpr (qUnion_mono _ _ (fun i hi => Or.inl hi) _)))
    (fun i => r i) (fun C => w (e.symm (B, C))) ?_ ?_
  · simp_rw [mul_comm (w _)] at hc ⊢
    refine hc.trans (le_of_eq (tsum_congr fun C => ?_))
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [he2 B C i]
  · intro C C' h
    refine hw1 _ _ (fun i hi => (hagree C i hi).trans (hagree C' i hi).symm) fun i => ?_
    by_cases hi : q i
    · rw [hagree C i hi, hagree C' i hi]
    · rw [show e.symm (B, C) i = C ⟨i, hi⟩ from he2 B C ⟨i, hi⟩,
        show e.symm (B, C') i = C' ⟨i, hi⟩ from he2 B C' ⟨i, hi⟩]
      exact h ⟨i, hi⟩
  · intro C hC i
    have := hw2 _ hC i i.2
    rw [he2 B C i] at this
    exact this

/-- On a cycle or a path with at least two positions every position has a contact. -/
private theorem exists_contact (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (i j : Fin g.n) (hij : i ≠ j) : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := by
  rcases hg with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · exact ⟨i, Or.inl rfl⟩
  · by_cases hi : i.val < r
    · exact ⟨⟨i.val, hi⟩, Or.inl (Fin.ext rfl)⟩
    · have hjr : j.val < r := by
        have h1 := j.2
        have h2 := i.2
        have h3 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        change j.val < r + 1 at h1
        change i.val < r + 1 at h2
        omega
      refine ⟨⟨r - 1, (by change r - 1 < r; omega)⟩, Or.inr (Fin.ext ?_)⟩
      have h2 := i.2
      change i.val < r + 1 at h2
      change r - 1 + 1 = i.val
      omega

/-- A label point of position `i`: an end, at `i`, of one of its contacts. -/
private noncomputable def lab (g : ContactGraph) (ℓ : Fin g.m → Site × Site) (i : Fin g.n) : Site :=
  if h : ∃ e, (g.ends e).1 = i then (ℓ h.choose).1
  else if h' : ∃ e, (g.ends e).2 = i then (ℓ h'.choose).2 else 0

private theorem lab_mem (g : ContactGraph) (ℓ : Fin g.m → Site × Site) (A : Fin g.n → Finset Site)
    (i : Fin g.n) (hex : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
    (hc : ∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) : lab g ℓ i ∈ A i := by
  unfold lab
  split_ifs with h1 h2
  · have := (hc h1.choose).1
    rw [h1.choose_spec] at this
    exact this
  · have := (hc h2.choose).2
    rw [h2.choose_spec] at this
    exact this
  · exfalso
    obtain ⟨e, he | he⟩ := hex
    · exact h1 ⟨e, he⟩
    · exact h2 ⟨e, he⟩

/-- The label-resolved weight of a marked shape tuple. -/
private noncomputable def wt (L : ℕ) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a) (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site)
    (S : Fin g.n → FS) : ℝ≥0∞ :=
  (∏ e, if (ℓ e).1 ∈ (S (g.ends e).1).1 ∧ (ℓ e).2 ∈ (S (g.ends e).2).1 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ (S i).1 then (1 : ℝ≥0∞) else 0) *
      H (Auxiliary164.Ex.readMarks (fun i => (S i).2)) (fun i => (S i).1) ℓ v *
    (if (0 : Site) ∈ (S root).1 then (((S root).1.card : ℝ≥0∞))⁻¹ else 0)

private theorem coeff_eq (L : ℕ) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a) (S : Fin g.n → FS) :
    Auxiliary164.Ex.coeff L root H (fun i => (S i).1) (fun i => (S i).2) =
      ∑' ℓ, ∑' v, wt L g root a H ℓ v S := by
  unfold Auxiliary164.Ex.coeff labelledWeight wt
  split_ifs with h
  · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun ℓ => by rw [← ENNReal.tsum_mul_right]
  · simp

private theorem wt_mono (L : ℕ) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a)
    (hmono : ∀ ℓ v, Monotone fun S : Fin g.n → FS =>
      H (Auxiliary164.Ex.readMarks (fun i => (S i).2)) (fun i => (S i).1) ℓ v)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site)
    (S S' : Fin g.n → FS) (hq : ∀ i, qq g root i → S i = S' i) (hS : ∀ i, S i ≤ S' i) :
    wt L g root a H ℓ v S ≤ wt L g root a H ℓ v S' := by
  unfold wt
  rw [hq root (Or.inr rfl)]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ ?_) (hmono ℓ v hS)) le_rfl
  · refine Finset.prod_le_prod fun e _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨(hS _).1 h1.1, (hS _).1 h1.2⟩ h2
    · exact zero_le
    · exact le_rfl
  · refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun s _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((hS i).1 h1) h2
    · exact zero_le
    · exact le_rfl

private theorem wt_root (L : ℕ) (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site)
    (S : Fin g.n → FS) (h : wt L g root a H ℓ v S ≠ 0) (i : Fin g.n) (hi : ¬ qq g root i) :
    lab g ℓ i ∈ (S i).1 := by
  have hne : i ≠ root := fun h => hi (Or.inr h)
  refine lab_mem g ℓ (fun j => (S j).1) i (exists_contact g hg i root hne) fun e => ?_
  by_contra hc
  apply h
  unfold wt
  rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp only [hc, ite_false])]
  simp

/-- The conditional sequential comparison of the expanded sums. -/
private theorem compare_atoms {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (hmono : ∀ ℓ v, Monotone fun S : Fin g.n → FS =>
      H (Auxiliary164.Ex.readMarks (fun i => (S i).2)) (fun i => (S i).1) ℓ v) :
    (∑' A : Fin g.n → Finset Site, ∑' B : Fin g.n → Finset Bond, Auxiliary164.Ex.coeff L root H A B *
        percolationMeasure L β (gAtom (fun i => (A i, B i)))) ≤
      ∑' A : Fin g.n → Finset Site, ∑' B : Fin g.n → Finset Bond, Auxiliary164.Ex.coeff L root H A B *
        (percolationMeasure L β (qAtom (fun i => g.odd i = true) (fun i => (A i, B i))) *
        ∏ i, (if g.odd i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (qUnion (fun i => g.odd i = true) (fun i => (A i, B i)) : Set Site))
            (A i) (B i)) else 1)) := by
  let E : (Fin g.n → FS) ≃ (Fin g.n → Finset Site) × (Fin g.n → Finset Bond) :=
    { toFun := fun S => (fun i => (S i).1, fun i => (S i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∀ F : (Fin g.n → Finset Site) → (Fin g.n → Finset Bond) → ℝ≥0∞,
      (∑' A, ∑' B, F A B) = ∑' S : Fin g.n → FS, F (fun i => (S i).1) (fun i => (S i).2) := by
    intro F
    rw [← tsum_prod' (f := fun p : (Fin g.n → Finset Site) × (Fin g.n → Finset Bond) => F p.1 p.2)]
    exact (E.tsum_eq (fun p => F p.1 p.2)).symm
  have swap : ∀ F : (Fin g.n → FS) → (Fin g.m → Site × Site) →
      ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
      (∑' S, ∑' ℓ, ∑' v, F S ℓ v) = ∑' ℓ, ∑' v, ∑' S, F S ℓ v := by
    intro F
    rw [tsum_comm]
    exact tsum_congr fun ℓ => tsum_comm
  rw [hsum, hsum]
  simp_rw [coeff_eq, ← ENNReal.tsum_mul_right]
  rw [swap, swap]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => ?_
  exact per_label hβ g root (lab g ℓ) (wt L g root a H ℓ v) (wt_mono L g root a H hmono ℓ v)
    (wt_root L g hg root a H ℓ v)

private theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a) (hH : Auxiliary164.Ex.Internal H)
    (hmono : ∀ ℓ v, Monotone fun S : Fin g.n → FS =>
      H (Auxiliary164.Ex.readMarks (fun i => (S i).2)) (fun i => (S i).1) ℓ v) :
    exposureSum L β g root (gLaw g) (fun ω _ _ => ω none) a H ≤
      exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a H := by
  rw [g_expand L β g root a H hH, Auxiliary164.jo_expand L β g root a H hH]
  refine (compare_atoms hβ g hg root a H hmono).trans (le_of_eq ?_)
  refine tsum_congr fun A => tsum_congr fun B => ?_
  rw [jo_atom]

end Auxiliary2411

set_option linter.unusedVariables false in
theorem odd_first_distinct_graph_comparison_c1 (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) := by
  intro Shape Labels state cut Inv b hb f hfm hf1 F
  have hH : ∀ η A ℓ v, cut F η A ℓ v ≤ 1 := by
    intro η A ℓ v
    have hc : cutoffWeight L β g γ A ≤ 1 := by
      unfold cutoffWeight
      exact Finset.prod_le_one fun i _ => by split_ifs <;> simp
    have hp : (∏ i, f i (ℓ, v) (state η A i)) ≤ 1 :=
      Finset.prod_le_one fun i _ => hf1 i _ _
    calc cut F η A ℓ v = cutoffWeight L β g γ A * (b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)) := rfl
      _ ≤ 1 * (1 * 1) := by gcongr; exact hb _
      _ = 1 := by simp
  have hfin := Auxiliary164.jo_finite hβ g hg root a (cut F) hH
  have hcore := Auxiliary2411.core hβ g hg root a (cut F) ?_ ?_
  rotate_left
  · intro η η' A ℓ v he
    have hs : ∀ i, state η A i = state η' A i := by
      intro i
      refine Prod.ext rfl (Set.ext fun e => ?_)
      change (η i e = true ∧ ∀ x ∈ e.1, x ∈ A i) ↔ (η' i e = true ∧ ∀ x ∈ e.1, x ∈ A i)
      exact ⟨fun h => ⟨he i e h.2 ▸ h.1, h.2⟩, fun h => ⟨(he i e h.2).symm ▸ h.1, h.2⟩⟩
    change cutoffWeight L β g γ A * (b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)) =
      cutoffWeight L β g γ A * (b (ℓ, v) * ∏ i, f i (ℓ, v) (state η' A i))
    simp only [hs]
  · intro ℓ v S S' h
    change cutoffWeight L β g γ (fun i => (S i).1) *
        (b (ℓ, v) * ∏ i, f i (ℓ, v) (state (Auxiliary164.Ex.readMarks (fun i => (S i).2))
          (fun i => (S i).1) i)) ≤
      cutoffWeight L β g γ (fun i => (S' i).1) *
        (b (ℓ, v) * ∏ i, f i (ℓ, v) (state (Auxiliary164.Ex.readMarks (fun i => (S' i).2))
          (fun i => (S' i).1) i))
    refine mul_le_mul' (Auxiliary2411.cutoff_mono L β g γ fun i => (h i).1) (mul_le_mul_right ?_ _)
    refine Finset.prod_le_prod fun i _ => hfm i _ ?_
    refine Prod.mk_le_mk.mpr ⟨(h i).1, fun e he => ⟨?_, fun x hx => (h i).1 (he.2 x hx)⟩⟩
    have h1 := of_decide_eq_true he.1
    exact decide_eq_true ((h i).2 h1)
  unfold exposureG exposureJo
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne hcore)
    (Auxiliary164.exposureUnit_nonneg hβ g a)

end Z6
