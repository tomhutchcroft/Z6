module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning

/-!
# Pair-preserving cuts and the two marked exterior pieces
The ordered tuple is determined by the chosen set of bridges.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary711
noncomputable section

open Auxiliary556 (Tuple Shape Ω after before valid edges)
variable {d L : ℕ} {β : ℝ≥0}

private def pairs (ω : Ω) (x u y v : Site) :=
  {e ∈ pivotalBonds ω x y | u ∈ cluster (Function.update ω e false) x ∧
    v ∈ cluster (Function.update ω e false) y}

private theorem bijection : Auxiliary556.Bijection :=
  path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ h => pivotal_path_order h)

private theorem endpoint {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    (hv : Auxiliary107.setBonds (edges p) false ω ∈ valid A) (hp : Auxiliary556.fits A p)
    {i : Fin (d+1)} {j : Fin d} (hj : ∀ k : Fin d, i = k.castSucc ∨ i = k.succ → k = j)
    {x u : Site} (hx : x ∈ A i) (hu : u ∈ cluster (Function.update ω (p j) false) x) :
    u ∈ A i := by
  induction hu with
  | refl => exact hx
  | @tail a b _ hab ih =>
    obtain ⟨hne, ho⟩ := hab
    let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    change Function.update ω (p j) false e = true at ho
    have he : e ≠ p j := fun h => by rw [h] at ho; simp at ho
    rw [Function.update_of_ne he] at ho
    have hn : e ∉ edges p := by
      intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      obtain ⟨u,hu,v,hv',heq⟩ := hp k
      have hh : s(a,b) = s(u,v) := (congrArg Subtype.val hk.symm).trans heq
      apply he
      rw [← hk]
      apply congrArg p
      apply hj
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl (Auxiliary556.same hv ih hu)
      · exact .inr (Auxiliary556.same hv ih hv')
    change b ∈ (A i : Set Site)
    rw [Auxiliary556.component (hv.2 _) ih]
    exact Relation.ReflTransGen.single ⟨hne, (ite_eq_right hn).trans ho⟩

private theorem post_info {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    {x y : Site} (h : ω ∈ after (pathUnion A) x y A p) :
    cluster ω x = (pathUnion A : Set Site) ∧ y ∈ pathUnion A :=
  ⟨Auxiliary556.joined h.2.2.1 h.2.2.2.2.1 h.2.1 h.1, Auxiliary556.included A _ h.2.2.2.2.2⟩

private theorem post_marks {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    {x y : Site} (h : ω ∈ after (pathUnion A) x y A p) (u v : Site) (hd : 1 ≤ d) :
    (edges p : Set Bond) ⊆ pairs ω x u y v ↔ u ∈ A 0 ∧ v ∈ A (Fin.last d) := by
  obtain ⟨hf, hy⟩ := post_info h
  have hp := ((bijection ω _ x y hf hy d).1 _ _ _ (Auxiliary556.post_cut h)).2
  obtain ⟨_, fits, hv, _, hx, hy'⟩ := h
  constructor
  · intro he
    have hem (j : Fin d) : p j ∈ (edges p : Set Bond) :=
      Finset.mem_image_of_mem p (Finset.mem_univ j)
    exact ⟨endpoint hv fits (j := ⟨0, hd⟩) (by
        intro k hk
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at hk ⊢
        omega) hx
      (he (hem _)).2.1, endpoint hv fits (j := ⟨d-1, by omega⟩) (by
        intro k hk
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hk ⊢
        omega)
        hy' (he (hem _)).2.2⟩
  · rintro ⟨hu, hv'⟩ e he
    have hle : Auxiliary107.setBonds (edges p) false ω ≤ Function.update ω e false := by
      intro f
      by_cases h : f = e
      · subst f
        exact (ite_eq_left (show e ∈ edges p from he)).le.trans (Bool.false_le _)
      · rw [Function.update_of_ne h]
        simp only [Auxiliary107.setBonds]
        split <;> simp
    refine ⟨hp he, cluster_mono hle x ?_, cluster_mono hle y ?_⟩
    · rw [← Auxiliary556.component (hv.2 _) hx]; exact hu
    · rw [← Auxiliary556.component (hv.2 _) hy']; exact hv'

private theorem count_one (hd : 1 ≤ d) (ω : Ω) (x u y v : Site)
    (hfin : (cluster ω x).Finite) :
    (∑' A : Tuple (d+1), ∑' p : Fin d → Bond,
      (after (pathUnion A) x y A p).indicator (fun _ =>
        if u ∈ A 0 ∧ v ∈ A (Fin.last d) then (1 : ℝ≥0∞) else 0) ω) =
      ((pairs ω x u y v).ncard.choose d : ℝ≥0∞) := by
  by_cases hxy : y ∈ cluster ω x
  · let F := hfin.toFinset
    have hf : cluster ω x = (F : Set Site) := hfin.coe_toFinset.symm
    have hy : y ∈ F := hfin.mem_toFinset.mpr hxy
    have hb : (pairs ω x u y v).Finite := (pivotalBonds_finite hxy).subset fun _ h => h.1
    let P := hb.toFinset
    let S : Set (Tuple (d+1) × (Fin d → Bond)) :=
      {q | ω ∈ after (pathUnion q.1) x y q.1 q.2 ∧ u ∈ q.1 0 ∧ v ∈ q.1 (Fin.last d)}
    have hpowers (E : Finset Bond) :
        E ∈ P.powersetCard d ↔ E.card = d ∧ (E : Set Bond) ⊆ pairs ω x u y v := by
      rw [Finset.mem_powersetCard, and_comm]
      simp only [Finset.subset_iff, Set.Finite.mem_toFinset, Finset.mem_coe, P, Set.subset_def]
    obtain ⟨fw,bw⟩ := bijection ω F x y hf hy d
    have hs (q : S) : Auxiliary556.cut ω F x y d (edges q.val.2) q.val.1 q.val.2 := by
      rw [Finset.coe_injective (hf.symm.trans (post_info q.2.1).1)]
      exact Auxiliary556.post_cut q.2.1
    let f (q : S) : P.powersetCard d := ⟨edges q.val.2, (hpowers _).mpr
      ⟨(fw _ _ _ (hs q)).1, (post_marks q.2.1 u v hd).mpr q.2.2⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro q r he
        have he' : edges q.val.2 = edges r.val.2 := congrArg Subtype.val he
        obtain ⟨hc,hsub⟩ := (hpowers _).mp (f q).2
        exact Subtype.ext ((bw _ hc (fun _ h => (hsub h).1)).unique (hs q)
          (by change Auxiliary556.cut _ _ _ _ _ (edges q.val.2) _ _; rw [he']; exact hs r))
      · intro E
        obtain ⟨hc,hsub⟩ := (hpowers _).mp E.2
        obtain ⟨q,hq,_⟩ := bw _ hc (fun _ h => (hsub h).1)
        have hpost : ω ∈ after (pathUnion q.1) x y q.1 q.2 := by
          rw [hq.1]; exact Auxiliary556.cut_post hq
        have he : E.val = edges q.2 := hq.2.2.2.2.2.1
        exact ⟨⟨q,hpost,(post_marks hpost u v hd).mp (he ▸ hsub)⟩, Subtype.ext he.symm⟩
    calc
      _ = ∑' _ : S, (1 : ℝ≥0∞) := by
        rw [tsum_subtype S (fun _ => (1 : ℝ≥0∞)), tsum_prod']
        refine tsum_congr fun A => tsum_congr fun p => ?_
        simp [S, indicator_apply, ite_and]
      _ = ∑' _ : P.powersetCard d, (1 : ℝ≥0∞) :=
        (Equiv.ofBijective f hbij).tsum_eq (fun _ => 1)
      _ = _ := by
        rw [tsum_fintype]
        simp [Finset.card_powersetCard, P, Set.ncard_eq_toFinset_card _ hb]
  · have hn (A : Tuple (d+1)) (p : Fin d → Bond) : ω ∉ after (pathUnion A) x y A p := by
      intro h
      apply hxy
      rw [(post_info h).1]
      exact (post_info h).2
    have he : pairs ω x u y v = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hxy h.1.2.1
    simp [he, hn, Nat.choose_eq_zero_of_lt (show 0 < d from hd)]

private def markMass (A : Tuple (d+1)) : ℝ≥0∞ := (A 0).card * ((A (Fin.last d)).card : ℝ≥0∞)

private def total (d : ℕ) (x y : Site) (ω : Ω) : ℝ≥0∞ :=
  ∑' u, ∑' v, ((pairs ω x u y v).ncard.choose d : ℝ≥0∞)

private theorem count (hd : 1 ≤ d) (ω : Ω) (x y : Site) (hfin : (cluster ω x).Finite) :
    total d x y ω = ∑' A : Tuple (d+1), ∑' p : Fin d → Bond,
      (after (pathUnion A) x y A p).indicator (fun _ => markMass A) ω := by
  simp_rw [total, ← count_one hd ω x _ y _ hfin]
  simp_rw [tsum_comm (ι := Site) (ι' := Tuple (d+1)),
    tsum_comm (ι := Site) (ι' := Fin d → Bond)]
  refine tsum_congr fun A => tsum_congr fun p => ?_
  by_cases h : ω ∈ after (pathUnion A) x y A p
  · simp only [indicator_of_mem h]
    rw [tsum_eq_sum (s := A 0) (fun u hu => by simp [hu])]
    rw [show markMass A = ∑ _ ∈ A 0, ((A (Fin.last d)).card : ℝ≥0∞) by
      simp [markMass, nsmul_eq_mul]]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [tsum_eq_sum (s := A (Fin.last d)) (fun v hv => by simp [hv])]
    simp [hu]
  · simp [h]

private def seed (U : Shape) : Set Ω := {ω | cluster ω 0 = (U : Set Site)}
private def test (U F : Shape) : Ω → ℝ≥0∞ :=
  if (0 : Site) ∈ F then 0 else (seed U).indicator (fun _ => 1)

private theorem test_meas (U F : Shape) : Measurable (test U F) := by
  unfold test
  split
  · exact measurable_const
  · exact measurable_const.indicator (measurableSet_cluster_eq 0 U)

private theorem test_post {U : Shape} {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    {x y : Site} (hx : x ∉ U) (h : ω ∈ after (pathUnion A) x y A p) :
    test U (pathUnion A) (closeAt (pathUnion A) ω) = (seed U).indicator (fun _ => 1) ω := by
  have he := (post_info h).1
  by_cases hz : (0 : Site) ∈ pathUnion A
  · have hn : ω ∉ seed U := by
      intro hU
      have hc : (0 : Site) ∈ cluster ω x := by rw [he]; exact hz
      exact Auxiliary49.cluster_disjoint_of_root_cluster_eq ω U hU hx hc
        (show (0 : Site) ∈ (U : Set Site) by rw [← show cluster ω 0 = _ from hU]; exact mem_cluster_self _ _)
    simp [test, hz, hn]
  have hout : ∀ u ∈ cluster ω 0, u ∉ pathUnion A := by
    intro u hu hu'
    have h' : u ∈ cluster ω x := by rw [he]; exact hu'
    exact hz (show (0 : Site) ∈ (pathUnion A : Set Site) by
      rw [← he, ← cluster_eq_of_mem h', cluster_eq_of_mem hu]
      exact mem_cluster_self _ _)
  simp only [test, hz, ite_false, seed, indicator_apply, Set.mem_ofPred_eq,
    Auxiliary530.cluster_closeAt_eq_of_disjoint hout]

private theorem test_pre {U : Shape} (hU : (0 : Site) ∈ U) (A : Tuple (d+1)) (x y : Site) :
    (before (pathUnion A) x y A).indicator (test U (pathUnion A) ∘ closeAt (pathUnion A)) =
      (Auxiliary574.tupleEvent (Fin.cons U A)).indicator
        (fun _ => if x ∈ A 0 ∧ y ∈ A (Fin.last d) then (1 : ℝ≥0∞) else 0) := by
  funext ω
  rw [Auxiliary574.tupleEvent_cons]
  by_cases hv : ω ∈ Auxiliary574.tupleEvent A
  · have he : ω ∈ Auxiliary574.extensionEvent A U ↔
        (0 : Site) ∉ pathUnion A ∧ cluster ω 0 = (U : Set Site) := by
      change (_ ∧ _ ∧ _) ↔ _
      rw [and_iff_right hv, ← Auxiliary574.outside_iff hv]
      constructor
      · rintro ⟨z,hz,h⟩
        rw [Auxiliary574.outside_cluster_eq hv hz] at h
        have hc : (0 : Site) ∈ cluster ω z := by rw [← h]; exact hU
        refine ⟨?_, (cluster_eq_of_mem hc).trans h.symm⟩
        intro hn
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hn
        have hc' := Auxiliary556.component (hv.1 j) hj
        apply hz
        apply Auxiliary556.included A j
        change z ∈ (A j : Set Site)
        rw [hc', cluster_eq_of_mem hc]
        exact mem_cluster_self _ _
      · rintro ⟨hn,h⟩
        exact ⟨0, hn, h.symm.trans (Auxiliary574.outside_cluster_eq hv hn).symm⟩
    have hval : ω ∈ valid A := ⟨hv.2,hv.1⟩
    by_cases hz : (0 : Site) ∈ pathUnion A
    · simp [indicator_apply, he, hz, test]
    · have hc : cluster (closeAt (pathUnion A) ω) 0 = cluster ω 0 :=
        Auxiliary574.outside_cluster_eq hv hz
      simp only [indicator_apply, he, before, Set.mem_ofPred_eq, hval, true_and,
        Function.comp_apply, test, hz, ite_false, seed, hc, not_false_eq_true]
      split_ifs <;> simp_all
  · have hn : ω ∉ valid A := fun h => hv ⟨h.2,h.1⟩
    simp [before, hn, Auxiliary574.extensionEvent, hv]

private def coeff (L : ℕ) (β : ℝ≥0) (U : Shape) (A : Tuple (d+1)) : ℝ≥0∞ :=
  pathWeight L A * percolationMeasure L β (Auxiliary574.tupleEvent (Fin.cons U A)) * markMass A

-- The seed event only sees the configuration outside the union of the pieces.
private theorem switch_piece (hs : Auxiliary556.Switch L β) {U : Shape} (hU : (0 : Site) ∈ U)
    (x y : Site) (hx : x ∉ U) (A : Tuple (d+1)) :
    (if x ∈ A 0 ∧ y ∈ A (Fin.last d) then coeff L β U A else 0) =
    ENNReal.ofReal (switchingFactor L β ^ d) * ∑' p : Fin d → Bond,
      ∫⁻ ω, (after (pathUnion A) x y A p).indicator (fun _ => markMass A) ω *
        (seed U).indicator (fun _ => 1) ω ∂percolationMeasure L β := by
  let F := pathUnion A
  let g := test U F
  have hh (p : Fin d → Bond) (ω : Ω) :
      (after F x y A p).indicator (fun _ => markMass A) ω *
        (seed U).indicator (fun _ => 1) ω =
      markMass A * (after F x y A p).indicator (g ∘ closeAt F) ω := by
    by_cases h : ω ∈ after F x y A p
    · rw [indicator_of_mem h, indicator_of_mem h, Function.comp_apply]
      exact congrArg (markMass A * ·) (test_post hx h).symm
    · simp [h]
  have hm (p : Fin d → Bond) : Measurable ((after F x y A p).indicator (g ∘ closeAt F)) :=
    ((test_meas U F).comp (measurable_closeAt F)).indicator (Auxiliary556.after_meas _ _ _ _ _)
  rw [← ENNReal.tsum_mul_left]
  have hpiece (p : Fin d → Bond) := Auxiliary556.switch_one hs F x y A p g (test_meas U F)
  dsimp only [g, F] at hh hm hpiece
  simp_rw [hh, lintegral_const_mul _ (hm _), mul_left_comm (ENNReal.ofReal _) (markMass A),
    ← hpiece, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [test_pre hU, lintegral_indicator_const (Auxiliary574.tupleEvent_meas _)]
  by_cases h : (valid A).Nonempty
  · obtain ⟨ω,hω⟩ := h
    rw [← Auxiliary556.resolve L A hω]
    split <;> simp [coeff, mul_comm, mul_left_comm]
  · have he : Auxiliary574.tupleEvent (Fin.cons U A) = ∅ := by
      rw [Auxiliary574.tupleEvent_cons]
      exact not_nonempty_iff_eq_empty.mp fun ⟨ω,hω⟩ => h ⟨ω,hω.1.2,hω.1.1⟩
    simp [coeff, he]

private theorem switched (hs : Auxiliary556.Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {U : Shape} (hU : (0 : Site) ∈ U) (x y : Site) (hx : x ∉ U) (hd : 1 ≤ d) :
    (∑' A : Tuple (d+1), if x ∈ A 0 ∧ y ∈ A (Fin.last d) then coeff L β U A else 0) =
    ENNReal.ofReal (switchingFactor L β ^ d) * ∫⁻ ω, total d x y ω *
      (seed U).indicator (fun _ => 1) ω ∂percolationMeasure L β := by
  have hm (A : Tuple (d+1)) (p : Fin d → Bond) :
      Measurable fun ω => (after (pathUnion A) x y A p).indicator (fun _ => markMass A) ω *
        (seed U).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    (measurable_const.indicator (Auxiliary556.after_meas _ _ _ _ _)).mul
      (measurable_const.indicator (measurableSet_cluster_eq 0 U))
  simp_rw [switch_piece hs hU x y hx, ENNReal.tsum_mul_left,
    ← lintegral_tsum (fun p => (hm _ p).aemeasurable),
    ← lintegral_tsum (fun A => (Measurable.tsum (hm A)).aemeasurable)]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  simp_rw [ENNReal.tsum_mul_right, count hd ω x y (hω x)]

private theorem total_meas (d : ℕ) (x y : Site) : Measurable (total d x y) := by
  have hc (a b : Site) : MeasurableSet {ω : Ω | b ∈ cluster ω a} :=
    Bridge.measurable_cluster a (measurableSet_mem b)
  refine Measurable.tsum fun u => Measurable.tsum fun v => ?_
  have hp : Measurable (fun ω => pairs ω x u y v) := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    have hm : Measurable (fun ω : Ω => Function.update ω e false) := by fun_prop
    exact (((measurable_pi_apply e) (measurableSet_singleton true)).inter
      ((hc x y).inter ((hc x y).preimage hm).compl)).inter
        (((hc x u).preimage hm).inter ((hc y v).preimage hm))
  exact (measurable_of_countable (fun n : ℕ => (n.choose d : ℝ≥0∞))).comp (measurable_ncard.comp hp)

private theorem total_off {U : Shape} {x y : Site} (hx : x ∉ U) (hy : y ∉ U)
    {ω : Ω} (h : ω ∈ seed U) :
    total d x y (closeAt U ω) = total d x y ω := by
  have he (e : Bond) (z : Site) (hz : z ∉ U) :
      cluster (Function.update (closeAt U ω) e false) z = cluster (Function.update ω e false) z := by
    rw [Auxiliary530.update_closeAt]
    refine Auxiliary530.cluster_closeAt_eq_of_disjoint fun b hb =>
      Auxiliary49.cluster_disjoint_of_root_cluster_eq ω U h hz (cluster_mono ?_ z hb)
    intro f
    by_cases hf : f = e
    · subst f; simp
    · simp [Function.update_of_ne hf]
  simp only [total, pairs, Auxiliary530.pivotalBonds_closeAt ω U h hx y, he _ x hx, he _ y hy]

private def bridges (U : Shape) (ω : Ω) (x u y v : Site) :=
  {e ∈ pivotalBonds (closeAt U ω) x y |
    u ∈ clusterOff U (Function.update ω e false) x ∧
    v ∈ clusterOff U (Function.update ω e false) y}

private def kernel (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (d : ℕ) (U : Shape) (x y : Site) :=
  ∫⁻ ω, ∑' u, ∑' v, a * ((bridges U ω x u y v).ncard.choose d : ℝ≥0∞)
    ∂percolationMeasure L β

private theorem kernel_eq (hs : Auxiliary556.Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {U : Shape} (hU : (0 : Site) ∈ U) {x y : Site} (hx : x ∉ U) (hy : y ∉ U)
    (hd : 1 ≤ d) (a : ℝ≥0∞) :
    ENNReal.ofReal (switchingFactor L β ^ d) * percolationMeasure L β (seed U) *
      kernel L β a d U x y =
    a * ∑' A : Tuple (d+1), if x ∈ A 0 ∧ y ∈ A (Fin.last d) then coeff L β U A else 0 := by
  have he (ω : Ω) (u v : Site) : bridges U ω x u y v = pairs (closeAt U ω) x u y v := by
    simp only [bridges, clusterOff, Set.mem_ofPred_eq, pairs, hx, hy, not_false_eq_true, true_and, Auxiliary530.update_closeAt]
  have hk : kernel L β a d U x y =
      a * ∫⁻ ω, total d x y (closeAt U ω) ∂percolationMeasure L β := by
    simp only [kernel, he, ENNReal.tsum_mul_left]
    exact lintegral_const_mul _ ((total_meas d x y).comp (measurable_closeAt U))
  have hm := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β U 0
    (fun _ => cluster_conditioning_indep L β U 0) _ (total_meas d x y)
  have he' (ω : Ω) : total d x y ω * (seed U).indicator (fun _ => (1 : ℝ≥0∞)) ω =
      total d x y (closeAt U ω) * (seed U).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : ω ∈ seed U
    · rw [total_off hx hy h]
    · simp [h]
  rw [hk, switched hs hb hU x y hx hd, lintegral_congr he']
  unfold seed
  rw [hm]
  ac_rfl

private abbrev Out (U : Shape) := {x : Site // x ∉ U}
private def link (L : ℕ) (B : Shape) (b x : Site) : ℝ≥0∞ :=
  if x ∈ B then ENNReal.ofReal (interaction L (x - b)) else 0

private theorem sum_link (L : ℕ) (U B : Shape) (h : ∀ z ∈ B, z ∉ U) :
    (∑' b : U, ∑' x : Out U, link L B b x) = mergeRate L U B := by
  refine tsum_congr fun b => ?_
  refine (tsum_subtype_eq_of_support_subset (s := {x : Site | x ∉ U}) (f := link L B b) (by
    intro z hz
    exact h z (by by_contra hn; exact hz (by simp [link, hn])))).trans ?_
  refine Eq.trans ?_ (tsum_subtype (B : Set Site) (fun x => ENNReal.ofReal (interaction L (x - b.val)))).symm
  exact tsum_congr fun x => by simp [indicator_apply, link]

private theorem sum_pair (L : ℕ) (β : ℝ≥0) (U : Shape) (A : Tuple (d+1)) :
    (∑' b : U, ∑' c : U, ∑' x : Out U, ∑' y : Out U,
      ENNReal.ofReal (interaction L (x.val - b.val) * interaction L (y.val - c.val)) *
        (if x.val ∈ A 0 ∧ y.val ∈ A (Fin.last d) then coeff L β U A else 0)) =
      mergeRate L U (A 0) * mergeRate L U (A (Fin.last d)) * coeff L β U A := by
  by_cases h : (Auxiliary574.tupleEvent (Fin.cons U A)).Nonempty
  · obtain ⟨ω,hω⟩ := h
    have hv : ω ∈ valid (Fin.cons U A) := ⟨hω.2,hω.1⟩
    have hn (i : Fin (d+1)) (z : Site) (hz : z ∈ A i) (hu : z ∈ U) : False := by
      exact Fin.succ_ne_zero i (Auxiliary556.same hv (i := i.succ) (j := 0) hz hu)
    rw [← sum_link L U _ (hn 0), ← sum_link L U _ (hn (Fin.last d))]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [tsum_comm]
    refine tsum_congr fun x => tsum_congr fun c => tsum_congr fun y => ?_
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _)]
    unfold link
    by_cases hx : x.val ∈ A 0 <;> by_cases hy : y.val ∈ A (Fin.last d) <;> simp [hx,hy]
  · simp [coeff, Set.not_nonempty_iff_eq_empty.mp h]

private def row (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (d : ℕ) (U : Shape) :=
  ∑ b ∈ U, ∑ c ∈ U, ∑' x : Out U, ∑' y : Out U,
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      kernel L β a d U x y

private theorem row_eq (hs : Auxiliary556.Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {U : Shape} (hU : (0 : Site) ∈ U) (hd : 1 ≤ d) (a : ℝ≥0∞) :
    ENNReal.ofReal (switchingFactor L β ^ d) * percolationMeasure L β (seed U) *
      row L β a d U =
    a * ∑' A : Tuple (d+1),
      mergeRate L U (A 0) * mergeRate L U (A (Fin.last d)) * coeff L β U A := by
  unfold row
  rw [← Finset.tsum_subtype]
  conv_lhs =>
    rhs
    arg 1
    ext b
    rw [← Finset.tsum_subtype]
  simp_rw [← sum_pair, ← ENNReal.tsum_mul_left,
    tsum_comm (ι := Tuple (d+1)) (ι' := ↥U), tsum_comm (ι := Tuple (d+1)) (ι' := Out U)]
  refine tsum_congr fun b => tsum_congr fun c => tsum_congr fun x => tsum_congr fun y => ?_
  rw [mul_left_comm, kernel_eq hs hb hU x.2 y.2 hd, mul_left_comm _ a]
  simp_rw [ENNReal.tsum_mul_left]

open Auxiliary574 (anchored shapes rootFactor tupleEvent)

private theorem expand (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Fin (d+1) → ℕ) :
    cycleSum L β (d+1) a = anchored L β 0 (fun A => cycleWeight L (shapes A) *
      ∏ j, ((A j).card : ℝ≥0∞) ^ a j) := by
  unfold cycleSum
  rw [Auxiliary574.rootBracket_anchored hb (n := d) (fun A => cycleWeight L A *
    ∏ j, ((A j).encard : ℝ≥0∞) ^ a j)]
  simp only [shapes, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

private theorem finite_cycle (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin (d+1) → ℕ) :
    cycleSum L β (d+1) a < ⊤ := by
  rw [expand hb]
  refine Auxiliary574.cycle_finite hb (fun _ => 1) ?_ a |>.trans_eq' ?_
  · intro k
    simpa only [pow_zero] using Auxiliary574.card_moments hb 0 k
  · simp

private def weight (L : ℕ) {m : ℕ} (i j : Fin m) (A : Tuple m) :=
  cycleWeight L (shapes A) * ((A i).card * ((A j).card : ℝ≥0∞))

private theorem two (hb : (β : ℝ≥0∞) < criticalIntensity L) (i j : Fin (d+1)) :
    cycleSum L β (d+1) (markVector [i,j]) = anchored L β 0 (weight L i j) := by
  rw [expand hb]
  have ha (k : Fin (d+1)) : markVector [i,j] k =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    simp only [markVector, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  simp only [ha, pow_add, Finset.prod_mul_distrib]
  simp
  rfl

private theorem start (hb : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) :
    cycleSum L β (d+2) (markVector [Fin.succ 0, Fin.last (d+1)]) =
      ∑' U : Shape, (∑' A : Tuple (d+1),
        mergeRate L U (A 0) * mergeRate L U (A (Fin.last d)) * coeff L β U A) *
          rootFactor 0 U := by
  rw [two hb]
  unfold anchored
  let e := Fin.consEquiv (fun _ : Fin (d+2) => Shape)
  rw [← e.tsum_eq, tsum_prod']
  refine tsum_congr fun U => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [e, Fin.consEquiv_apply, weight, Auxiliary574.cycle_cons, Fin.rev_zero,
    ← Fin.succ_last, Fin.cons_zero, Fin.cons_succ, coeff, markMass]
  rw [Auxiliary45.mergeRate_symm L U (A 0), Auxiliary45.mergeRate_symm L U (A (Fin.last d))]
  ac_rfl

private theorem raw (hs : Auxiliary556.Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 1 ≤ d) (a : ℝ≥0∞) :
    ENNReal.ofReal (switchingFactor L β ^ d) * clusterAverage L β (finLift (row L β a d)) =
      a * cycleSum L β (d+2) (markVector [Fin.succ 0, Fin.last (d+1)]) := by
  rw [start hb, clusterAverage, lintegral_comp_cluster_eq_tsum hb
    (fun S => finLift (row L β a d) S / (S.encard : ℝ≥0∞)),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun U => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  by_cases hU : (0 : Site) ∈ U
  · rw [rootFactor, indicator_of_mem (show (0 : Site) ∈ (U : Set Site) from hU),
      div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) (row_eq hs hb hU hd a)
  · have he : {ω : Ω | cluster ω 0 = (U : Set Site)} = ∅ := by
      exact eq_empty_of_forall_notMem fun ω h =>
        hU (show 0 ∈ (U : Set Site) by rw [← show cluster ω 0 = _ from h]; exact mem_cluster_self _ _)
    simp [rootFactor, hU, he]

theorem rotate (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i j : Fin (d+1)) :
    cycleSum L β (d+1) (markVector [finRotate (d+1) i, finRotate (d+1) j]) =
      cycleSum L β (d+1) (markVector [i,j]) := by
  let r := finRotate (d+1)
  rw [two hb, two hb, Auxiliary574.anchored_congr_root L β 0 (r 0) _ (by
    intro z A; simp only [weight, Auxiliary574.cycle_move]; simp [Auxiliary574.move])]
  let e : Equiv.Perm (Tuple (d+1)) := Equiv.arrowCongr r.symm (Equiv.refl Shape)
  unfold anchored
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun A => ?_
  have he : e A = A ∘ r := rfl
  have ht : tupleEvent (A ∘ r) = tupleEvent A := by
    ext ω
    simp only [tupleEvent, Set.mem_ofPred_eq, Function.comp_apply]
    refine and_congr ⟨fun h j => ?_, fun h j => h _⟩ (r.injective_comp A)
    obtain ⟨k, rfl⟩ := r.surjective j
    exact h k
  have hw : cycleWeight L (shapes (A ∘ r)) = cycleWeight L (shapes A) := by
    unfold cycleWeight
    exact Equiv.prod_comp r (fun k => mergeRate L (A k) (A (r k)))
  rw [he, ht, weight, weight, hw]
  rfl

private theorem normalize {s u n : ℝ} (hs : 0 < s) (hu : 0 < u) (hn : 0 < n)
    {X Y : ℝ≥0∞} (h : ENNReal.ofReal s * X = ENNReal.ofReal n⁻¹ * Y) :
    X / ENNReal.ofReal u = Y / ENNReal.ofReal (n * s * u) := by
  rw [ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hn.le, mul_assoc,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top,
    mul_assoc, h, ← mul_assoc, ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne',
    ENNReal.ofReal_one, one_mul]

/-- The two exterior marks exhaust the volume factor in the normalization. -/
theorem identify (hL : 1 ≤ L) (hβ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 2) (hd : 1 ≤ d) :
    let n := clockScale L β
    let a := markVector [Fin.succ 0, Fin.last (d+1)]
    let mass := clusterAverage L β (finLift fun U : Finset Site =>
      ∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, ENNReal.ofReal ((n ^ d)⁻¹) *
            (({e ∈ pivotalBonds (closeAt U cfg) x.val y.val |
              x' ∈ clusterOff U (Function.update cfg e false) x.val ∧
              y' ∈ clusterOff U (Function.update cfg e false) y.val} : Set Bond).ncard.choose d : ℝ≥0∞)
            ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    mass < ⊤ ∧ cycleSum L β (d+2) a < ⊤ ∧ mass.toReal = normalizedCycleSum L β (d+2) a := by
  intro n a mass
  have hs : 0 < switchingFactor L β :=
    div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ) (entryJ_pos hL))))
  have hU : cycleUnitU L β (d+2) = n ^ d * switchingFactor L β ^ d * cycleUnitU L β 2 := by
    rw [← mul_pow, show n * switchingFactor L β = flowG L β * chiReal L β from
      div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU, pow_add]
    ring
  have hp : 0 < cycleUnitU L β (d+2) := by
    rw [hU]
    exact mul_pos (mul_pos (pow_pos hn _) (pow_pos hs _)) hu
  have hm : mass = cycleSum L β (d+2) a / ENNReal.ofReal (cycleUnitU L β (d+2)) := by
    rw [hU]
    exact normalize (pow_pos hs d) hu (pow_pos hn d) (raw (Auxiliary652.switching_rate_identity hL hβ)
      hb hd _)
  have hf := finite_cycle hb a
  rw [hm, ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le]
  refine ⟨ENNReal.div_lt_top hf.ne (ENNReal.ofReal_pos.mpr hp).ne', hf, ?_⟩
  simp [normalizedCycleSum, a, sum_markVector]

end
end Auxiliary711
end Z6
