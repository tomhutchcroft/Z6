module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Sequential exposure with killed roots

With the first marked cluster fixed, its shape depends on the bonds touching it. The remaining
marked clusters in its complement depend on disjoint bond coordinates. Iterating this
factorization compares the masses of complete finite shape tuples.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Shape := Set Site × Set Bond

open Auxiliary839 (cut)
open Auxiliary78.Domain (domainCluster)

private noncomputable def exposedShape (S : Set Site) (ω : Config) (x : Site) : Shape :=
  (domainCluster S ω x, {e | cut S ω e = true ∧ ∀ z ∈ e.1, z ∈ domainCluster S ω x})

private theorem exposedShape_fst_of_mem {S : Set Site} {x : Site} (hx : x ∈ S) (ω : Config) :
    (exposedShape S ω x).1 = cluster (cut S ω) x := by
  simp only [exposedShape, domainCluster, ite_eq_left hx]
  rfl

private theorem exposedShape_subset {S : Set Site} (ω : Config) (x : Site) :
    (exposedShape S ω x).1 ⊆ S := by
  by_cases hx : x ∈ S
  · rw [exposedShape_fst_of_mem hx]
    exact Auxiliary843.cutCluster_subset hx
  · simp [exposedShape, domainCluster, hx]

private theorem exposedShape_nonempty {S : Set Site} {x : Site} {ω : Config}
    (h : (exposedShape S ω x).1.Nonempty) : x ∈ (exposedShape S ω x).1 := by
  by_cases hx : x ∈ S
  · rw [exposedShape_fst_of_mem hx]
    exact mem_cluster_self _ _
  · simp [exposedShape, domainCluster, hx] at h

private theorem cut_mono_domain {S T : Set Site} (hST : S ⊆ T) (ω : Config) :
    cut S ω ≤ cut T ω := by
  intro e
  by_cases he : ∀ z ∈ e.1, z ∈ S
  · rw [cut, cut, ite_eq_left he, ite_eq_left (fun z hz => hST (he z hz))]
  · rw [cut, ite_eq_right he]
    exact Bool.false_le _

private theorem exposedShape_mono {S T : Set Site} (hST : S ⊆ T) (ω : Config) (x : Site) :
    exposedShape S ω x ≤ exposedShape T ω x := by
  have hcut := cut_mono_domain hST ω
  have hf : (exposedShape S ω x).1 ⊆ (exposedShape T ω x).1 := by
    by_cases hx : x ∈ S
    · rw [exposedShape_fst_of_mem hx, exposedShape_fst_of_mem (hST hx)]
      exact cluster_mono hcut x
    · simp [exposedShape, domainCluster, hx]
  exact ⟨hf, fun e he => ⟨Bool.le_iff_imp.mp (hcut e) he.1, fun z hz => hf (he.2 z hz)⟩⟩

private theorem measurable_exposedShape (S : Set Site) (x : Site) :
    Measurable (fun ω => exposedShape S ω x) := by
  have hA := Auxiliary78.Domain.measurable_domainCluster S x
  refine hA.prodMk (Measurable.of_mem fun e => ?_)
  change Measurable (fun ω : Config =>
    cut S ω e = true ∧ ∀ z ∈ e.1, z ∈ domainCluster S ω x)
  have hcut : Measurable (fun ω : Config => cut S ω e) := by
    unfold cut
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  exact (hcut.eq_const true).and
    (Measurable.forall fun z => Measurable.forall fun (_ : z ∈ e.1) => hA.mem)

private theorem measurable_shape_fiber (S : Set Site) (x : Site) (p : Shape) :
    MeasurableSet {ω : Config | exposedShape S ω x = p} :=
  (measurable_exposedShape S x) (measurableSet_singleton p)

private theorem exposedShape_eq_of_cut_eq {S : Set Site} {ω η : Config} (x : Site)
    (h : cut S ω = cut S η) : exposedShape S ω x = exposedShape S η x := by
  have h' : Auxiliary78.Domain.cut S ω = Auxiliary78.Domain.cut S η := h
  simp only [exposedShape, domainCluster, h, h']

/-- The fiber of a finite marked cluster depends only on its incident bonds. -/
private theorem shape_fiber_agree {S : Set Site} {ω η : Config} {x : Site}
    (A : Finset Site) (E : Set Bond) (hx : x ∈ S) (hxA : x ∈ A)
    (h : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → cut S ω e = cut S η e) :
    exposedShape S ω x = ((A : Set Site), E) ↔ exposedShape S η x = ((A : Set Site), E) := by
  have transfer {ω η : Config}
      (hag : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → cut S ω e = cut S η e)
      (hw : exposedShape S ω x = ((A : Set Site), E)) : exposedShape S η x = ((A : Set Site), E) := by
    have hwA : (exposedShape S ω x).1 = (A : Set Site) := congrArg Prod.fst hw
    have hηA : (exposedShape S η x).1 = (A : Set Site) := by
      rw [exposedShape_fst_of_mem hx] at hwA ⊢
      exact (Auxiliary59.cluster_eq_of_agree_touching A x hxA _ _ hag).mp hwA
    refine Prod.ext hηA ?_
    rw [← hw]
    ext e
    change (cut S η e = true ∧ ∀ z ∈ e.1, z ∈ (exposedShape S η x).1) ↔
      cut S ω e = true ∧ ∀ z ∈ e.1, z ∈ (exposedShape S ω x).1
    rw [hwA, hηA]
    by_cases he : ∀ z ∈ e.1, z ∈ (A : Set Site)
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ e.1 := by
        obtain ⟨e, _⟩ := e
        induction e using Sym2.ind with
        | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      rw [hag e ⟨a, he a ha, ha⟩]
    · exact ⟨fun hh => (he hh.2).elim, fun hh => (he hh.2).elim⟩
  exact ⟨transfer h, transfer (fun e he => (h e he).symm)⟩

/-- Deleting a cluster leaves every other marked cluster unchanged. -/
private theorem exposedShape_delete {S : Set Site} {ω : Config} {x y : Site}
    (hx : x ∈ S) (hy : y ∈ S) (hout : y ∉ (exposedShape S ω x).1) :
    exposedShape (S \ (exposedShape S ω x).1) ω y = exposedShape S ω y := by
  let T := S \ (exposedShape S ω x).1
  have hyT : y ∈ T := ⟨hy, hout⟩
  have hT : cluster (cut S ω) y ⊆ T := by
    intro z hz
    refine ⟨Auxiliary843.cutCluster_subset hy hz, fun hzx => hout ?_⟩
    rw [exposedShape_fst_of_mem hx] at hzx ⊢
    rw [← cluster_eq_of_mem hzx, cluster_eq_of_mem hz]
    exact mem_cluster_self _ _
  have hcut : cut T (cut S ω) = cut T ω := by
    rw [Auxiliary843.cut_cut_comm, Set.inter_eq_left.mpr Set.sdiff_subset]
  have hfst : (exposedShape T ω y).1 = (exposedShape S ω y).1 := by
    rw [exposedShape_fst_of_mem hyT, exposedShape_fst_of_mem hy, ← hcut]
    exact Auxiliary839.cluster_cut _ _ _ hT
  refine Prod.ext hfst ?_
  ext e
  change (cut T ω e = true ∧ ∀ z ∈ e.1, z ∈ (exposedShape T ω y).1) ↔
    cut S ω e = true ∧ ∀ z ∈ e.1, z ∈ (exposedShape S ω y).1
  rw [hfst, exposedShape_fst_of_mem hy]
  by_cases he : ∀ z ∈ e.1, z ∈ cluster (cut S ω) y
  · rw [← hcut, cut, ite_eq_left (fun z hz => hT (he z hz))]
  · simp [he]

private def jointFiber {ι : Type*} (l : List ι) (S : Set Site) (r : ι → Site)
    (p : ι → Shape) : Set Config :=
  {ω | ∀ i ∈ l, exposedShape S ω (r i) = p i}

private theorem measurable_jointFiber {ι : Type*} (l : List ι) (S : Set Site) (r : ι → Site)
    (p : ι → Shape) : MeasurableSet (jointFiber l S r p) := by
  induction l with
  | nil => simp [jointFiber]
  | cons j l ih =>
    rw [show jointFiber (j :: l) S r p =
        {ω | exposedShape S ω (r j) = p j} ∩ jointFiber l S r p by
      ext ω
      simp [jointFiber]]
    exact (measurable_shape_fiber _ _ _).inter ih

private theorem jointFiber_cons_mass {ι : Type*} (L : ℕ) (β : ℝ≥0) (j : ι) (l : List ι)
    (S : Set Site) (r : ι → Site) (A : ι → Finset Site) (E : ι → Set Bond)
    (hr : ∀ i ∈ j :: l, r i ∈ A i) (hS : ∀ i ∈ j :: l, (A i : Set Site) ⊆ S)
    (hd : ∀ i ∈ l, Disjoint (A j : Set Site) (A i : Set Site)) :
    let p : ι → Shape := fun i => (A i, E i)
    let μ := percolationMeasure L β
    μ (jointFiber (j :: l) S r p) = μ {ω | exposedShape S ω (r j) = p j} *
      μ (jointFiber l (S \ (A j : Set Site)) r p) := by
  intro p μ
  let U : Set Config := {ω | exposedShape S ω (r j) = p j}
  let T := S \ (A j : Set Site)
  let V := jointFiber l T r p
  have hj : r j ∈ S := hS j (by simp) (hr j (by simp))
  have hsplit : jointFiber (j :: l) S r p = U ∩ V := by
    ext ω
    simp only [jointFiber, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
      mem_inter_iff, U, V]
    refine and_congr_right fun hω => forall_congr' fun i => imp_congr_right fun hi => ?_
    have hA : (exposedShape S ω (r j)).1 = (A j : Set Site) := congrArg Prod.fst hω
    have hiA := hr i (List.mem_cons_of_mem _ hi)
    have hiS := hS i (List.mem_cons_of_mem _ hi) hiA
    have hiout : r i ∉ (exposedShape S ω (r j)).1 :=
      hA.symm ▸ fun hit => Set.disjoint_left.mp (hd i hi) hit hiA
    rw [show exposedShape T ω (r i) = exposedShape S ω (r i) by
      simpa only [hA, T] using exposedShape_delete hj hiS hiout]
  rw [hsplit]
  let I : Set Bond := {e | ∃ a ∈ A j, a ∈ e.1}
  let O : Set Bond := {e | ∀ a ∈ e.1, a ∈ T}
  have hIO : Disjoint I O := by
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨a, ha, hae⟩ hO
    exact (hO a hae).2 ha
  refine Auxiliary218.indep_percolation L β hIO
    (measurable_shape_fiber _ _ _) (measurable_jointFiber _ _ _ _) ?_ ?_
  · intro ω η h
    apply shape_fiber_agree (A j) (E j) hj (hr j (by simp))
    intro e he
    by_cases hinside : ∀ z ∈ e.1, z ∈ S
    · simp only [cut, ite_eq_left hinside, h e he]
    · simp [cut, hinside]
  · intro ω η h
    have hcut : cut T ω = cut T η := by
      funext e
      by_cases he : e ∈ O
      · exact (ite_eq_left he).trans ((h e he).trans (ite_eq_left he).symm)
      · exact (ite_eq_right he).trans (ite_eq_right he).symm
    exact forall_congr' fun i => imp_congr_right fun _ => by
      rw [exposedShape_eq_of_cut_eq (r i) hcut]

private def remaining {ι : Type*} (l : List ι) (S : Set Site) (p : ι → Shape)
    (n : ℕ) : Set Site :=
  (l.take n).foldl (fun T i => T \ (p i).1) S

private theorem jointFiber_mass {ι : Type*} (L : ℕ) (β : ℝ≥0) (l : List ι) (hl : l.Nodup)
    (S : Set Site) (r : ι → Site) (A : ι → Finset Site) (E : ι → Set Bond)
    (hr : ∀ i ∈ l, r i ∈ A i) (hS : ∀ i ∈ l, (A i : Set Site) ⊆ S)
    (hd : Pairwise (fun i j => Disjoint (A i : Set Site) (A j : Set Site))) :
    let p : ι → Shape := fun i => (A i, E i)
    let μ := percolationMeasure L β
    μ (jointFiber l S r p) =
      ∏ k : Fin l.length, μ {ω | exposedShape (remaining l S p k.val) ω (r l[k]) = p l[k]} := by
  intro p μ
  induction l generalizing S with
  | nil => simp [jointFiber, μ]
  | cons j l ih =>
    have hj := List.nodup_cons.mp hl
    have hdisj (i : ι) (hi : i ∈ l) : Disjoint (A j : Set Site) (A i : Set Site) :=
      hd (fun heq => hj.1 (heq ▸ hi))
    have htail (i : ι) (hi : i ∈ l) : (A i : Set Site) ⊆ S \ (A j : Set Site) :=
      fun _ ha => ⟨hS i (List.mem_cons_of_mem _ hi) ha,
        fun hj => Set.disjoint_left.mp (hdisj i hi) hj ha⟩
    rw [jointFiber_cons_mass L β j l S r A E hr hS hdisj]
    rw [ih hj.2 _ (fun i hi => hr i (List.mem_cons_of_mem _ hi)) htail]
    simp only [List.length_cons, Fin.prod_univ_succ, remaining, Fin.val_zero, Fin.val_succ,
      List.take_zero, List.foldl_nil, List.take_succ_cons, List.foldl_cons,
      p, μ]
    rfl

private noncomputable def deleteExposed {ι : Type*} (r : ι → Site) (ω : ι → Config)
    (S : Set Site) (i : ι) : Set Site :=
  S \ (exposedShape S (ω i) (r i)).1

private noncomputable def killedShape {m : ℕ} (S : Set Site) (r : Fin m → Site)
    (ω : Fin m → Config) (i : Fin m) : Shape :=
  exposedShape (((List.finRange m).take i.val).foldl (deleteExposed r ω) S) (ω i) (r i)

/-- A prescribed tuple fixes the domains in which its components are tested. -/
private theorem exposure_fibers {ι : Type*} (l : List ι) (S : Set Site) (r : ι → Site)
    (ω : ι → Config) (p : ι → Shape) :
    (∀ k : Fin l.length,
      exposedShape ((l.take k.val).foldl (deleteExposed r ω) S) (ω l[k]) (r l[k]) = p l[k]) ↔
    (∀ k : Fin l.length,
      exposedShape (remaining l S p k.val) (ω l[k]) (r l[k]) = p l[k]) := by
  induction l generalizing S with
  | nil => simp
  | cons j l ih =>
    simp only [List.length_cons, Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ, List.take_zero,
      List.foldl_nil, List.take_succ_cons, List.foldl_cons, remaining]
    refine and_congr_right fun hj => ?_
    change exposedShape S (ω j) (r j) = p j at hj
    rw [deleteExposed, hj]
    exact ih _

private theorem finRange_get {m : ℕ} (i : Fin (List.finRange m).length) :
    (List.finRange m)[i] = Fin.cast List.length_finRange i :=
  List.getElem_finRange i.isLt

private theorem killedShape_fiber {m : ℕ} (S : Set Site) (r : Fin m → Site) (p : Fin m → Shape) :
    {ω | killedShape S r ω = p} =
      Set.pi Set.univ (fun i => {ω | exposedShape (remaining (List.finRange m) S p i.val)
        ω (r i) = p i}) := by
  ext ω
  simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
  have reindex (P : Fin m → Prop) :
      (∀ k : Fin (List.finRange m).length, P (Fin.cast List.length_finRange k)) ↔ ∀ i, P i := by
    refine ⟨fun h i => ?_, fun h i => h _⟩
    exact h (Fin.cast List.length_finRange.symm i)
  rw [← reindex (fun i => killedShape S r ω i = p i),
    ← reindex (fun i => exposedShape (remaining (List.finRange m) S p i.val) (ω i) (r i) = p i)]
  simpa only [finRange_get, killedShape, Fin.val_cast] using
    exposure_fibers (List.finRange m) S r ω p

private theorem fold_delete_subset {ι : Type*} (l : List ι) (r : ι → Site) (ω : ι → Config)
    (S : Set Site) : l.foldl (deleteExposed r ω) S ⊆ S := by
  induction l generalizing S with
  | nil => exact fun _ h => h
  | cons j l ih => exact (ih (deleteExposed r ω S j)).trans Set.sdiff_subset

private theorem killedShape_disjoint {m : ℕ} (S : Set Site) (r : Fin m → Site)
    (ω : Fin m → Config) : Pairwise (fun i j => Disjoint (killedShape S r ω i).1
      (killedShape S r ω j).1) := by
  have ordered {i j : Fin m} (hij : i < j) :
      Disjoint (killedShape S r ω i).1 (killedShape S r ω j).1 := by
    let l := List.finRange m
    let d := deleteExposed r ω
    let Ti := (l.take i.val).foldl d S
    have ht : l.take (i.val + 1) = l.take i.val ++ [i] := by
      have hi : i.val < l.length := by simp [l]
      have hget : l[i.val] = i := List.getElem_finRange hi
      rw [← List.take_concat_get' l i.val hi, hget]
    have hprefix : l.take (i.val + 1) ++ (l.take j.val).drop (i.val + 1) = l.take j.val := by
      simpa only [List.take_take, Nat.min_eq_left (show i.val + 1 ≤ j.val from hij)] using
        List.take_append_drop (i.val + 1) (l.take j.val)
    have hsub : (l.take j.val).foldl d S ⊆ d Ti i := by
      rw [← hprefix, ht, List.append_assoc, List.foldl_append, List.cons_append, List.nil_append,
        List.foldl_cons]
      exact fold_delete_subset _ r ω _
    exact Set.disjoint_left.mpr fun _ hi hj =>
      (hsub (exposedShape_subset _ _ hj)).2 hi
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

private theorem finite_exposedShape_bonds {S : Set Site} {ω : Config} {x : Site}
    (h : (exposedShape S ω x).1.Finite) : (exposedShape S ω x).2.Finite := by
  let A := (exposedShape S ω x).1
  let f : A × A → Sym2 Site := fun a => s((a.1 : Site), (a.2 : Site))
  have : Finite A := h
  refine ((Set.finite_range f).preimage_embedding
    (Function.Embedding.subtype (fun e : Sym2 Site => ¬ e.IsDiag))).subset ?_
  rintro ⟨e, he⟩ hopen
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ A := hopen.2 a (Sym2.mem_mk_left _ _)
    exact ⟨(⟨a, ha⟩, ⟨b, hopen.2 b (Sym2.mem_mk_right _ _)⟩), rfl⟩

private abbrev FiniteShape := Finset Site × Finset Bond

private abbrev Admissible {m : ℕ} (D : Set Site) (r : Fin m → Site) :=
  {p : Fin m → FiniteShape // (∀ i, r i ∈ (p i).1) ∧
    (∀ i, ((p i).1 : Set Site) ⊆ D) ∧
    Pairwise (fun i j => Disjoint ((p i).1 : Set Site) ((p j).1 : Set Site))}

private def decode {m : ℕ} {D : Set Site} {r : Fin m → Site}
    (p : Admissible D r) (i : Fin m) : Shape :=
  ((p.1 i).1, (p.1 i).2)

private theorem decode_injective {m : ℕ} {D : Set Site} {r : Fin m → Site} :
    Function.Injective (decode (D := D) (r := r)) := by
  intro p q h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  exact Prod.ext (Finset.coe_injective (congrArg Prod.fst hi))
    (Finset.coe_injective (congrArg Prod.snd hi))

private theorem encode_exists {m : ℕ} {D : Set Site} {r : Fin m → Site} (p : Fin m → Shape)
    (hf : ∀ i, (p i).1.Finite ∧ (p i).2.Finite) (hr : ∀ i, r i ∈ (p i).1)
    (hD : ∀ i, (p i).1 ⊆ D) (hd : Pairwise (fun i j => Disjoint (p i).1 (p j).1)) :
    ∃ q : Admissible D r, decode q = p := by
  let q (i : Fin m) : FiniteShape := ((hf i).1.toFinset, (hf i).2.toFinset)
  have hq (i : Fin m) : ((q i).1 : Set Site) = (p i).1 := (hf i).1.coe_toFinset
  refine ⟨⟨q, fun i => Finset.mem_coe.mp ((hq i).symm ▸ hr i),
    fun i => (hq i).symm ▸ hD i,
    fun i j hij => ?_⟩, ?_⟩
  · simpa only [hq] using hd hij
  · funext i
    exact Prod.ext (hq i) (hf i).2.coe_toFinset

private theorem lintegral_shape_fibers {Ω X I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} {s : Set Ω} (g : Ω → X) (p : I → X) (hp : Function.Injective p)
    (hm : ∀ i, MeasurableSet {ω | g ω = p i})
    (hs : s =ᵐ[μ] ⋃ i, {ω | g ω = p i}) (f : X → ℝ≥0∞) :
    (∫⁻ ω in s, f (g ω) ∂μ) = ∑' i, f (p i) * μ {ω | g ω = p i} := by
  have hdisj : Pairwise (fun i j => Disjoint {ω | g ω = p i} {ω | g ω = p j}) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (hp (hi.symm.trans hj))
  rw [Measure.restrict_congr_set hs, lintegral_iUnion hm hdisj]
  refine tsum_congr fun i => ?_
  rw [setLIntegral_congr_fun (hm i) (g := fun _ => f (p i)) (fun ω h => congrArg f h)]
  exact setLIntegral_const _ _

private theorem finite_exposedShape (ω : Config) (hω : ∀ x, (cluster ω x).Finite)
    (S : Set Site) (x : Site) :
    (exposedShape S ω x).1.Finite ∧ (exposedShape S ω x).2.Finite := by
  have hA : (exposedShape S ω x).1.Finite := by
    by_cases hx : x ∈ S
    · rw [exposedShape_fst_of_mem hx]
      exact (hω x).subset (cluster_mono (Auxiliary839.cut_le S ω) x)
    · simp [exposedShape, domainCluster, hx]
  exact ⟨hA, finite_exposedShape_bonds hA⟩

private theorem killed_support {L m : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (D : Set Site) (r : Fin m → Site) :
    {ω | ∀ i, (killedShape D r ω i).1.Nonempty} =ᵐ[Measure.pi (fun _ : Fin m =>
      percolationMeasure L β)] ⋃ p : Admissible D r, {ω | killedShape D r ω = decode p} := by
  have hfin : ∀ᵐ ω ∂Measure.pi (fun _ : Fin m => percolationMeasure L β),
      ∀ i, ∀ x, (cluster (ω i) x).Finite :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin m => percolationMeasure L β) (i := i)).eventually
      (Auxiliary45.ae_all_clusters_finite hβ)
  filter_upwards [hfin] with ω hω
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := encode_exists (killedShape D r ω)
      (fun i => finite_exposedShape (ω i) (hω i) _ (r i))
      (fun i => exposedShape_nonempty (hs i))
      (fun i => (exposedShape_subset _ _).trans (fold_delete_subset _ r ω _))
      (killedShape_disjoint D r ω)
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, hp⟩ i
    rw [hp]
    exact ⟨r i, p.2.1 i⟩

private theorem joint_support {L m : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (D : Set Site) (r : Fin m → Site)
    (hr : ∀ i, r i ∈ D) :
    {ω | Function.Injective fun i => (exposedShape D ω (r i)).1}
      =ᵐ[percolationMeasure L β] ⋃ p : Admissible D r,
        {ω | (fun i => exposedShape D ω (r i)) = decode p} := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hd => ?_, ?_⟩
  · have hdisj : Pairwise (fun i j => Disjoint (exposedShape D ω (r i)).1
        (exposedShape D ω (r j)).1) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun _ hi hj => hij (hd ?_)
      change (exposedShape D ω (r i)).1 = (exposedShape D ω (r j)).1
      rw [exposedShape_fst_of_mem (hr i)] at hi ⊢
      rw [exposedShape_fst_of_mem (hr j)] at hj ⊢
      exact (cluster_eq_of_mem hi).symm.trans (cluster_eq_of_mem hj)
    obtain ⟨p, hp⟩ := encode_exists (fun i => exposedShape D ω (r i))
      (fun i => finite_exposedShape ω hω D (r i))
      (fun i => by
        rw [exposedShape_fst_of_mem (hr i)]
        exact mem_cluster_self _ _)
      (fun i => exposedShape_subset _ _) hdisj
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, hp⟩ i j heq
    have hp' (k : Fin m) : (exposedShape D ω (r k)).1 = ((p.1 k).1 : Set Site) :=
      congrArg Prod.fst (congrFun hp k)
    change (exposedShape D ω (r i)).1 = (exposedShape D ω (r j)).1 at heq
    rw [hp' i, hp' j] at heq
    by_contra hne
    have hi : r i ∈ ((p.1 i).1 : Set Site) := p.2.1 i
    exact Set.disjoint_left.mp (p.2.2.2 hne) hi (heq ▸ hi)

private theorem shape_fiber_mass {L m : ℕ} {β : ℝ≥0}
    {D : Set Site} {r : Fin m → Site} (p : Admissible D r) :
    (Measure.pi (fun _ : Fin m => percolationMeasure L β)) {ω | killedShape D r ω = decode p} =
      percolationMeasure L β {ω | (fun i => exposedShape D ω (r i)) = decode p} := by
  rw [killedShape_fiber, Measure.pi_pi]
  have hJ : {ω | (fun i => exposedShape D ω (r i)) = decode p} =
      jointFiber (List.finRange m) D r (decode p) := by
    ext ω
    simp [jointFiber, funext_iff]
  rw [hJ]
  let g (i : Fin m) := percolationMeasure L β
    {ω | exposedShape (remaining (List.finRange m) D (decode p) i.val) ω (r i) = decode p i}
  change (∏ i, g i) = percolationMeasure L β (jointFiber (List.finRange m) D r (decode p))
  have h : percolationMeasure L β (jointFiber (List.finRange m) D r (decode p)) =
      ∏ k : Fin (List.finRange m).length, g (Fin.cast List.length_finRange k) := by
    have hmass := jointFiber_mass L β (List.finRange m) (List.nodup_finRange m) D r
      (fun i => (p.1 i).1) (fun i => (p.1 i).2)
      (fun i _ => p.2.1 i) (fun i _ => p.2.2.1 i) p.2.2.2
    have hp : decode p = fun i => (((p.1 i).1 : Set Site), ((p.1 i).2 : Set Bond)) := rfl
    simpa only [finRange_get, g, hp, Fin.val_cast] using hmass
  rw [h]
  exact (Fin.prod_congr' g List.length_finRange).symm

private theorem exposure_integrals {L m : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (D : Set Site) (r : Fin m → Site)
    (hr : ∀ i, r i ∈ D) (f : (Fin m → Shape) → ℝ≥0∞) :
    (∫⁻ ω in {ω | ∀ i, (killedShape D r ω i).1.Nonempty},
      f (killedShape D r ω) ∂Measure.pi (fun _ : Fin m => percolationMeasure L β)) =
    ∫⁻ ω in {ω | Function.Injective fun i => (exposedShape D ω (r i)).1},
      f (fun i => exposedShape D ω (r i)) ∂percolationMeasure L β := by
  have hM₁ (p : Admissible D r) : MeasurableSet {ω | killedShape D r ω = decode p} := by
    rw [killedShape_fiber]
    exact MeasurableSet.univ_pi fun _ => measurable_shape_fiber _ _ _
  have hM₂ (p : Admissible D r) :
      MeasurableSet {ω | (fun i => exposedShape D ω (r i)) = decode p} := by
    exact (measurable_pi_iff.mpr (fun i => measurable_exposedShape D (r i)))
      (measurableSet_singleton (decode p))
  rw [lintegral_shape_fibers (killedShape D r) decode decode_injective hM₁ (killed_support hβ D r) f,
    lintegral_shape_fibers (fun ω i => exposedShape D ω (r i)) decode decode_injective hM₂
      (joint_support hβ D r hr) f]
  exact tsum_congr fun p => congrArg (f (decode p) * ·) (shape_fiber_mass p)

-- The product-measure argument proves the marked exterior factorization directly.
set_option linter.unusedVariables false in
/-- Equality with the distinct-cluster sublaw is on survival of all roots. A killed root records the
empty shape, including its empty edge set. -/
theorem sequential_cluster_exposure_coupling_of_inputs
    (h_prescribed_clusters_probability_in_volume :
      ∀ (L : ℕ) (β : ℝ≥0)
        (D : Finset (Fin 6 → ℤ)) (m : ℕ) (A : Fin m → Finset (Fin 6 → ℤ))
        (r : Fin m → Fin 6 → ℤ) (σ : Fin m → Bond → Bool)
        (hr : ∀ j, r j ∈ A j) (hD : ∀ j, A j ⊆ D)
        (hd : Pairwise (fun i j => Disjoint (A i) (A j))),
        let inside := fun (S : Finset (Fin 6 → ℤ)) (e : Bond) => ∀ x ∈ e.1, x ∈ S
        let restrict := fun S (ω : Bond → Bool) e => if inside S e then ω e else false
        let prescribed := fun j => {ω : Bond → Bool | ∀ e, inside (A j) e → ω e = σ j e}
        let μ := percolationMeasure L β
        let U := Finset.univ.biUnion A
        (∀ j, cluster (restrict (A j) (σ j)) (r j) = (A j : Set (Fin 6 → ℤ))) →
          μ {ω | ∀ j, cluster (restrict D ω) (r j) = (A j : Set (Fin 6 → ℤ)) ∧ ω ∈ prescribed j} =
            (∏ j, μ (prescribed j)) * ENNReal.ofReal (Real.exp (-(β : ℝ) *
              ((∑ j, ∑ k ∈ Finset.Ioi j, (mergeRate L (A j) (A k)).toReal) +
                (mergeRate L U (D \ U)).toReal))))
    (h_cluster_conditioning_indep :
      ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
        percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ i, r i ∈ D) :
    let μ := percolationMeasure L β
    let shape := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (i : Fin m) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ S then ω e else false
      let A := {x | r i ∈ S ∧ x ∈ cluster σ (r i)}
      (A, {e : Bond | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})
    let killed := fun (ω : Fin m → Bond → Bool) (i : Fin m) =>
      let available := ((List.finRange m).take i.val).foldl
        (fun S j => S \ (shape S (ω j) j).1) D
      shape available (ω i) i
    let joint := fun (ω : Bond → Bool) i => shape D ω i
    let indep := Measure.pi (fun _ : Fin m => μ)
    (∀ ω i, killed ω i ≤ shape D (ω i) i) ∧
    (∀ f : (Fin m → Set (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞, Measurable f →
      (∫⁻ ω in {ω | ∀ i, (killed ω i).1.Nonempty}, f (killed ω) ∂indep) =
        ∫⁻ ω in {ω | Function.Injective fun i => (joint ω i).1}, f (joint ω) ∂μ) := by
  intro μ shape killed joint indep
  have hshape : shape = fun S ω i => exposedShape S ω (r i) := by
    funext S ω i
    let A : Set Site := {x | r i ∈ S ∧ x ∈ cluster (cut S ω) (r i)}
    change (A, {e | cut S ω e = true ∧ ∀ z ∈ e.1, z ∈ A}) = exposedShape S ω (r i)
    have hA : A = domainCluster S ω (r i) := by
      change A = (if r i ∈ S then cluster (cut S ω) (r i) else ∅)
      by_cases h : r i ∈ S <;> simp [A, h]
    rw [hA]
    rfl
  dsimp only [killed, joint, indep, μ]
  rw [hshape]
  exact ⟨fun ω i => exposedShape_mono (fold_delete_subset _ r ω D) (ω i) (r i),
    fun f _ => exposure_integrals hβ D r hr f⟩

end Z6

end
