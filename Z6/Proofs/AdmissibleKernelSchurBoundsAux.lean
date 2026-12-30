module

public import Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.AlternatingClusterKernel
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.PivotalShortStretchBoundAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Proofs.MixedContactMassIncrementAux

/-! # Fixed-endpoint admissible path bounds -/

@[expose] public section

open Classical MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary153

open Auxiliary77 (Site Shape)
open Auxiliary93 (shapeProb closedFactor)
open Auxiliary57 (boundaryHit)

abbrev Config := Bond → Bool
abbrev Sample := Config × Config

abbrev live (D : Shape → ℝ) (q : ℝ) (S : Finset Site) (ω : Config) (B : Shape) :=
  (B.1 : Set Site) ∈ clustersOff S ω ∧ D B ≤ q

abbrev edge (D : Shape → ℝ) (q : ℝ) (S : Finset Site) (p : Sample) (B E : Shape) :=
  live D q S p.1 B ∧ live D q S p.1 E ∧ boundaryHit B.1 p.2 E.1

abbrev good (D : Shape → ℝ) (q : ℝ) (S : Finset Site)
    (P : Shape → Prop) (u v : Site) (p : Sample) :=
  ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live D q S p.1 B ∧ live D q S p.1 E ∧
    P E ∧ Relation.ReflTransGen (edge D q S p) B E
private theorem boundaryHit_symm (ω : Config) (B E : Shape) :
    boundaryHit B.1 ω E.1 → boundaryHit E.1 ω B.1 := by
  rintro ⟨x, hx, y, hy, hxy, he⟩
  refine ⟨y, hy, x, hx, hxy.symm, ?_⟩
  rwa [show (⟨s(y,x), Sym2.mk_isDiag_iff.not.mpr hxy.symm⟩ : Bond) =
    ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ from Subtype.ext (Sym2.eq_swap (a := y) (b := x))]
private theorem disjoint_of_live (S : Finset Site) (ω : Config) {B E : Shape}
    (hB : (B.1 : Set Site) ∈ clustersOff S ω)
    (hE : (E.1 : Set Site) ∈ clustersOff S ω) (hBE : B ≠ E) :
    Disjoint B.1 E.1 := by
  obtain ⟨x, _, hx⟩ := hB
  obtain ⟨y, _, hy⟩ := hE
  refine Finset.disjoint_left.mpr fun z hzB hzE => hBE (Subtype.ext (Finset.coe_injective ?_))
  have hzB' : z ∈ (B.1 : Set Site) := hzB
  have hzE' : z ∈ (E.1 : Set Site) := hzE
  exact hx.trans ((cluster_eq_of_mem (hx ▸ hzB')).symm.trans
    ((cluster_eq_of_mem (hy ▸ hzE')).trans hy.symm))

/-- A connection has a vertex-simple path of earlier clusters. -/
private theorem simple_path (D : Shape → ℝ) (q : ℝ) (S : Finset Site) (p : Sample)
    {B E : Shape} (hB : live D q S p.1 B)
    (h : Relation.ReflTransGen (edge D q S p) B E) :
    ∃ bs : List Shape, bs.head? = some B ∧ bs.getLast? = some E ∧
      (∀ C ∈ bs, live D q S p.1 C) ∧
      bs.Pairwise (fun C F => Disjoint C.1 F.1) ∧
      bs.IsChain (fun C F => boundaryHit C.1 p.2 F.1) := by
  let G : SimpleGraph Shape := {
    Adj := fun C F => C ≠ F ∧ edge D q S p C F
    symm := ⟨fun C F h => ⟨h.1.symm, h.2.2.1, h.2.1, boundaryHit_symm _ _ _ h.2.2.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hreach : Relation.ReflTransGen G.Adj B E := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail C F _ hCF ih =>
      by_cases hne : C = F
      · simpa only [← hne] using ih
      · exact ih.tail ⟨hne, hCF⟩
  obtain ⟨w, hw⟩ := ((G.reachable_iff_reflTransGen B E).2 hreach).exists_isPath
  have hh : w.support.head? = some B := by rw [← w.cons_tail_support]; rfl
  have hl : w.support.getLast? = some E := by
    rw [List.getLast?_eq_getLast_of_ne_nil w.support_ne_nil, w.getLast_support]
  have chain := w.isChain_adj_support
  have hls : ∀ C ∈ w.support, live D q S p.1 C := by
    have all_live (l : List Shape) (hc : l.IsChain G.Adj)
        (hh : ∀ X, l.head? = some X → live D q S p.1 X) :
        ∀ X ∈ l, live D q S p.1 X := by
      induction l with
      | nil => simp
      | cons x l ih =>
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hmem
        · exact hh _ rfl
        · apply ih (List.isChain_cons.mp hc).2 _ X hmem
          intro Y hY
          exact ((List.isChain_cons.mp hc).1 _ (by simp [hY])).2.2.1
    exact all_live _ chain (fun X hX => Option.some.inj (hh.symm.trans hX) ▸ hB)
  refine ⟨w.support, hh, hl, hls, ?_, chain.imp fun _ _ h => h.2.2.2⟩
  exact hw.support_nodup.imp_of_mem (fun hC hF hne =>
    disjoint_of_live S p.1 (hls _ hC).1 (hls _ hF).1 hne)

private abbrev atom (S : Finset Site) (B : Shape) : Set Config :=
  {ω | (B.1 : Set Site) ∈ clustersOff S ω}

private def exposed : Finset Site → List Shape → Set Config
  | _, [] => univ
  | S, B :: bs => atom S B ∩ exposed (S ∪ B.1) bs
private theorem measurable_exposed (S : Finset Site) (bs : List Shape) :
    MeasurableSet (exposed S bs) := by
  induction bs generalizing S with
  | nil => exact MeasurableSet.univ
  | cons B bs ih => exact (Auxiliary45.measurableSet_mem_clustersOff S B.1).inter (ih _)

private abbrev touches (S : Finset Site) : Set Bond := {e | ∃ x ∈ S, x ∈ e.1}

private theorem cluster_agree {ω η : Config} {u : Site} {B : Finset Site}
    (hω : cluster ω u = (B : Set Site))
    (h : ∀ e ∈ touches B, ω e = η e) : cluster η u = (B : Set Site) := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxB
    obtain ⟨a, ha, b, hb, hab, hopen⟩ := Auxiliary218.exists_exit
      (hω ▸ mem_cluster_self ω u) hx hxB
    let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hab⟩
    exact hb (hω ▸ Auxiliary218.mem_cluster_of_bond e rfl (hω.symm ▸ ha)
      ((h e ⟨a, ha, Sym2.mem_mk_left _ _⟩).trans hopen))
  · rw [← hω]
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b ha hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩
      exact Auxiliary218.mem_cluster_of_bond e rfl ih
        ((h e ⟨a, Finset.mem_coe.mp (hω ▸ ha), Sym2.mem_mk_left _ _⟩).symm.trans hopen)
private theorem atom_congr (S B : Finset Site) (hB : B.Nonempty) (ω η : Config)
    (h : ∀ e ∈ touches B, ω e = η e) :
    (B : Set Site) ∈ clustersOff S ω ↔ (B : Set Site) ∈ clustersOff S η := by
  obtain ⟨x, hx⟩ := hB
  rw [Auxiliary93.mem_shape_event hx, Auxiliary93.mem_shape_event hx]
  by_cases hxS : x ∈ S
  · rw [clusterOff_of_mem hxS, clusterOff_of_mem hxS]
  simp only [clusterOff_of_notMem hxS]
  have he : ∀ e ∈ touches B, closeAt S ω e = closeAt S η e := by
    intro e he
    simp only [closeAt]
    split_ifs
    · rfl
    · exact h e he
  exact ⟨fun hω => cluster_agree hω he, fun hη => cluster_agree hη (fun e he' => (he e he').symm)⟩
private theorem exposed_congr {S B : Finset Site} (hBS : B ⊆ S)
    (bs : List Shape) (ω η : Config) (h : ∀ e ∈ (touches B)ᶜ, ω e = η e) :
    ω ∈ exposed S bs ↔ η ∈ exposed S bs := by
  have hs (T : Finset Site) (hBT : B ⊆ T) : closeAt T ω = closeAt T η := by
    funext e
    simp only [closeAt]
    split_ifs with he
    · rfl
    · exact h e (fun ⟨x, hx, hxe⟩ => he ⟨x, hBT hx, hxe⟩)
  induction bs generalizing S with
  | nil => rfl
  | cons C bs ih =>
    simp only [exposed, mem_inter_iff, atom, mem_ofPred_eq,
      show clustersOff S ω = clustersOff S η by simp only [clustersOff, hs S hBS],
      ih (hBS.trans Finset.subset_union_left)]

private noncomputable def probTrace (L : ℕ) (b : ℝ≥0) : Finset Site → List Shape → ℝ≥0∞
  | _, [] => 1
  | S, B :: bs => shapeProb L b S B.1 * probTrace L b (S ∪ B.1) bs
private theorem measure_exposed (L : ℕ) (b : ℝ≥0) (S : Finset Site) (bs : List Shape) :
    percolationMeasure L b (exposed S bs) = probTrace L b S bs := by
  induction bs generalizing S with
  | nil => simp [exposed, probTrace]
  | cons B bs ih =>
    rw [exposed, probTrace, ← ih]
    exact Auxiliary218.indep_percolation L b disjoint_compl_right
      (Auxiliary45.measurableSet_mem_clustersOff S B.1) (measurable_exposed _ _)
      (atom_congr S B.1 B.2)
      (exposed_congr (B := B.1) Finset.subset_union_right bs)
private theorem off_union {S : Finset Site} {ω : Config} {B E : Shape}
    (hE : (E.1 : Set Site) ∈ clustersOff S ω) (hBE : Disjoint B.1 E.1) :
    (E.1 : Set Site) ∈ clustersOff (S ∪ B.1) ω := by
  obtain ⟨u, hu, hEu⟩ := hE
  have huE : u ∈ E.1 := Finset.mem_coe.mp (hEu ▸ mem_cluster_self _ _)
  have huB : u ∉ B.1 := fun hb => Finset.disjoint_left.mp hBE hb huE
  refine ⟨u, by simp [hu, huB], hEu.trans ?_⟩
  symm
  exact Auxiliary108.cluster_union_of_disjoint fun x hx hb =>
    Finset.disjoint_left.mp hBE hb (Finset.mem_coe.mp (hEu.symm ▸ hx))
private theorem mem_exposed (S : Finset Site) (ω : Config) (bs : List Shape)
    (hd : bs.Pairwise (fun B E => Disjoint B.1 E.1))
    (hl : ∀ B ∈ bs, (B.1 : Set Site) ∈ clustersOff S ω) : ω ∈ exposed S bs := by
  induction bs generalizing S with
  | nil => trivial
  | cons B bs ih =>
    obtain ⟨hB, hrs⟩ := List.pairwise_cons.mp hd
    have hlB := hl B (List.mem_cons_self ..)
    exact ⟨hlB, ih _ hrs (fun E hE => off_union (hl E (List.mem_cons_of_mem _ hE)) (hB E hE))⟩

private def links (bs : List Shape) : Set Config :=
  {ω | bs.IsChain (fun B E => boundaryHit B.1 ω E.1)}

private theorem links_cons (B E : Shape) (bs : List Shape) :
    links (B :: E :: bs) = {ω | boundaryHit B.1 ω E.1} ∩ links (E :: bs) := by
  ext ω
  exact List.isChain_cons_cons

private noncomputable def cost (L : ℕ) (δ : ℝ≥0) : List Shape → ℝ≥0∞
  | [] => 1
  | [_] => 1
  | B :: E :: bs => ((δ : ℝ≥0∞) * mergeRate L B.1 E.1) * cost L δ (E :: bs)
private theorem hit_congr {B E : Shape} (ω η : Config)
    (h : ∀ x ∈ B.1, ∀ y ∈ E.1, ∀ hxy : x ≠ y,
      ω ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = η ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩) :
    boundaryHit B.1 ω E.1 ↔ boundaryHit B.1 η E.1 := by
  constructor <;> rintro ⟨x, hx, y, hy, hxy, hopen⟩
  · exact ⟨x, hx, y, hy, hxy, (h x hx y hy hxy).symm.trans hopen⟩
  · exact ⟨x, hx, y, hy, hxy, (h x hx y hy hxy).trans hopen⟩

private theorem links_congr (B : Shape) (bs : List Shape)
    (hd : ∀ E ∈ bs, Disjoint B.1 E.1) (ω η : Config)
    (h : ∀ e ∈ (touches B.1)ᶜ, ω e = η e) : ω ∈ links bs ↔ η ∈ links bs := by
  induction bs with
  | nil => simp [links]
  | cons E bs ih =>
    cases bs with
    | nil => simp [links]
    | cons F bs =>
      have he : boundaryHit E.1 ω F.1 ↔ boundaryHit E.1 η F.1 := hit_congr ω η (by
        intro x hx y hy hxy
        apply h
        rintro ⟨z, hz, hze⟩
        rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact Finset.disjoint_left.mp (hd E (List.mem_cons_self ..)) hz hx
        · exact Finset.disjoint_left.mp (hd F (by simp)) hz hy)
      simp only [links_cons, mem_inter_iff, mem_ofPred_eq, he, ih (fun C hC => hd C (List.mem_cons_of_mem _ hC))]

private theorem links_data (L : ℕ) (δ : ℝ≥0) (bs : List Shape)
    (hd : bs.Pairwise (fun B E => Disjoint B.1 E.1)) :
    MeasurableSet (links bs) ∧ percolationMeasure L δ (links bs) ≤ cost L δ bs := by
  induction bs with
  | nil => simp [links, cost]
  | cons B bs ih =>
    cases bs with
    | nil => simp [links, cost]
    | cons E bs =>
      obtain ⟨hB, ht⟩ := List.pairwise_cons.mp hd
      have hBE := Finset.disjoint_coe.mpr (hB E (List.mem_cons_self ..)).symm
      have hm : MeasurableSet {ω | boundaryHit B.1 ω (E.1 : Set Site)} := by
        simpa only [compl_ofPred, not_not] using (Auxiliary57.measurableSet_no_boundaryHit B.1 E.1 hBE).compl
      rw [links_cons, cost]
      refine ⟨hm.inter (ih ht).1, ?_⟩
      rw [Auxiliary218.indep_percolation L δ (S := touches B.1) disjoint_compl_right hm (ih ht).1
        (fun ω η h => hit_congr ω η fun x hx y _ _ => h _ ⟨x, hx, Sym2.mem_mk_left x y⟩)
        (links_congr B (E :: bs) hB), Auxiliary57.measure_boundaryHit L δ B.1 E.1 hBE]
      exact mul_le_mul' (Auxiliary57.hit_le_rate L δ B.1 E.1) (ih ht).2

private def last (B : Shape) (bs : List Shape) : Shape := (B :: bs).getLast (by simp)
private theorem last_mem (B : Shape) (bs : List Shape) : last B bs ∈ B :: bs :=
  List.getLast_mem _

noncomputable abbrev J (L : ℕ) (X : Shape) (u : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (attachWeight L X.1 u)

noncomputable abbrev W (L : ℕ) (X Y : Shape) : ℝ≥0∞ := mergeRate L X.1 Y.1

noncomputable def contact (L : ℕ) (b t : ℝ≥0) (D : Shape → ℝ) (q : ℝ)
    (P : Shape → Prop) (X Y : Shape) : ℝ≥0∞ :=
  ∑' u : Site, ∑' v : Site, J L X u *
    ((percolationMeasure L b).prod (percolationMeasure L (t - b)))
      {p | good D q (X.1 ∪ Y.1) P u v p} * J L Y v
private theorem prob_good_le (L : ℕ) (b t : ℝ≥0) (D : Shape → ℝ) (q : ℝ)
    (S : Finset Site) (P : Shape → Prop) (u v : Site) :
    ((percolationMeasure L b).prod (percolationMeasure L (t - b)))
      {p | good D q S P u v p} ≤
      ∑' B : Shape, ∑' bs : List Shape,
        if (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) ∧ u ∈ B.1 ∧ v ∈ (last B bs).1 then
          probTrace L b S (B :: bs) * cost L (t - b) (B :: bs) else 0 := by
  let ev (B : Shape) (bs : List Shape) : Set Sample :=
    if (B :: bs).Pairwise (fun E F => Disjoint E.1 F.1) ∧
        (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) ∧ u ∈ B.1 ∧ v ∈ (last B bs).1 then
      exposed S (B :: bs) ×ˢ links (B :: bs) else ∅
  have hsub : {p | good D q S P u v p} ⊆ ⋃ B, ⋃ bs, ev B bs := by
    rintro p ⟨B, E, hu, hv, hB, _, hPE, hpath⟩
    obtain ⟨l, hh, hl, hls, hd, hc⟩ := simple_path D q S p hB hpath
    cases l with
    | nil => simp at hh
    | cons F bs =>
      have hFB : F = B := Option.some.inj hh
      subst F
      have he : last B bs = E := by
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hl
        exact Option.some.inj hl
      refine mem_iUnion₂.mpr ⟨B, bs, ?_⟩
      dsimp only [ev]
      rw [ite_eq_left ⟨hd, fun T hT => (hls T hT).2, he ▸ hPE, hu, he ▸ hv⟩]
      exact ⟨mem_exposed S p.1 _ hd (fun T hT => (hls T hT).1), hc⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine tsum_le_tsum fun B => (measure_iUnion_le _).trans (tsum_le_tsum fun bs => ?_)
  dsimp only [ev]
  split_ifs with h h'
  · rw [Measure.prod_prod, measure_exposed]
    exact mul_le_mul_right (links_data L (t - b) _ h.1).2 _
  · exact False.elim (h' h.2)
  · simp
  · simp
private theorem contact_le_traces (L : ℕ) (b t : ℝ≥0) (D : Shape → ℝ) (q : ℝ)
    (P : Shape → Prop) (X Y : Shape) :
    contact L b t D q P X Y ≤
      ∑' B : Shape, ∑' bs : List Shape,
        if (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) then
          probTrace L b (X.1 ∪ Y.1) (B :: bs) * cost L (t - b) (B :: bs) *
            W L X B * W L Y (last B bs) else 0 := by
  let a (B : Shape) (bs : List Shape) (u v : Site) :=
    (J L X u * (if (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) ∧
        u ∈ B.1 ∧ v ∈ (last B bs).1 then
      probTrace L b (X.1 ∪ Y.1) (B :: bs) * cost L (t - b) (B :: bs) else 0)) * J L Y v
  calc
    _ ≤ ∑' u : Site, ∑' v : Site, ∑' B : Shape, ∑' bs : List Shape, a B bs u v := by
      apply tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
      simp only [a, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact mul_le_mul_left (mul_le_mul_right (prob_good_le L b t D q _ P u v) _) _
    _ = ∑' B : Shape, ∑' bs : List Shape, ∑' u : Site, ∑' v : Site, a B bs u v := by
      calc
        _ = ∑' p : Site × Site, ∑' q : Shape × List Shape, a q.1 q.2 p.1 p.2 := by
          rw [tsum_prod (f := fun u v => ∑' q : Shape × List Shape, a q.1 q.2 u v)]
          exact tsum_congr fun u => tsum_congr fun v => tsum_prod.symm
        _ = _ := by
          rw [tsum_comm, tsum_prod (f := fun B bs => ∑' p : Site × Site, a B bs p.1 p.2)]
          exact tsum_congr fun B => tsum_congr fun bs => tsum_prod
    _ = _ := by
      refine tsum_congr fun B => tsum_congr fun bs => ?_
      by_cases h : (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs)
      · rw [ite_eq_left h]
        let F := probTrace L b (X.1 ∪ Y.1) (B :: bs) * cost L (t - b) (B :: bs)
        have ha (u v : Site) : a B bs u v = F *
            ((B.1 : Set Site).indicator (J L X) u) *
            (((last B bs).1 : Set Site).indicator (J L Y) v) := by
          have hh : ((∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) ∧
              u ∈ B.1 ∧ v ∈ (last B bs).1) ↔ u ∈ B.1 ∧ v ∈ (last B bs).1 :=
            ⟨fun hh => hh.2.2, fun hh => ⟨h.1, h.2, hh⟩⟩
          simp only [a, hh, Set.indicator_apply, Finset.mem_coe]
          by_cases hu : u ∈ B.1 <;> by_cases hv : v ∈ (last B bs).1 <;>
            simp [hu, hv, F, mul_left_comm, mul_comm]
        simp_rw [ha, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← tsum_subtype,
          W, Auxiliary49.mergeRate_finite_left]
        rw [ENNReal.tsum_mul_left, ← tsum_subtype]
      · have hh (u v : Site) : ¬ ((∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) ∧
            u ∈ B.1 ∧ v ∈ (last B bs).1) := fun hh => h ⟨hh.1, hh.2.1⟩
        simp only [a, ite_eq_right h, ite_eq_right (hh _ _), mul_zero, zero_mul, tsum_zero]

theorem contact_reverse_le (L : ℕ) (b t : ℝ≥0) (D : Shape → ℝ) (q : ℝ)
    (P : Shape → Prop) (X Y : Shape) :
    contact L b t D q P X Y ≤ contact L b t D q (fun _ => True) Y X := by
  unfold contact
  rw [tsum_comm (f := fun v u => J L Y v *
    ((percolationMeasure L b).prod (percolationMeasure L (t - b)))
      {p | good D q (Y.1 ∪ X.1) (fun _ => True) v u p} * J L X u)]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  rw [Finset.union_comm X.1 Y.1]
  have hcmp : ((percolationMeasure L b).prod (percolationMeasure L (t - b)))
      {p | good D q (Y.1 ∪ X.1) P u v p} ≤
      ((percolationMeasure L b).prod (percolationMeasure L (t - b)))
      {p | good D q (Y.1 ∪ X.1) (fun _ => True) v u p} := by
    apply measure_mono
    rintro p ⟨B, E, hB, hE, hlB, hlE, hP, hpath⟩
    refine ⟨E, B, hE, hB, hlE, hlB, trivial, ?_⟩
    clear hE hlE hP
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact ih.head ⟨he.2.1, he.1, boundaryHit_symm _ _ _ he.2.2⟩
  convert mul_le_mul_left (mul_le_mul_right hcmp (J L X u)) (J L Y v) using 1; ac_rfl
private theorem closed_le_one (L : ℕ) (b : ℝ≥0) (A : Finset Site) (B : Set Site) :
    closedFactor L b A B ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.coe_nonneg) ENNReal.toReal_nonneg))
private theorem delete_factor {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0)
    {B U V : Finset Site} (h : Disjoint B (U ∪ V)) :
    closedFactor L b B V * shapeProb L b (U ∪ V) B =
      closedFactor L b B ((U : Set Site) ∩ V) * shapeProb L b U B := by
  have hu := Auxiliary93.shapeProb_delete hL b
    (Finset.disjoint_union_right.mp h).1
  have huv := Auxiliary93.shapeProb_delete hL b h
  change shapeProb L b ∅ B = closedFactor L b B U * shapeProb L b U B at hu
  change shapeProb L b ∅ B = closedFactor L b B (U ∪ V : Finset Site) *
    shapeProb L b (U ∪ V) B at huv
  have hpos : closedFactor L b B U ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  apply (ENNReal.mul_left_inj hpos ENNReal.ofReal_ne_top).mp
  calc
    _ = (closedFactor L b B U * closedFactor L b B V) * shapeProb L b (U ∪ V) B := by ac_rfl
    _ = closedFactor L b B ((U : Set Site) ∩ V) * shapeProb L b ∅ B := by
      rw [Auxiliary93.closedFactor_union_inter hL, ← Finset.coe_union, huv]
      ac_rfl
    _ = _ := by rw [hu]; ac_rfl

/-- Exchange one earlier exposure against the opposite endpoint at the later parameter. -/
private theorem move_endpoint {L : ℕ} (hL : 1 ≤ L) {b t : ℝ≥0} (hbt : b ≤ t)
    (H X : Finset Site) (B Y : Shape) :
    shapeProb L b ((X ∪ H) ∪ Y.1) B.1 * shapeProb L t H Y.1 ≤
      shapeProb L b (X ∪ H) B.1 * shapeProb L t (H ∪ B.1) Y.1 *
        closedFactor L (t - b) B.1 Y.1 := by
  by_cases hB : Disjoint B.1 ((X ∪ H) ∪ Y.1)
  · by_cases hY : Disjoint Y.1 H
    · have hBY := (Finset.disjoint_union_right.mp hB).2
      have ht := delete_factor hL t (Finset.disjoint_union_right.mpr ⟨hY, hBY.symm⟩)
      have hhB := ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hB).1).2).symm
      rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.mp hhB, Finset.coe_empty] at ht
      have hzero : mergeRate L Y.1 (∅ : Set Site) = 0 := by simp [mergeRate]
      have h0 : closedFactor L t Y.1 ∅ = 1 := by simp [closedFactor, hzero]
      rw [h0, one_mul] at ht
      have hc : closedFactor L t Y.1 B.1 =
          closedFactor L b B.1 Y.1 * closedFactor L (t - b) B.1 Y.1 := by
        rw [closedFactor, Auxiliary45.mergeRate_symm L (Y.1 : Set Site) B.1]
        simp only [closedFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_sub hbt]
        congr 2
        ring
      have hb := delete_factor hL b hB
      have hle : closedFactor L b B.1 Y.1 * shapeProb L b ((X ∪ H) ∪ Y.1) B.1 ≤
          shapeProb L b (X ∪ H) B.1 :=
        hb.trans_le (mul_le_of_le_one_left' (closed_le_one ..))
      rw [← ht, hc]
      calc
        _ = (closedFactor L b B.1 Y.1 * shapeProb L b ((X ∪ H) ∪ Y.1) B.1) *
            (shapeProb L t (H ∪ B.1) Y.1 * closedFactor L (t - b) B.1 Y.1) := by ac_rfl
        _ ≤ shapeProb L b (X ∪ H) B.1 *
            (shapeProb L t (H ∪ B.1) Y.1 * closedFactor L (t - b) B.1 Y.1) :=
          mul_le_mul_left hle _
        _ = _ := by ac_rfl
    · rw [Auxiliary93.shapeProb_eq_zero hY, mul_zero]
      exact bot_le
  · rw [Auxiliary93.shapeProb_eq_zero hB, zero_mul]
    exact bot_le

private def deletion (H : Finset Site) (bs : List Shape) : Finset Site :=
  bs.foldl (fun R B => R ∪ B.1) H
private theorem last_subset_deletion (H : Finset Site) (B : Shape) (bs : List Shape) :
    (last B bs).1 ⊆ deletion H (B :: bs) := by
  induction bs generalizing H B with
  | nil => exact Finset.subset_union_right
  | cons E bs ih => exact ih (H ∪ B.1) E
private theorem transfer {L : ℕ} (hL : 1 ≤ L) {b t : ℝ≥0} (hbt : b ≤ t)
    (H X : Finset Site) (B Y : Shape) (bs : List Shape) :
    probTrace L b ((X ∪ H) ∪ Y.1) (B :: bs) * shapeProb L t H Y.1 ≤
      probTrace L b (X ∪ H) (B :: bs) * shapeProb L t (deletion H (B :: bs)) Y.1 *
        closedFactor L (t - b) (last B bs).1 Y.1 := by
  induction bs generalizing H B with
  | nil => simpa only [probTrace, deletion, List.foldl_cons, List.foldl_nil, last,
      List.getLast_singleton, mul_one] using move_endpoint hL hbt H X B Y
  | cons E bs ih =>
    have hm := move_endpoint hL hbt H X B Y
    let A := probTrace L b ((X ∪ (H ∪ B.1)) ∪ Y.1) (E :: bs)
    have hul : (X ∪ H ∪ Y.1) ∪ B.1 = (X ∪ (H ∪ B.1)) ∪ Y.1 := by ac_rfl
    have hur : X ∪ H ∪ B.1 = X ∪ (H ∪ B.1) := Finset.union_assoc ..
    change (shapeProb L b (X ∪ H ∪ Y.1) B.1 * probTrace L b _ (E :: bs)) * _ ≤
      (shapeProb L b (X ∪ H) B.1 * probTrace L b (X ∪ H ∪ B.1) (E :: bs)) * _ * _
    rw [hul, hur]
    calc
      _ = (shapeProb L b (X ∪ H ∪ Y.1) B.1 * shapeProb L t H Y.1) * A := by
        dsimp only [A]
        ac_rfl
      _ ≤ (shapeProb L b (X ∪ H) B.1 * shapeProb L t (H ∪ B.1) Y.1) * A :=
        mul_le_mul_left (hm.trans (mul_le_of_le_one_right' (closed_le_one ..))) _
      _ = shapeProb L b (X ∪ H) B.1 * (A * shapeProb L t (H ∪ B.1) Y.1) := by ac_rfl
      _ ≤ shapeProb L b (X ∪ H) B.1 *
          (probTrace L b (X ∪ (H ∪ B.1)) (E :: bs) *
            shapeProb L t (deletion (H ∪ B.1) (E :: bs)) Y.1 *
              closedFactor L (t - b) (last E bs).1 Y.1) :=
        mul_le_mul_right (ih (H ∪ B.1) E) _
      _ = _ := by
        simp only [deletion, List.foldl_cons, last]
        ac_rfl

theorem shape_mass_integral {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (H : Finset Site) (F : Set Site → ℝ≥0∞) :
    (∑' B : Shape, shapeProb L b H B.1 * (B.1.card * F B.1)) =
      ∫⁻ ω, ∑' B : clustersOff H ω, (B.1.encard : ℝ≥0∞) * F B.1 ∂percolationMeasure L b := by
  let G (B : Set Site) := if B.Finite then (B.encard : ℝ≥0∞) * F B else 0
  change (∑' B : ↥{B : Finset Site | B.Nonempty}, shapeProb L b H B.1 * (B.1.card * F B.1)) = _
  rw [tsum_subtype {B : Finset Site | B.Nonempty} (fun B => shapeProb L b H B * (B.card * F B))]
  simp only [Set.indicator_apply, mem_ofPred_eq]
  have h (B : Finset Site) : (if B.Nonempty then shapeProb L b H B * (B.card * F B) else 0) =
      shapeProb L b H B * (B.card * F B) := by
    split_ifs with hB
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
      simp
  simp_rw [h]
  rw [← Auxiliary93.shape_lintegral]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hfin (B : clustersOff H ω) : B.1.Finite := by
    obtain ⟨x, _, hx⟩ := B.2
    rw [hx]
    exact (hω x).subset (cluster_mono (Auxiliary227.closeAt_le H ω) x)
  have hG := Auxiliary45.tsum_clustersOff_eq_finset H ω G (fun B hB => ite_eq_right hB)
  simp only [Set.indicator_apply, G, Finset.finite_toSet, ite_true,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hG
  rw [← hG]
  exact tsum_congr fun B => ite_eq_left (hfin B)

theorem shape_mass_mono {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {S H : Finset Site} (hSH : S ⊆ H) {F : Set Site → ℝ≥0∞} (hF : Monotone F) :
    (∑' B : Shape, shapeProb L b H B.1 * (B.1.card * F B.1)) ≤
      ∑' B : Shape, shapeProb L b S B.1 * (B.1.card * F B.1) := by
  rw [shape_mass_integral hb, shape_mass_integral hb]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← Auxiliary57.tsum_exterior_cluster_partition, ← Auxiliary57.tsum_exterior_cluster_partition,
    show (∑' v : {v : Site // v ∉ H}, F (cluster (closeAt H ω) v)) =
      ∑' v, {v : Site | v ∉ H}.indicator (fun v => F (cluster (closeAt H ω) v)) v
      from tsum_subtype {v : Site | v ∉ H} (fun v => F (cluster (closeAt H ω) v)),
    show (∑' v : {v : Site // v ∉ S}, F (cluster (closeAt S ω) v)) =
      ∑' v, {v : Site | v ∉ S}.indicator (fun v => F (cluster (closeAt S ω) v)) v
      from tsum_subtype {v : Site | v ∉ S} (fun v => F (cluster (closeAt S ω) v))]
  refine tsum_le_tsum fun v => ?_
  by_cases hv : v ∉ H
  · have hvS : v ∉ S := fun h => hv (hSH h)
    simpa only [Set.indicator_of_mem (show v ∈ {v | v ∉ H} from hv),
      Set.indicator_of_mem (show v ∈ {v | v ∉ S} from hvS), ← clusterOff_of_notMem hv,
      ← clusterOff_of_notMem hvS] using hF (Auxiliary227.clusterOff_mono hSH ω v)
  · simp only [Set.indicator_of_notMem (show v ∉ {v | v ∉ H} from hv), zero_le]
theorem attach_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (X : Shape) {H : Finset Site} (hX : X.1 ⊆ H) :
    (∑' B : Shape, shapeProb L b H B.1 * (B.1.card * W L X B)) ≤ attachMoment L b X.1 1 :=
  (shape_mass_mono hb hX (Auxiliary2966.mergeRate_mono L X.1)).trans_eq (by
    rw [shape_mass_integral hb, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment])

private theorem tsum_list_cons {ι : Type*} (f : List ι → ℝ≥0∞) :
    (∑' l, f l) = f [] + ∑' a : ι, ∑' l, f (a :: l) := by
  let e : (ι × List ι) ≃ {l : List ι // l ∉ ({[]} : Finset (List ι))} :=
    ⟨fun p => ⟨p.1 :: p.2, by simp⟩,
      fun l => match l with
        | ⟨[], h⟩ => False.elim (h (Finset.mem_singleton_self _))
        | ⟨a :: l, _⟩ => (a,l),
      fun p => by cases p; rfl,
      fun ⟨l, h⟩ => by cases l with
        | nil => exact False.elim (h (Finset.mem_singleton_self _))
        | cons _ _ => rfl⟩
  rw [← sum_add_tsum_compl {[]} f, Finset.sum_singleton]
  congr 1
  change (∑' i : {l : List ι // l ∉ ({[]} : Finset (List ι))}, f i.1) = _
  rw [← e.tsum_eq (fun i => f i.1)]
  change (∑' p : ι × List ι, f (p.1 :: p.2)) = _
  exact tsum_prod (f := fun a l => f (a :: l))

private theorem peel {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (δ : ℝ≥0) (D : Shape → ℝ) (q : ℝ) (g : ℝ≥0∞)
    (hg : ∀ B, D B ≤ q → attachMoment L b B.1 1 ≤ B.1.card * g)
    (X : Shape) (S : Finset Site) (hXS : X.1 ⊆ S) (n : ℕ) :
    (∑' B : Shape, ∑' bs : List Shape, if bs.length = n ∧ ∀ E ∈ B :: bs, D E ≤ q then
      probTrace L b S (B :: bs) * cost L δ (B :: bs) * W L X B * (last B bs).1.card else 0) ≤
      attachMoment L b X.1 1 * ((δ : ℝ≥0∞) * g) ^ n := by
  induction n generalizing S X with
  | zero =>
    simp only [pow_zero, mul_one]
    refine (tsum_le_tsum fun B => ?_).trans (attach_bound hb X hXS)
    rw [tsum_eq_single ([] : List Shape) (fun l hl =>
      ite_eq_right (fun h => hl (List.length_eq_zero_iff.mp h.1)))]
    simp only [List.length_nil, true_and, last, List.getLast_singleton, probTrace, cost, mul_one]
    split_ifs
    · exact le_of_eq (by ac_rfl)
    · exact bot_le
  | succ n ih =>
    let x := (δ : ℝ≥0∞) * g
    have hh : (∑' B : Shape, (shapeProb L b S B.1 * (B.1.card * W L X B)) * x ^ (n + 1)) ≤
        attachMoment L b X.1 1 * x ^ (n + 1) := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (attach_bound hb X hXS) _
    refine (tsum_le_tsum fun B => ?_).trans hh
    · rw [tsum_list_cons]
      simp only [List.length_nil, Nat.zero_ne_add_one, false_and, ite_false, zero_add]
      by_cases hB : D B ≤ q
      · have key (E : Shape) (bs : List Shape) :
            ((E :: bs).length = n + 1 ∧ ∀ F ∈ B :: E :: bs, D F ≤ q) ↔
              bs.length = n ∧ ∀ F ∈ E :: bs, D F ≤ q := by
            simp only [List.length_cons, add_left_inj, List.forall_mem_cons, hB, true_and]
        simp only [key]
        change (∑' E : Shape, ∑' bs : List Shape, _) ≤ _
        have step (E : Shape) (bs : List Shape) :
            (if bs.length = n ∧ ∀ F ∈ E :: bs, D F ≤ q then
              (shapeProb L b S B.1 * probTrace L b (S ∪ B.1) (E :: bs)) *
              ((δ : ℝ≥0∞) * W L B E * cost L δ (E :: bs)) * W L X B * (last E bs).1.card else 0) =
            (shapeProb L b S B.1 * W L X B * (δ : ℝ≥0∞)) *
              (if bs.length = n ∧ ∀ F ∈ E :: bs, D F ≤ q then
                probTrace L b (S ∪ B.1) (E :: bs) * cost L δ (E :: bs) *
                  W L B E * (last E bs).1.card else 0) := by
          split_ifs <;> first | ac_rfl | simp
        refine (tsum_congr fun E => tsum_congr (step E)).le.trans ?_
        simp only [ENNReal.tsum_mul_left]
        calc
          _ ≤ (shapeProb L b S B.1 * W L X B * (δ : ℝ≥0∞)) *
              (attachMoment L b B.1 1 * ((δ : ℝ≥0∞) * g) ^ n) :=
            mul_le_mul_right (ih B (S ∪ B.1) Finset.subset_union_right) _
          _ ≤ (shapeProb L b S B.1 * W L X B * (δ : ℝ≥0∞)) *
              ((B.1.card * g) * ((δ : ℝ≥0∞) * g) ^ n) := by gcongr; exact hg B hB
          _ = _ := by dsimp only [x]; rw [pow_succ']; ac_rfl
      · have he (E : Shape) (bs : List Shape) :
            ¬ ((E :: bs).length = n + 1 ∧ ∀ F ∈ B :: E :: bs, D F ≤ q) :=
          fun h => hB (h.2 B (List.mem_cons_self ..))
        simp only [he, ite_false, tsum_zero, zero_le]

/-- The contracted kernel with one endpoint held fixed. -/
theorem contact_row {L : ℕ} (hL : 1 ≤ L) {b t b' : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hbb' : b ≤ b') (D : Shape → ℝ) (q : ℝ) (P : Shape → Prop) (g c : ℝ≥0∞)
    (hg : ∀ B, D B ≤ q → attachMoment L b B.1 1 ≤ B.1.card * g)
    (hc : ∀ (B : Shape) (H : Finset Site), B.1 ⊆ H → D B ≤ q → P B →
      (∑' Y : Shape, (Y.1.card : ℝ≥0∞) * shapeProb L b' H Y.1 *
        (closedFactor L (b' - b) B.1 Y.1 * W L B Y)) ≤ B.1.card * c)
    (X : Shape) :
    (∑' Y : Shape, (Y.1.card : ℝ≥0∞) * shapeProb L b' ∅ Y.1 * contact L b t D q P X Y) ≤
      attachMoment L b X.1 1 * c * ∑' n : ℕ, (((t - b : ℝ≥0) : ℝ≥0∞) * g) ^ n := by
  let a (B : Shape) (bs : List Shape) :=
    if ∀ E ∈ B :: bs, D E ≤ q then
      probTrace L b X.1 (B :: bs) * cost L (t - b) (B :: bs) * W L X B * (last B bs).1.card
    else 0
  calc
    _ ≤ ∑' B : Shape, ∑' bs : List Shape, a B bs * c := by
      let k (Y B : Shape) (bs : List Shape) := if (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs) then
        probTrace L b (X.1 ∪ Y.1) (B :: bs) * cost L (t - b) (B :: bs) *
          W L X B * W L Y (last B bs) else 0
      refine (tsum_le_tsum fun Y => mul_le_mul_right (contact_le_traces L b t D q P X Y) _).trans ?_
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm (f := fun Y B => ∑' bs, Y.1.card * shapeProb L b' ∅ Y.1 * k Y B bs)]
      refine tsum_le_tsum fun B => ?_
      rw [tsum_comm]
      refine tsum_le_tsum fun bs => ?_
      by_cases he : (∀ E ∈ B :: bs, D E ≤ q) ∧ P (last B bs)
      · simp only [k, ite_eq_left he, a, ite_eq_left he.1]
        let H := deletion ∅ (B :: bs)
        let E := last B bs
        let z := probTrace L b X.1 (B :: bs) * cost L (t - b) (B :: bs) * W L X B
        have htransfer (Y : Shape) := transfer hL hbb' ∅ X.1 B Y bs
        have hsum := hc E H (last_subset_deletion _ _ _) (he.1 _ (last_mem _ _)) he.2
        calc
          _ ≤ ∑' Y : Shape, z * (Y.1.card * shapeProb L b' H Y.1 *
              (closedFactor L (b' - b) E.1 Y.1 * W L E Y)) := by
            refine tsum_le_tsum fun Y => ?_
            let w := (Y.1.card : ℝ≥0∞) * cost L (t - b) (B :: bs) * W L X B * W L E Y
            simp only [Finset.union_empty] at htransfer
            rw [show W L Y E = W L E Y from Auxiliary45.mergeRate_symm ..]
            convert mul_le_mul_left (htransfer Y) w using 1 <;> dsimp [H, z, w, E] <;> ac_rfl
          _ ≤ z * (E.1.card * c) := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right hsum _
          _ = _ := by simp only [z, E, mul_assoc]
      · simp only [k, ite_eq_right he, mul_zero, tsum_zero, zero_le]
    _ = ∑' n : ℕ, (∑' B : Shape, ∑' bs : List Shape,
        if bs.length = n then a B bs else 0) * c := by
      have h (B : Shape) (bs : List Shape) :
          a B bs * c = ∑' n : ℕ, if bs.length = n then a B bs * c else 0 := by
        rw [tsum_eq_single bs.length (fun j hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl]
      calc
        _ = ∑' B : Shape, ∑' n : ℕ, ∑' bs : List Shape,
            if bs.length = n then a B bs * c else 0 :=
          tsum_congr fun B => (tsum_congr (h B)).trans tsum_comm
        _ = _ := by
          rw [tsum_comm]
          refine tsum_congr fun n => ?_
          simp only [← ENNReal.tsum_mul_right]
          exact tsum_congr fun B => tsum_congr fun bs => by split_ifs <;> simp
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      rw [mul_right_comm (attachMoment L b X.1 1)]
      apply mul_le_mul_left
      have h := peel hb (t - b) D q g hg X X.1 le_rfl n
      simpa only [a, ite_and] using h

theorem good_le_twoPoint {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (D : Shape → ℝ) (q : ℝ) (S : Finset Site) (P : Shape → Prop) (u v : Site) :
    ((percolationMeasure L s).prod (percolationMeasure L (t - s)))
      {p | good D q S P u v p} ≤ twoPointOff L t S u v := by
  let μ := (percolationMeasure L s).prod (percolationMeasure L (t - s))
  let G : Set Sample := {p | ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧
    live D q S p.1 B ∧ live D q S p.1 E ∧ Relation.ReflTransGen (edge D q S p) B E}
  have h : μ G + (twoPointOff L t S u v - μ G) = twoPointOff L t S u v :=
    Auxiliary149.good_add_bad hst S u v (fun p => live D q S p.1) (fun _ _ hb => hb.1)
  refine (measure_mono (t := G) ?_).trans ((le_self_add : μ G ≤ _).trans_eq h)
  rintro p ⟨B, E, hu, hv, hB, hE, _, hp⟩
  exact ⟨B, E, hu, hv, hB, hE, hp⟩

open Auxiliary77 (shift)

theorem shift_image (A : Shape) (z : Site) :
    (shift A z).1 = A.1.image (· + z) := by rw [shift]; exact Finset.map_eq_image _ _

theorem contact_shift_le (L : ℕ) (b t : ℝ≥0) (D : Shape → ℝ) (q : ℝ)
    (hD : ∀ A z, D (shift A z) = D A) (A C : Shape) (z : Site) :
    contact L b t D q (fun _ => True) A C ≤
      contact L b t D q (fun _ => True) (shift A z) (shift C z) := by
  unfold contact
  conv_rhs => rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_le_tsum fun u => ?_
  conv_rhs => rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_le_tsum fun v => ?_
  simp only [Equiv.coe_addRight, J, Auxiliary77.attach_shift]
  apply mul_le_mul_left
  apply mul_le_mul_right
  let e := (shiftConfig z).prodCongr (shiftConfig z)
  have he := (measurePreserving_shiftConfig L b z).prod (measurePreserving_shiftConfig L (t - b) z)
  conv_rhs =>
    rw [← he.map_eq]
    change Measure.map e _ _
    rw [e.measurableEmbedding.map_apply]
  apply measure_mono
  rintro p ⟨B, E, hu, hv, hB, hE, _, hp⟩
  have shift_live (B : Shape) (hB : live D q (A.1 ∪ C.1) p.1 B) :
      live D q ((shift A z).1 ∪ (shift C z).1) (shiftConfig z p.1) (shift B z) := by
    obtain ⟨x, hx⟩ := B.2
    have hzx : x + z ∈ (shift B z).1 := by rw [shift_image]; exact Finset.mem_image_of_mem _ hx
    refine ⟨(Auxiliary93.mem_shape_event hzx).mpr ?_, (hD B z).symm ▸ hB.2⟩
    rw [shift_image, shift_image, ← Finset.image_union, Auxiliary227.clusterOff_shiftConfig,
      (Auxiliary93.mem_shape_event hx).mp hB.1, shift_image, Finset.coe_image]
  have hmem (B : Shape) (x : Site) (hx : x ∈ B.1) : x + z ∈ (shift B z).1 := by
    rw [shift_image]
    exact Finset.mem_image_of_mem _ hx
  refine ⟨shift B z, shift E z, hmem B u hu, hmem E v hv, shift_live B hB, shift_live E hE,
    trivial, ?_⟩
  refine Relation.ReflTransGen.lift (fun B => shift B z) ?_ B E hp
  rintro X Y ⟨hX, hY, a, ha, c, hc, hac, hopen⟩
  have hn : a + z ≠ c + z := fun h => hac (add_right_cancel h)
  refine ⟨shift_live X hX, shift_live Y hY, a + z, hmem X a ha, c + z, hmem Y c hc, hn, ?_⟩
  change shiftConfig z p.2 ⟨s(a + z,c + z), Sym2.mk_isDiag_iff.not.mpr hn⟩ = true
  simpa only [bondTranslate_mk] using
    (shiftConfig_apply_bondTranslate z p.2 ⟨s(a,c), Sym2.mk_isDiag_iff.not.mpr hac⟩).trans hopen

private theorem shift_card (B : Shape) (z : Site) : (shift B z).1.card = B.1.card := by
  simp [shift]

theorem shape_sum {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (F : Shape → ℝ≥0∞) :
    (∑' B : Shape, Auxiliary77.rawWeight L b a B * ((∑' z : Site, F (shift B z)) / B.1.card)) =
      (∑' B : Shape, B.1.card * Auxiliary93.shapeProb L b ∅ B.1 * F B) / susceptibility L b := by
  rw [Auxiliary77.rawWeight_test hb, volumeBiased, Auxiliary93.root_mass_lintegral hb]
  have hs (B : Shape) : (∑' z : Site, F (shift (Auxiliary77.rep a B) z)) =
      ∑' z : Site, F (shift B z) := by
    simp only [Auxiliary77.rep, Auxiliary77.shift_shift]
    exact (Equiv.addLeft (-a B)).tsum_eq (fun z => F (shift B z))
  have hF (B : Finset Site) (hB : B.Nonempty) :
      Auxiliary93.rootedMass L b B * ((∑' z : Site, F (shift (Auxiliary77.rep a ⟨B,hB⟩) z)) /
          (Auxiliary77.rep a ⟨B,hB⟩).1.card) =
        Auxiliary93.rootProb L b B * ∑' z : Site, F (shift ⟨B,hB⟩ z) := by
    rw [hs, Auxiliary77.rep, shift_card, Auxiliary93.rootedMass, mul_assoc, mul_comm (B.card : ℝ≥0∞),
      ENNReal.div_mul_cancel (by exact_mod_cast hB.card_pos.ne') (ENNReal.natCast_ne_top _)]
  congr 1
  calc
    _ = ∑' B : Shape, ∑' z : Site, Auxiliary93.rootProb L b B.1 * F (shift B z) := by
      simp_rw [ENNReal.tsum_mul_left, finLift_coe]
      rw [show (∑' B : Shape, Auxiliary93.rootProb L b B.1 * ∑' z : Site, F (shift B z)) =
        ∑' B : Finset Site, if hB : B.Nonempty then
          Auxiliary93.rootProb L b B * ∑' z : Site, F (shift ⟨B,hB⟩ z) else 0
        from by
          let f (B : Finset Site) := if hB : B.Nonempty then
            Auxiliary93.rootProb L b B * ∑' z : Site, F (shift ⟨B,hB⟩ z) else 0
          calc
            _ = ∑' B : ↥{B : Finset Site | B.Nonempty}, f B.1 :=
              tsum_congr fun B => by
                dsimp only [f]
                rw [dite_eq_left (show B.1.Nonempty from B.2)]
                cases B; rfl
            _ = _ := (tsum_subtype _ f).trans (tsum_congr fun B => by
              by_cases hB : B.Nonempty <;> simp [f, hB])]
      refine tsum_congr fun B => ?_
      by_cases hB : B.Nonempty
      · simpa only [dite_eq_left hB] using hF B hB
      · simp [hB]
    _ = _ := by
      let e : Shape × Site ≃ Shape × Site :=
        ⟨fun p => (shift p.1 p.2, p.2), fun p => (shift p.1 (-p.2), p.2),
          fun p => by simp [Auxiliary77.shift_shift], fun p => by simp [Auxiliary77.shift_shift]⟩
      let H (p : Shape × Site) :=
        if p.2 ∈ p.1.1 then Auxiliary93.shapeProb L b ∅ p.1.1 * F p.1 else 0
      have he (B : Shape) (z : Site) : H (e (B,z)) = Auxiliary93.rootProb L b B.1 * F (shift B z) := by
        have ht := Auxiliary93.shapeProb_shift L b ∅ B.1 z
        have hm : z ∈ (shift B z).1 ↔ 0 ∈ B.1 := by
          simp [shift]
        rw [Finset.image_empty, ← Auxiliary153.shift_image] at ht
        change (if z ∈ (shift B z).1 then Auxiliary93.shapeProb L b ∅ (shift B z).1 * F (shift B z) else 0) = _
        simp only [hm, ht]
        rw [Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
        split_ifs <;> first | rfl | simp
      simp_rw [← he]
      rw [← tsum_prod, e.tsum_eq, tsum_prod (f := fun A z => H (A,z))]
      refine tsum_congr fun B => ?_
      rw [tsum_eq_sum (s := B.1) (fun z hz => ite_eq_right hz)]
      change (∑ z ∈ B.1, if z ∈ B.1 then Auxiliary93.shapeProb L b ∅ B.1 * F B else 0) = _
      rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul]
      ac_rfl

end Z6.Auxiliary153

end
