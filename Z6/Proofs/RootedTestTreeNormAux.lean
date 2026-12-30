/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Staging/RootedMomentTree.lean (perclib_research)
  Author: Tejas Oke.
See NOTICE.
-/
module

public import Z6.Foundations.TreeGraph
public import Z6.Defs.Frontier

/-!
# Decomposition of a rooted tree diagram

The binary hierarchy splits at each branch point. The branches along the path from the free leaf
to the root are listed in order, starting at the free leaf.
-/

public section

open scoped ENNReal

universe u

namespace Z6.Auxiliary342

abbrev Site := Fin 6 → ℤ

@[expose] noncomputable def extend (τ f : Site → ℝ≥0∞) (y : Site) : ℝ≥0∞ :=
  ∑' x, τ (x - y) * f x

@[expose] noncomputable def branch (τ g : Site → ℝ≥0∞) : FreeMagma PUnit.{u+1} → Site → ℝ≥0∞
  | .of _ => extend τ g
  | .mul t u => extend τ (branch τ g t * branch τ g u)

@[expose] noncomputable def spine (τ g : Site → ℝ≥0∞) (t : FreeMagma PUnit.{u+1})
    (ts : List (FreeMagma PUnit.{u+1})) : Site → ℝ≥0∞ :=
  ts.foldl (fun f u => extend τ (f * branch τ g u))
    (fun y => (∑' x, τ x) * extend τ (branch τ g t) y)

section Hierarchy

open Finset

variable {k : ℕ} {H : Finset (Finset (Fin k))}

private abbrev Below (A : ↥H) := {B : ↥H // B.1 ⊆ A.1}

private noncomputable def parentPos (A : ↥H) (y : Site) (z : Below A → Site) (B : ↥H) :
    Site :=
  open Classical in
  (TreeGraph.parOf H B).elim y (fun C => if h : C.1 ⊆ A.1 then z ⟨C, h⟩ else y)

private noncomputable def vertexWeight (i₀ : Fin k) (g : Site → ℝ≥0∞)
    (A : Finset (Fin k)) (x : Site) : ℝ≥0∞ :=
  if A.card = 1 ∧ i₀ ∉ A then g x else 1

private noncomputable def diagram (i₀ : Fin k) (τ g : Site → ℝ≥0∞) (A : ↥H)
    (y : Site) : ℝ≥0∞ :=
  open Classical in
  ∑' z : Below A → Site,
    ∏ B : Below A, τ (z B - parentPos A y z B.1) * vertexWeight i₀ g B.1.1 (z B)

private theorem parentPos_top (A : ↥H) (y : Site) (z : Below A → Site) :
    parentPos A y z A = y := by
  classical
  cases hp : TreeGraph.parOf H A with
  | none => simp [parentPos, hp]
  | some B =>
    have hn : ¬ B.1 ⊆ A.1 := (TreeGraph.parOf_some hp).1.2
    unfold parentPos
    rw [hp, Option.elim_some, dite_eq_right hn]

private theorem parent_below {S : Finset (Fin k)} (hLam : ShapeCount.Lam S H)
    {B C : ↥H} (hBC : B.1 ⊂ C.1) :
    ∃ P : ↥H, TreeGraph.parOf H B = some P ∧ P.1 ⊆ C.1 := by
  cases hp : TreeGraph.parOf H B with
  | none => exact False.elim (TreeGraph.parOf_none hp C hBC)
  | some P =>
    obtain ⟨hBP, hmin⟩ := TreeGraph.parOf_some hp
    refine ⟨P, rfl, ?_⟩
    rcases hLam.lam P.1 P.2 C.1 C.2 with h | h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin C hBC)).ge
    · obtain ⟨i, hi⟩ := hLam.ne B.1 B.2
      exact False.elim (Finset.disjoint_left.mp h (hBP.1 hi) (hBC.1 hi))

private theorem split_parent {S : Finset (Fin k)} (hLam : ShapeCount.Lam S H)
    {A C D : ↥H} (hCA : C.1 ⊂ A.1) (hd : Disjoint C.1 D.1)
    (hcover : ∀ B : ↥H, B.1 ⊂ A.1 → B.1 ⊆ C.1 ∨ B.1 ⊆ D.1) :
    TreeGraph.parOf H C = some A := by
  obtain ⟨P, hp, hPA⟩ := parent_below hLam hCA
  obtain ⟨hCP, _⟩ := TreeGraph.parOf_some hp
  by_cases h : P.1 = A.1
  · rwa [Subtype.ext h] at hp
  rcases hcover P (Finset.ssubset_iff_subset_ne.2 ⟨hPA, h⟩) with hPC | hPD
  · exact False.elim (hCP.2 hPC)
  · obtain ⟨i, hi⟩ := hLam.ne C.1 C.2
    exact False.elim (Finset.disjoint_left.mp hd hi (hPD (hCP.1 hi)))

private noncomputable def splitVertices {A C D : ↥H} (hCA : C.1 ⊂ A.1)
    (hDA : D.1 ⊂ A.1) (hne : ∀ B : ↥H, B.1.Nonempty) (hd : Disjoint C.1 D.1)
    (hcover : ∀ B : ↥H, B.1 ⊂ A.1 → B.1 ⊆ C.1 ∨ B.1 ⊆ D.1) :
    (Unit ⊕ (Below C ⊕ Below D)) ≃ Below A :=
  Equiv.ofBijective
    (Sum.elim (fun _ => ⟨A, subset_rfl⟩)
      (Sum.elim (fun B : Below C => ⟨B.1, B.2.trans hCA.1⟩)
        (fun B : Below D => ⟨B.1, B.2.trans hDA.1⟩))) (by
    constructor
    · intro i j he
      have hv := congrArg (fun x : Below A => x.1) he
      rcases i with (_ | a | a) <;> rcases j with (_ | b | b)
      · simp
      · change A = b.1 at hv
        exact False.elim (hCA.2 (by rw [hv]; exact b.2))
      · change A = b.1 at hv
        exact False.elim (hDA.2 (by rw [hv]; exact b.2))
      · change a.1 = A at hv
        exact False.elim (hCA.2 (by rw [← hv]; exact a.2))
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hv)
      · obtain ⟨x, hx⟩ := hne a.1
        exact False.elim (Finset.disjoint_left.mp hd (a.2 hx) (b.2 (hv ▸ hx)))
      · change a.1 = A at hv
        exact False.elim (hDA.2 (by rw [← hv]; exact a.2))
      · obtain ⟨x, hx⟩ := hne a.1
        exact False.elim (Finset.disjoint_left.mp hd (b.2 (hv ▸ hx)) (a.2 hx))
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hv)
    · intro B
      by_cases h : B.1.1 = A.1
      · exact ⟨Sum.inl (), Subtype.ext (Subtype.ext h.symm)⟩
      rcases hcover B.1 (Finset.ssubset_iff_subset_ne.2 ⟨B.2, h⟩) with h | h
      · exact ⟨Sum.inr (Sum.inl ⟨B.1, h⟩), Subtype.ext rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨B.1, h⟩), Subtype.ext rfl⟩)

private theorem parentPos_branch {S : Finset (Fin k)} (hLam : ShapeCount.Lam S H)
    {A C : ↥H} (hCA : C.1 ⊂ A.1) (hp : TreeGraph.parOf H C = some A)
    (y : Site) (z : Below A → Site) (B : Below C) :
    parentPos A y z B.1 =
      parentPos C (z ⟨A, subset_rfl⟩) (fun P => z ⟨P.1, P.2.trans hCA.1⟩) B.1 := by
  classical
  by_cases h : B.1 = C
  · rw [h, parentPos_top]
    unfold parentPos
    rw [hp, Option.elim_some, dite_eq_left (show A.1 ⊆ A.1 from subset_rfl)]
  · have hBC : B.1.1 ⊂ C.1 := Finset.ssubset_iff_subset_ne.2 ⟨B.2, fun e => h (Subtype.ext e)⟩
    obtain ⟨P, hP, hPC⟩ := parent_below hLam hBC
    unfold parentPos
    simp only [hP, Option.elim_some, dite_eq_left (hPC.trans hCA.1), dite_eq_left hPC]

private theorem diagram_split {S : Finset (Fin k)} (hLam : ShapeCount.Lam S H)
    {A C D : ↥H} (hCA : C.1 ⊂ A.1) (hDA : D.1 ⊂ A.1) (hd : Disjoint C.1 D.1)
    (hcover : ∀ B : ↥H, B.1 ⊂ A.1 → B.1 ⊆ C.1 ∨ B.1 ⊆ D.1)
    (i₀ : Fin k) (τ g : Site → ℝ≥0∞) :
    diagram i₀ τ g A = extend τ (diagram i₀ τ g C * diagram i₀ τ g D) := by
  classical
  have hcard : A.1.card ≠ 1 := by
    have := Finset.card_lt_card hCA
    have := Finset.card_pos.mpr (hLam.ne C.1 C.2)
    omega
  have hpc := split_parent hLam hCA hd hcover
  have hpd := split_parent hLam hDA hd.symm (fun B h => (hcover B h).symm)
  let e := splitVertices hCA hDA (fun B => hLam.ne B.1 B.2) hd hcover
  let e' : (Site × ((Below C → Site) × (Below D → Site))) ≃ (Below A → Site) :=
    (Equiv.prodCongr (Equiv.funUnique Unit Site).symm
      (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl _)))
  have hroot (p : Site × ((Below C → Site) × (Below D → Site))) :
      e' p ⟨A, subset_rfl⟩ = p.1 := by
    change e' p (e (Sum.inl ())) = p.1
    simp [e', Equiv.sumArrowEquivProdArrow]
  have hleft (p : Site × ((Below C → Site) × (Below D → Site))) (B : Below C) :
      e' p ⟨B.1, B.2.trans hCA.1⟩ = p.2.1 B := by
    change e' p (e (Sum.inr (Sum.inl B))) = p.2.1 B
    simp [e', Equiv.sumArrowEquivProdArrow]
  have hright (p : Site × ((Below C → Site) × (Below D → Site))) (B : Below D) :
      e' p ⟨B.1, B.2.trans hDA.1⟩ = p.2.2 B := by
    change e' p (e (Sum.inr (Sum.inr B))) = p.2.2 B
    simp [e', Equiv.sumArrowEquivProdArrow]
  funext y
  unfold diagram
  rw [← e'.tsum_eq]
  simp only [extend, Pi.mul_apply]
  let fC (x : Site) (z : Below C → Site) :=
    ∏ B : Below C, τ (z B - parentPos C x z B.1) * vertexWeight i₀ g B.1.1 (z B)
  let fD (x : Site) (z : Below D → Site) :=
    ∏ B : Below D, τ (z B - parentPos D x z B.1) * vertexWeight i₀ g B.1.1 (z B)
  have hrhs : (∑' x, τ (x - y) * ((∑' z, fC x z) * ∑' z, fD x z)) =
      ∑' p : Site × ((Below C → Site) × (Below D → Site)),
        τ (p.1 - y) * (fC p.1 p.2.1 * fD p.1 p.2.2) := by
    rw [tsum_prod']
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change _ = (∑' x, τ (x - y) * ((∑' z, fC x z) * ∑' z, fD x z))
  rw [hrhs]
  refine tsum_congr fun p => ?_
  rw [← e.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
  change
    (τ (e' p ⟨A, subset_rfl⟩ - parentPos A y (e' p) A) *
      vertexWeight i₀ g A.1 (e' p ⟨A, subset_rfl⟩)) *
      ((∏ B : Below C, τ (e' p ⟨B.1, B.2.trans hCA.1⟩ - parentPos A y (e' p) B.1) *
        vertexWeight i₀ g B.1.1 (e' p ⟨B.1, B.2.trans hCA.1⟩)) *
       ∏ B : Below D, τ (e' p ⟨B.1, B.2.trans hDA.1⟩ - parentPos A y (e' p) B.1) *
        vertexWeight i₀ g B.1.1 (e' p ⟨B.1, B.2.trans hDA.1⟩)) = _
  simp_rw [parentPos_top, hroot, vertexWeight, hcard, false_and, ite_false, mul_one]
  simp_rw [fun B : Below C => parentPos_branch hLam hCA hpc y (e' p) B,
    fun B : Below D => parentPos_branch hLam hDA hpd y (e' p) B, hroot, hleft, hright]
  rfl

private theorem diagram_singleton (i₀ : Fin k) (τ g : Site → ℝ≥0∞)
    {A : ↥H} {i : Fin k} (hi : A.1 = {i}) (hne : ∀ B : ↥H, B.1.Nonempty) :
    diagram i₀ τ g A = if i = i₀ then fun _ => ∑' x, τ x else extend τ g := by
  classical
  let : Unique (Below A) :=
    ⟨⟨⟨A, subset_rfl⟩⟩, fun B => by
      apply Subtype.ext
      apply Subtype.ext
      obtain ⟨j, hj⟩ := hne B.1
      have hj' := B.2 hj
      rw [hi, Finset.mem_singleton] at hj'
      subst j
      exact Subset.antisymm B.2 (by
        change A.1 ⊆ B.1.1
        exact hi.le.trans (Finset.singleton_subset_iff.mpr hj))⟩
  funext y
  unfold diagram
  rw [← (Equiv.funUnique (Below A) Site).symm.tsum_eq]
  simp only [Fintype.prod_unique, Equiv.funUnique]
  change (∑' x, τ (x - parentPos A y _ A) * vertexWeight i₀ g A.1 x) = _
  simp only [parentPos_top]
  by_cases h : i = i₀
  · simp [vertexWeight, hi, h]
    exact (Equiv.subRight y).tsum_eq τ
  · have h' := Ne.symm h
    simp [vertexWeight, hi, h, h', extend]

private theorem hierarchy_diagram {S : Finset (Fin k)} (hLam : ShapeCount.Lam S H)
    (i₀ : Fin k) (τ g : Site → ℝ≥0∞) (A : ↥H)
    (hA : H.filter (· ⊆ A.1) ∈ ShapeCount.hierSet A.1) :
    (i₀ ∉ A.1 → ∃ t : FreeMagma PUnit.{u+1}, t.length = A.1.card ∧
      diagram i₀ τ g A = branch τ g t) ∧
    (i₀ ∈ A.1 →
      if A.1.card = 1 then diagram i₀ τ g A = fun _ => ∑' x, τ x
      else ∃ (t : FreeMagma PUnit.{u+1}) (ts : List (FreeMagma PUnit.{u+1})),
        ((t :: ts).map FreeMagma.length).sum + 1 = A.1.card ∧
          diagram i₀ τ g A = spine τ g t ts) := by
  classical
  induction hn : A.1.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    obtain ⟨hLoc, hcard⟩ := ShapeCount.mem_hierSet.1 hA
    have hn₀ := Finset.card_pos.2 (hLam.ne A.1 A.2)
    by_cases h₁ : n = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hn.trans h₁)
      have heq := diagram_singleton i₀ τ g hi (fun B => hLam.ne B.1 B.2)
      constructor
      · intro h
        have hne : i ≠ i₀ := by simpa [hi, eq_comm] using h
        exact ⟨FreeMagma.of PUnit.unit, by simp [h₁], by simpa [hne, branch] using heq⟩
      · intro h
        have he : i = i₀ := by simpa [hi, eq_comm] using h
        simpa [h₁, he] using heq
    have hsplit (m : Fin k) (hm : m ∈ A.1) :
        ∃ C D : ↥H, m ∈ C.1 ∧ C.1 ⊂ A.1 ∧ D.1 ⊂ A.1 ∧ Disjoint C.1 D.1 ∧
          C.1.card + D.1.card = A.1.card ∧
          H.filter (· ⊆ C.1) ∈ ShapeCount.hierSet C.1 ∧
          H.filter (· ⊆ D.1) ∈ ShapeCount.hierSet D.1 ∧
          (∀ B : ↥H, B.1 ⊂ A.1 → B.1 ⊆ C.1 ∨ B.1 ⊆ D.1) := by
      obtain ⟨C, hmC, hCA, hne, hCl, hDl, hcover⟩ :=
        hLoc.split_binary (by omega) hcard hm
      let D := A.1 \ C
      change D ∈ _ at hDl
      have hCH := (Finset.mem_filter.1 hCl).1
      have hDH := (Finset.mem_filter.1 hDl).1
      have hDC : Disjoint C D := disjoint_sdiff
      have hDA : D ⊂ A.1 := Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun he => by
        have := (mem_sdiff.1 (show m ∈ D from he ▸ hm)).2
        exact this hmC⟩
      have hfil (B : Finset (Fin k)) (hBA : B ⊆ A.1) :
          (H.filter (· ⊆ A.1)).filter (· ⊆ B) = H.filter (· ⊆ B) := by
        ext X
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨⟨h, hx.trans hBA⟩, hx⟩⟩
      have hCcard : C.card + D.card = A.1.card := by
        rw [Finset.card_sdiff_of_subset hCA]
        exact Nat.add_sub_of_le (Finset.card_le_card hCA)
      have hC' := hLoc.restrict hCl
      have hD' := hLoc.restrict hDl
      have hpart := hLoc.card_split hCA ⟨m, hmC⟩ hne hcover
      have hCbound := ShapeCount.Lam.card_succ_le _ rfl hC'
      have hDbound := ShapeCount.Lam.card_succ_le _ rfl hD'
      change (H.filter (· ⊆ A.1)).card =
        ((H.filter (· ⊆ A.1)).filter (· ⊆ C)).card +
        ((H.filter (· ⊆ A.1)).filter (· ⊆ D)).card + 1 at hpart
      have hCcard' : ((H.filter (· ⊆ A.1)).filter (· ⊆ C)).card + 1 =
          2 * C.card := by omega
      have hDcard' : ((H.filter (· ⊆ A.1)).filter (· ⊆ D)).card + 1 =
          2 * D.card := by omega
      rw [hfil C hCA] at hCcard' hC'
      rw [hfil D sdiff_subset] at hDcard' hD'
      refine ⟨⟨C, hCH⟩, ⟨D, hDH⟩, hmC, Finset.ssubset_iff_subset_ne.2 ⟨hCA, hne⟩,
        hDA, hDC, hCcard, ShapeCount.mem_hierSet.2 ⟨hC', hCcard'⟩,
        ShapeCount.mem_hierSet.2 ⟨hD', hDcard'⟩, fun B hB => ?_⟩
      exact hcover B.1 (Finset.mem_filter.2 ⟨B.2, hB.1⟩) (ne_of_lt hB)
    constructor
    · intro hno
      obtain ⟨m, hm⟩ := hLam.ne A.1 A.2
      obtain ⟨C, D, -, hCA, hDA, hd, hc, hC, hD, hcov⟩ := hsplit m hm
      have hltC := Finset.card_lt_card hCA
      have hltD := Finset.card_lt_card hDA
      obtain ⟨t, ht, he⟩ := (ih C.1.card (by omega) C hC rfl).1 (fun h => hno (hCA.1 h))
      obtain ⟨u, hu, hf⟩ := (ih D.1.card (by omega) D hD rfl).1 (fun h => hno (hDA.1 h))
      exact ⟨t * u, by simpa [ht, hu, hn] using hc, by
        rw [diagram_split hLam hCA hDA hd hcov, he, hf, ← FreeMagma.mul_eq, branch]⟩
    · intro hyes
      simp only [h₁, ite_false]
      obtain ⟨C, D, hiC, hCA, hDA, hd, hc, hC, hD, hcov⟩ := hsplit i₀ hyes
      have hiD : i₀ ∉ D.1 := fun h => Finset.disjoint_left.mp hd hiC h
      have hltC := Finset.card_lt_card hCA
      have hltD := Finset.card_lt_card hDA
      obtain ⟨u, hu, hf⟩ := (ih D.1.card (by omega) D hD rfl).1 hiD
      have he := (ih C.1.card (by omega) C hC rfl).2 hiC
      by_cases hc₁ : C.1.card = 1
      · simp only [hc₁, ite_true] at he
        refine ⟨u, [], by simp; omega, ?_⟩
        rw [diagram_split hLam hCA hDA hd hcov, he, hf, spine, List.foldl_nil]
        funext y
        simp only [extend, Pi.mul_apply]
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
      · simp only [hc₁, ite_false] at he
        obtain ⟨t, ts, hts, heq⟩ := he
        refine ⟨t, ts ++ [u], by
          simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
            List.map_nil, List.sum_nil, add_zero]
          simp only [List.map_cons, List.sum_cons] at hts
          omega, ?_⟩
        rw [diagram_split hLam hCA hDA hd hcov, heq, hf, spine, spine, List.foldl_append]
        rfl

private theorem leaf_weights {n : ℕ} (H : ↥(binaryHierarchies (n + 1)))
    (g : Site → ℝ≥0∞) (z : ↥H.1 → Site) :
    (∏ B : ↥H.1, vertexWeight 0 g B.1 (z B)) =
      ∏ i : Fin n, g (z ⟨{i.succ}, TreeGraph.sing_mem H i.succ⟩) := by
  classical
  let e : Fin n → ↥H.1 := fun i => ⟨{i.succ}, TreeGraph.sing_mem H i.succ⟩
  have he : Function.Injective e := by
    intro i j h
    have h' := congrArg Subtype.val h
    change ({i.succ} : Finset (Fin (n + 1))) = {j.succ} at h'
    simpa using h'
  calc
    _ = ∏ B ∈ Finset.univ.image e, vertexWeight 0 g B.1 (z B) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro B _ hB
      unfold vertexWeight
      refine ite_eq_right_iff.2 fun ⟨hc, h₀⟩ => ?_
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      have hin : i ≠ 0 := fun h => h₀ (by simp [hi, h])
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hin
      exact False.elim (hB (Finset.mem_image.2 ⟨j, Finset.mem_univ _, Subtype.ext (show ({j.succ} : Finset (Fin (n + 1))) = B.1 by rw [hj, hi])⟩))
    _ = _ := by
      rw [Finset.prod_image (fun _ _ _ _ h => he h)]
      apply Finset.prod_congr rfl
      intro i _
      simp [e, vertexWeight, Ne.symm (Fin.succ_ne_zero i)]

private theorem diagram_univ {n : ℕ} (H : ↥(binaryHierarchies (n + 1)))
    (τ g : Site → ℝ≥0∞) :
    diagram 0 τ g (⟨Finset.univ, TreeGraph.univ_mem H⟩ : ↥H.1) 0 =
      ∑' z : ↥H.1 → Site,
        (∏ i : Fin n, g (z ⟨{i.succ}, TreeGraph.sing_mem H i.succ⟩)) *
          ∏ B : ↥H.1, τ (z B - (TreeGraph.parOf H.1 B).elim 0 z) := by
  classical
  let A : ↥H.1 := ⟨Finset.univ, TreeGraph.univ_mem H⟩
  let e : ↥H.1 ≃ Below A :=
    ⟨fun B => ⟨B, Finset.subset_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let e' : (↥H.1 → Site) ≃ (Below A → Site) := Equiv.arrowCongr e (.refl _)
  change diagram 0 τ g A 0 = _
  rw [diagram, ← e'.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [← e.prod_comp]
  have he (B : ↥H.1) : e' z (e B) = z B := by simp [e']
  have hp (B : ↥H.1) : parentPos A 0 (e' z) B = (TreeGraph.parOf H.1 B).elim 0 z := by
    unfold parentPos
    cases TreeGraph.parOf H.1 B with
    | none => rfl
    | some C =>
      have hCA : C.1 ⊆ A.1 := Finset.subset_univ _
      simp only [Option.elim_some, dite_eq_left hCA]
      exact he C
  change (∏ B : ↥H.1, τ (e' z (e B) - parentPos A 0 (e' z) B) *
    vertexWeight 0 g B.1 (e' z (e B))) = _
  simp_rw [he, hp]
  rw [Finset.prod_mul_distrib, leaf_weights H, mul_comm]

private theorem all_marks_eq_diagram {n : ℕ} (H : ↥(binaryHierarchies (n + 1)))
    (τ g : Site → ℝ≥0∞) :
    (∑' (x : Site) (v : Fin n → Site), (∏ i, g (v i)) *
        ∑' z : {z : ↥H.1 → Site //
          ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Site) i},
          ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1)) =
      diagram 0 τ g (⟨Finset.univ, TreeGraph.univ_mem H⟩ : ↥H.1) 0 := by
  rw [diagram_univ]
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Site)
  let f (p : Site × (Fin n → Site)) :=
    (∏ i, g (p.2 i)) *
      ∑' z : {z : ↥H.1 → Site //
        ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons p.1 p.2 : Fin (n + 1) → Site) i},
        ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1)
  change (∑' (x : Site) (v : Fin n → Site), f (x, v)) = _
  rw [← tsum_prod' (f := f), ← e.symm.tsum_eq]
  rw [← TreeGraph.tsum_tsum_subtype H
    (fun z => (∏ i : Fin n, g (z ⟨{i.succ}, TreeGraph.sing_mem H i.succ⟩)) *
      ∏ B : ↥H.1, τ (z B - (TreeGraph.parOf H.1 B).elim 0 z))]
  refine tsum_congr fun w => ?_
  have hw : (Fin.cons (w 0) (Fin.tail w) : Fin (n + 1) → Site) = w :=
    Fin.cons_self_tail w
  simp only [f, e, Fin.consEquiv_symm_apply]
  rw [hw]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg g (z.2 i.succ).symm

theorem exists_spine {n : ℕ} (hn : 0 < n) (H : ↥(binaryHierarchies (n + 1)))
    (τ g : Site → ℝ≥0∞) :
    ∃ (t : FreeMagma PUnit.{u+1}) (ts : List (FreeMagma PUnit.{u+1})),
      ((t :: ts).map FreeMagma.length).sum = n ∧
      (∑' (x : Site) (v : Fin n → Site), (∏ i, g (v i)) *
        ∑' z : {z : ↥H.1 → Site //
          ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Site) i},
          ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1)) =
        spine τ g t ts 0 := by
  classical
  have hH : H.1 ∈ ShapeCount.hierSet (Finset.univ : Finset (Fin (n + 1))) := by
    simpa only [← binaryHierarchies_eq_hierSet] using H.2
  let A : ↥H.1 := ⟨Finset.univ, TreeGraph.univ_mem H⟩
  have hA : H.1.filter (· ⊆ A.1) ∈ ShapeCount.hierSet A.1 := by
    change H.1.filter (· ⊆ Finset.univ) ∈ _
    simpa using hH
  have hcard : A.1.card = n + 1 := by simp [A]
  have h := (hierarchy_diagram (ShapeCount.mem_hierSet.1 hH).1 0 τ g A hA).2 (by simp [A])
  rw [hcard, ite_eq_right (by omega : n + 1 ≠ 1)] at h
  obtain ⟨t, ts, hlen, heq⟩ := h
  exact ⟨t, ts, Nat.add_right_cancel hlen,
    (all_marks_eq_diagram H τ g).trans (congrFun heq 0)⟩

end Hierarchy
end Z6.Auxiliary342
