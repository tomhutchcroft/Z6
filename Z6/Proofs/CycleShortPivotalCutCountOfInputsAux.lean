module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PathContactPivotalSubsetBijection

/-!
# Short pieces in a pivotal cut: the counting half

Every pivotal bond is a step of a fixed simple open path. A cut set with a short piece contains a
boundary bond among the first few pivotals after the previous cut, or among the last few pivotals
of the path.
-/

public section

open Classical

namespace Z6
namespace Auxiliary2117

open Auxiliary557

/-- Bonds with fewer than `t` predecessors in a given set. -/
noncomputable def first (p : Finset Bond) (ix : Bond → ℕ) (t : ℕ) : Finset Bond :=
  p.filter fun e => (p.filter fun f => ix f < ix e).card < t

theorem first_card (p : Finset Bond) (ix : Bond → ℕ) (t : ℕ)
    (hi : Set.InjOn ix p) : (first p ix t).card ≤ t := by
  by_cases h : (first p ix t).Nonempty
  · obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ ix h
    obtain ⟨ha', hlt⟩ := Finset.mem_filter.mp ha
    have hs : (first p ix t).erase a ⊆ p.filter (fun f => ix f < ix a) := by
      intro f hf
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hf
      have hp := (Finset.mem_filter.mp hmem).1
      exact Finset.mem_filter.mpr ⟨hp, (hm f hmem).lt_of_ne fun he => hne (hi hp ha' he)⟩
    have := (Finset.card_le_card hs).trans_lt hlt
    rw [Finset.card_erase_of_mem ha] at this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

/-- Candidates for the last cut. -/
noncomputable def candidates (p : Finset Bond) (ix : Bond → ℕ) (t m : ℕ)
    (F : Finset Bond) : Finset Bond :=
  first p (fun e => m - ix e) t ∪
    (insert 0 (F.image fun f => ix f + 1)).biUnion fun s =>
      first (p.filter fun e => s ≤ ix e) ix t

theorem candidates_card {p F : Finset Bond} {ix : Bond → ℕ} {m : ℕ}
    (hi : Set.InjOn ix p) (hm : ∀ e ∈ p, ix e < m) (t : ℕ) :
    (candidates p ix t m F).card ≤ (F.card + 2) * t := by
  have hrev : Set.InjOn (fun e => m - ix e) p := by
    intro e he f hf h
    exact hi he hf (by have := hm e he; have := hm f hf; dsimp at h; omega)
  let S := insert 0 (F.image fun f => ix f + 1)
  have hs : S.card ≤ F.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [show (F.card + 2) * t = t + (F.card + 1) * t by ring]
  refine Nat.add_le_add (first_card _ _ t hrev) ?_
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ S, t := Finset.sum_le_sum fun _ _ =>
        first_card _ _ _ (hi.mono (Finset.filter_subset _ _))
    _ = S.card * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

/-- The family of cut sets with a boundary among the candidates. -/
noncomputable def family (p : Finset Bond) (ix : Bond → ℕ) (t m k : ℕ) :
    Finset (Finset Bond) :=
  (p.powersetCard k).biUnion fun F => (candidates p ix t m F).image fun e => insert e F

theorem family_card {p : Finset Bond} {ix : Bond → ℕ} {m : ℕ}
    (hi : Set.InjOn ix p) (hm : ∀ e ∈ p, ix e < m) (t k : ℕ) :
    (family p ix t m k).card ≤ p.card ^ k * ((k + 2) * t) := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _F ∈ p.powersetCard k, (k + 2) * t := by
      refine Finset.sum_le_sum fun F hF => Finset.card_image_le.trans ?_
      exact (candidates_card (F := F) hi hm t).trans_eq
        (by rw [(Finset.mem_powersetCard.mp hF).2])
    _ = p.card.choose k * ((k + 2) * t) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

section path

variable {ω : Bond → Bool} {u v : Fin 6 → ℤ}

/-- `e` is the `n`-th step of the path. -/
def IsStep (P : PathData ω u v) (e : Bond) (n : ℕ) : Prop :=
  n < P.m ∧ e.val = s(P.v n, P.v (n + 1))

theorem isStep_unique (P : PathData ω u v) {e : Bond} {n n' : ℕ} (h : IsStep P e n)
    (h' : IsStep P e n') : n = n' :=
  P.step_inj h.1 h'.1 (h.2.symm.trans h'.2)

theorem exists_step (P : PathData ω u v) {e : Bond} (he : e ∈ pivotalBonds ω u v) :
    ∃ n, IsStep P e n := by
  by_contra h
  push Not at h
  have := P.chain_update (e := e) (a := 0) (a' := P.m) (Nat.zero_le _) le_rfl
    (fun n _ hn' heq => h n ⟨hn', heq⟩)
  rw [P.v0, P.vm] at this
  exact he.2.2 this

/-- The index of a bond along the path (zero if it is not a step). -/
noncomputable def ixOf (P : PathData ω u v) (e : Bond) : ℕ :=
  if h : ∃ n, IsStep P e n then h.choose else 0

theorem ixOf_eq (P : PathData ω u v) {e : Bond} {n : ℕ} (h : IsStep P e n) : ixOf P e = n := by
  have h' : ∃ n, IsStep P e n := ⟨n, h⟩
  simp only [ixOf, h', ↓reduceDIte]
  exact isStep_unique P h'.choose_spec h

theorem isStep_ixOf (P : PathData ω u v) {e : Bond} (he : e ∈ pivotalBonds ω u v) :
    IsStep P e (ixOf P e) := by
  obtain ⟨n, hn⟩ := exists_step P he
  rwa [ixOf_eq P hn]

theorem ixOf_injOn (P : PathData ω u v) :
    Set.InjOn (ixOf P) (pivotalBonds ω u v) := by
  intro e he f hf h
  have h1 := isStep_ixOf P he
  have h2 := isStep_ixOf P hf
  rw [h] at h1
  exact Subtype.ext (h1.2.trans h2.2.symm)

theorem ixOf_lt (P : PathData ω u v) {e : Bond} (he : e ∈ pivotalBonds ω u v) :
    ixOf P e < P.m := (isStep_ixOf P he).1

theorem chain_close (P : PathData ω u v) (b : Finset Bond) {a a' : ℕ} (hle : a ≤ a')
    (ha' : a' ≤ P.m)
    (h : ∀ n, a ≤ n → n < a' → ∀ e ∈ b, ¬ IsStep P e n) :
    P.v a' ∈ cluster (fun e => if e ∈ b then false else ω e) (P.v a) := by
  refine chain_mem P.v _ hle fun n hn hn' => ?_
  obtain ⟨hh, hopen⟩ := P.adj n (by omega)
  refine ⟨hh, ?_⟩
  have hnb : (⟨s(P.v n, P.v (n + 1)), Sym2.mk_isDiag_iff.not.mpr hh⟩ : Bond) ∉ b :=
    fun hb => h n hn hn' _ hb ⟨by omega, rfl⟩
  simp only [hnb, ↓reduceIte]
  exact hopen

theorem exists_path_vertex (P : PathData ω u v) (b : Finset Bond)
    (hb : ∀ e ∈ b, e ∈ pivotalBonds ω u v) {x : Fin 6 → ℤ} (hx : x ∈ cluster ω u) :
    ∃ j, j ≤ P.m ∧ P.v j ∈ cluster (fun e => if e ∈ b then false else ω e) x := by
  induction hx with
  | refl => exact ⟨0, Nat.zero_le _, by rw [P.v0]; exact mem_cluster_self _ _⟩
  | @tail y z _ hyz ih =>
    obtain ⟨j, hj, hjy⟩ := ih
    obtain ⟨hne, hopen⟩ := hyz
    by_cases hmem : (⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∈ b
    · obtain ⟨n, hn⟩ := exists_step P (hb _ hmem)
      rcases Sym2.eq_iff.1 hn.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨n + 1, by have := hn.1; omega, by rw [← h2]; exact mem_cluster_self _ _⟩
      · exact ⟨n, by have := hn.1; omega, by rw [← h2]; exact mem_cluster_self _ _⟩
    · have hz : z ∈ cluster (fun e => if e ∈ b then false else ω e) y := by
        refine Relation.ReflTransGen.single ⟨hne, ?_⟩
        dsimp only
        simp only [hmem, ↓reduceIte]
        exact hopen
      have hy : y ∈ cluster (fun e => if e ∈ b then false else ω e) z :=
        (mem_cluster_comm _ _ _).1 hz
      exact ⟨j, hj, cl_trans hy hjy⟩

/-- Pivotal bonds strictly inside a cut-free window of the path lie in the piece. -/
theorem window_mem_piece (P : PathData ω u v) (b : Finset Bond) {x : Fin 6 → ℤ} {j a a' : ℕ}
    (hjx : P.v j ∈ cluster (fun e => if e ∈ b then false else ω e) x)
    (haj : a ≤ j) (hja : j ≤ a') (ha' : a' ≤ P.m)
    (hno : ∀ n, a ≤ n → n < a' → ∀ e ∈ b, ¬ IsStep P e n) {f : Bond}
    (hf : f ∈ pivotalBonds ω u v) (h1 : a ≤ ixOf P f) (h2 : ixOf P f < a') :
    ∀ y ∈ f.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x := by
  have hk : ∀ k, a ≤ k → k ≤ a' → P.v k ∈ cluster (fun e => if e ∈ b then false else ω e) x := by
    intro k hk1 hk2
    by_cases hjk : j ≤ k
    · exact cl_trans hjx (chain_close P b hjk (by omega)
        (fun n hn hn' e he => hno n (by omega) (by omega) e he))
    · have := chain_close P b (show k ≤ j by omega) (by omega)
        (fun n hn hn' e he => hno n (by omega) (by omega) e he)
      exact cl_trans hjx ((mem_cluster_comm _ _ _).1 this)
  have hst := (isStep_ixOf P hf).2
  intro y hy
  rw [hst] at hy
  rcases Sym2.mem_iff.1 hy with rfl | rfl
  · exact hk _ h1 (by omega)
  · exact hk _ (by omega) (by omega)

/-- A cut set with a short piece lies in the family of cut sets with a boundary bond among
the first few pivotals after the previous cut, or among the last few pivotals. -/
theorem mem_family (P : PathData ω u v) (hfin : (pivotalBonds ω u v).Finite)
    {b : Finset Bond} (hb : ∀ e ∈ b, e ∈ pivotalBonds ω u v) (hne : b.Nonempty)
    {x : Fin 6 → ℤ} (hx : x ∈ cluster ω u) {T : ℕ}
    (hlen : {e | e ∈ pivotalBonds ω u v ∧
      ∀ y ∈ e.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.ncard < T) :
    b ∈ family hfin.toFinset (ixOf P) T P.m (b.card - 1) := by
  have hbp : ∀ e ∈ b, e ∈ hfin.toFinset := fun e he => hfin.mem_toFinset.2 (hb e he)
  obtain ⟨j, hj, hjx⟩ := exists_path_vertex P b hb hx
  have cnt : ∀ a a', a ≤ j → j ≤ a' → a' ≤ P.m →
      (∀ n, a ≤ n → n < a' → ∀ e ∈ b, ¬ IsStep P e n) →
      ∀ S : Finset Bond, (∀ f ∈ S, f ∈ hfin.toFinset ∧ a ≤ ixOf P f ∧ ixOf P f < a') →
        S.card < T := by
    intro a a' haj hja ha' hno S hS
    have hsub : (↑S : Set Bond) ⊆ {e | e ∈ pivotalBonds ω u v ∧
        ∀ y ∈ e.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x} := by
      intro f hf
      obtain ⟨h0, h1, h2⟩ := hS f hf
      have hf' := hfin.mem_toFinset.1 h0
      exact ⟨hf', window_mem_piece P b hjx haj hja ha' hno hf' h1 h2⟩
    have hfinl : {e | e ∈ pivotalBonds ω u v ∧
        ∀ y ∈ e.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.Finite :=
      hfin.subset fun e he => he.1
    have := Set.ncard_le_ncard hsub hfinl
    rw [Set.ncard_coe_finset] at this
    omega
  have fin : ∀ e ∈ b, e ∈ candidates hfin.toFinset (ixOf P) T P.m (b.erase e) →
      b ∈ family hfin.toFinset (ixOf P) T P.m (b.card - 1) := by
    intro e he hc
    refine Finset.mem_biUnion.2 ⟨b.erase e, Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
      Finset.mem_image.2 ⟨e, hc, Finset.insert_erase he⟩⟩
    · exact (Finset.erase_subset _ _).trans fun e he => hbp e he
    · exact Finset.card_erase_of_mem he
  by_cases hH : (b.filter fun e => j ≤ ixOf P e).Nonempty
  · obtain ⟨e1, he1, hmin⟩ := Finset.exists_min_image _ (ixOf P) hH
    obtain ⟨he1b, hje1⟩ := Finset.mem_filter.1 he1
    have hst1 := isStep_ixOf P (hb e1 he1b)
    refine fin e1 he1b (Finset.mem_union_right _ (Finset.mem_biUnion.2 ?_))
    by_cases hL : (b.filter fun e => ixOf P e < j).Nonempty
    · obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image _ (ixOf P) hL
      obtain ⟨he0b, hje0⟩ := Finset.mem_filter.1 he0
      have hno : ∀ n, ixOf P e0 + 1 ≤ n → n < ixOf P e1 → ∀ e ∈ b, ¬ IsStep P e n := by
        intro n hn1 hn2 e he hst
        have hn := ixOf_eq P hst
        by_cases hnj : n < j
        · have := hmax e (Finset.mem_filter.2 ⟨he, by omega⟩)
          omega
        · have := hmin e (Finset.mem_filter.2 ⟨he, by omega⟩)
          omega
      refine ⟨ixOf P e0 + 1, Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨e0, Finset.mem_erase.2 ⟨?_, he0b⟩, rfl⟩), ?_⟩
      · intro h
        subst h
        omega
      · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hbp e1 he1b, by omega⟩, ?_⟩
        refine cnt (ixOf P e0 + 1) (ixOf P e1) (by omega) hje1 hst1.1.le hno _ ?_
        intro f hf
        obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 hf
        obtain ⟨hf3, hf4⟩ := Finset.mem_filter.1 hf1
        exact ⟨hf3, hf4, hf2⟩
    · have hno : ∀ n, 0 ≤ n → n < ixOf P e1 → ∀ e ∈ b, ¬ IsStep P e n := by
        intro n _ hn2 e he hst
        have hn := ixOf_eq P hst
        by_cases hnj : n < j
        · exact hL ⟨e, Finset.mem_filter.2 ⟨he, by omega⟩⟩
        · have := hmin e (Finset.mem_filter.2 ⟨he, by omega⟩)
          omega
      refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hbp e1 he1b, Nat.zero_le _⟩, ?_⟩
      refine cnt 0 (ixOf P e1) (Nat.zero_le _) hje1 hst1.1.le hno _ ?_
      intro f hf
      obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 hf
      obtain ⟨hf3, hf4⟩ := Finset.mem_filter.1 hf1
      exact ⟨hf3, hf4, hf2⟩
  · obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image b (ixOf P) hne
    have hjlt : ∀ e ∈ b, ixOf P e < j := by
      intro e he
      by_contra h
      exact hH ⟨e, Finset.mem_filter.2 ⟨he, by omega⟩⟩
    have hno : ∀ n, ixOf P e0 + 1 ≤ n → n < P.m → ∀ e ∈ b, ¬ IsStep P e n := by
      intro n hn1 hn2 e he hst
      have hn := ixOf_eq P hst
      have := hmax e he
      omega
    refine fin e0 he0 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hbp e0 he0, ?_⟩))
    refine cnt (ixOf P e0 + 1) P.m (by have := hjlt e0 he0; omega) hj le_rfl hno _ ?_
    intro f hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 hf
    have hf2' : P.m - ixOf P f < P.m - ixOf P e0 := hf2
    have hfp := hfin.mem_toFinset.1 hf1
    have h1 := ixOf_lt P hfp
    have h2 := ixOf_lt P (hb e0 he0)
    exact ⟨hf1, by omega, h1⟩

/-- The number of cut sets of `k + 1` pivotal bonds with a piece containing fewer than `T`
pivotal bonds is at most `N ^ k * ((k + 2) * T)`, where `N` is the number of pivotal bonds. -/
theorem cut_count_le (hv : v ∈ cluster ω u) (k T : ℕ)
    (W : Finset Bond → (Fin 6 → ℤ) → Prop) :
    {b : Finset Bond | (b.card = k + 1 ∧ (b : Set Bond) ⊆ pivotalBonds ω u v) ∧
      ∃ x ∈ cluster ω u, W b x ∧
        {e | e ∈ pivotalBonds ω u v ∧
          ∀ y ∈ e.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.ncard < T}.ncard ≤
      pivotalDist ω u v ^ k * ((k + 2) * T) := by
  obtain ⟨P⟩ := exists_pathData hv
  have hfin := pivotalBonds_finite hv
  have hsub : {b : Finset Bond | (b.card = k + 1 ∧ (b : Set Bond) ⊆ pivotalBonds ω u v) ∧
      ∃ x ∈ cluster ω u, W b x ∧
        {e | e ∈ pivotalBonds ω u v ∧
          ∀ y ∈ e.1, y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.ncard < T} ⊆
      ↑(family hfin.toFinset (ixOf P) T P.m k) := by
    rintro b ⟨⟨hc, hs⟩, x, hx, -, hlen⟩
    have hne : b.Nonempty := by
      rw [← Finset.card_pos]; omega
    have := mem_family P hfin (fun e he => hs he) hne hx hlen
    rw [show b.card - 1 = k by omega] at this
    exact this
  have hp : hfin.toFinset.card = pivotalDist ω u v := by
    rw [pivotalDist, Set.ncard_eq_toFinset_card _ hfin]
  calc _ ≤ (family hfin.toFinset (ixOf P) T P.m k).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ hfin.toFinset.card ^ k * ((k + 2) * T) :=
        family_card (fun e he f hf h => ixOf_injOn P (hfin.mem_toFinset.1 he)
          (hfin.mem_toFinset.1 hf) h)
          (fun e he => ixOf_lt P (hfin.mem_toFinset.1 he)) T k
    _ = _ := by rw [hp]

end path

end Auxiliary2117
end Z6

end
