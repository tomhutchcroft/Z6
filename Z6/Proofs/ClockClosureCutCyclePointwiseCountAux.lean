module

public import Mathlib
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux2
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.PathContactPivotalSubsetBijection

/-!
# Pivotal pieces of a chain

Chains of clusters joined by chosen pivotal bonds: the pivotal bonds of one piece between its
entry and exit labels in the closed configuration are the unchosen pivotal bonds of the whole
chain inside the piece; the full chain of all pivotal bonds gives the rank key of a pivotal bond
and the chain position of a vertex.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

theorem b1b_bij : Auxiliary556.Bijection :=
  path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ h => pivotal_path_order h)

section chain

variable {d : ℕ} {η : Bond → Bool} {A : Auxiliary556.Tuple (d + 1)} {p : Fin d → Bond}

theorem b1b_same (c : Chain η A p) {i j : Fin (d + 1)} {x : Site} (hi : x ∈ A i)
    (hj : x ∈ A j) : i = j := Auxiliary556.same c.valid hi hj

theorem b1b_rigid (c : Chain η A p) : Function.Injective p := Auxiliary556.rigid c.valid c.fits

theorem b1b_joined (c : Chain η A p) {x : Site} (hx : x ∈ A 0) :
    cluster η x = (pathUnion A : Set Site) := Auxiliary556.joined c.valid hx c.fits c.open_

/-- The pivotal bonds of one piece between its entry and exit labels, in the closed
configuration, are the unchosen pivotal bonds of the whole chain inside the piece. -/
theorem b1b_pivot_iff (c : Chain η A p) {x y : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    {m : Fin (d + 1)} {a b : Site} (ha : a ∈ A m)
    (hen : (m.val = 0 ∧ a = x) ∨ ∃ j : Fin d, j.succ = m ∧ ∃ u ∈ A j.castSucc,
      (p j).val = s(u, a))
    (hex : (m = Fin.last d ∧ b = y) ∨ ∃ k : Fin d, k.castSucc = m ∧ ∃ w ∈ A k.succ,
      (p k).val = s(b, w))
    {e : Bond} (he : e ∉ Finset.univ.image p) (hem : ∀ s ∈ e.val, s ∈ A m) :
    b ∉ cluster (Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false) a ↔
      y ∉ cluster (Function.update η e false) x := by
  constructor
  · intro hbD hyC
    set D := cluster (Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false) a
      with hD
    let T : Set Site := {s | ∃ i : Fin (d + 1), i.val < m.val ∧ s ∈ A i} ∪ D
    have hDm : ∀ s ∈ D, s ∈ A m := by
      intro s hs
      have : s ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a :=
        cluster_mono (fun f => by
          by_cases hf : f = e
          · subst hf; simp
          · simp [Function.update_of_ne hf]) a hs
      have h2 : s ∈ (A m : Set Site) := by
        rw [Auxiliary556.component (c.valid.2 m) ha]
        exact this
      exact_mod_cast h2
    have hsub : cluster (Function.update η e false) x ⊆ T := by
      refine cluster_subset T ?_ ?_
      · rcases hen with ⟨_, rfl⟩ | ⟨j, hj, _⟩
        · exact Or.inr (mem_cluster_self _ _)
        · exact Or.inl ⟨0, by rw [← hj]; simp, hx⟩
      intro s t hs hne hf
      have hne' : (⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := by
        intro hh; rw [hh] at hf; simp at hf
      have hf' : η ⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        rwa [Function.update_of_ne hne'] at hf
      rcases hs with ⟨i, hi, hsi⟩ | hsD
      · rcases step c.valid c.fits hne hf' hsi with ht | ⟨m', hm', hcase⟩
        · exact Or.inl ⟨i, hi, ht.1⟩
        · rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
          · by_cases hsm : m'.succ = m
            · rcases hen with ⟨hm0, _⟩ | ⟨j, hj, u, hu, hja⟩
              · exfalso
                simp only [Fin.val_castSucc] at hi
                omega
              · have hmj : m' = j := Fin.succ_injective _ (hsm.trans hj.symm)
                subst hmj
                have heq : s(s, t) = s(u, a) := hm'.symm.trans hja
                rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
                · exact Or.inr (mem_cluster_self _ _)
                · subst h1
                  have := congrArg Fin.val (Auxiliary556.same c.valid hsi (hsm ▸ ha))
                  simp at this
            · refine Or.inl ⟨m'.succ, ?_, ht⟩
              have : m'.succ.val ≠ m.val := fun h => hsm (Fin.ext h)
              simp only [Fin.val_succ, Fin.val_castSucc] at hi this ⊢
              omega
          · exact Or.inl ⟨m'.castSucc, by
              simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; omega, ht⟩
      · have hsm := hDm s hsD
        rcases step c.valid c.fits hne hf' hsm with ht | ⟨m', hm', hcase⟩
        · refine Or.inr ?_
          refine Relation.ReflTransGen.tail hsD ⟨hne, ?_⟩
          rw [Function.update_of_ne hne']
          simp only [Auxiliary107.setBonds, ht.2, ite_false]
          exact hf'
        · rcases hcase with ⟨hmk, ht⟩ | ⟨hmk, ht⟩
          · rcases hex with ⟨hml, _⟩ | ⟨k, hk, w, hw, hkb⟩
            · exfalso
              have := congrArg Fin.val (hmk.symm.trans hml)
              simp at this
              omega
            · have hkm : k = m' := Fin.castSucc_injective _ (hk.trans hmk)
              subst hkm
              have heq : s(s, t) = s(b, w) := hm'.symm.trans hkb
              rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
              · exact absurd hsD hbD
              · subst h1
                have := congrArg Fin.val (hk.trans (Auxiliary556.same c.valid hsm hw))
                simp at this
          · exact Or.inl ⟨m'.castSucc, by rw [hmk]; simp, ht⟩
    have hyT := hsub hyC
    rcases hyT with ⟨i, hi, hyi⟩ | hyD
    · have := congrArg Fin.val (Auxiliary556.same c.valid hyi hy)
      simp at this
      have := m.isLt
      omega
    · have hym := hDm y hyD
      have hml : m = Fin.last d := Auxiliary556.same c.valid hym hy
      rcases hex with ⟨_, rfl⟩ | ⟨k, hk, _⟩
      · exact hbD hyD
      · have := congrArg Fin.val (hk.trans hml)
        simp at this
        omega
  · intro hyn hbD
    have haC : a ∈ cluster (Function.update η e false) x := by
      rcases hen with ⟨_, rfl⟩ | ⟨j, hj, u, hu, hja⟩
      · exact mem_cluster_self _ _
      · have hlt : j.castSucc.val < m.val := by rw [← hj]; simp
        have hC := before_side c he hem hx j.castSucc hlt
        exact cross' c he j hu (hj ▸ ha) hja hC
    have hbC : b ∈ cluster (Function.update η e false) x := by
      have h1 : b ∈ cluster (Function.update η e false) a :=
        cluster_mono (upd_closed_le e) a hbD
      rw [cluster_eq_of_mem haC] at h1
      exact h1
    rcases hex with ⟨_, rfl⟩ | ⟨k, hk, w, hw, hkb⟩
    · exact hyn hbC
    · have hb : b ∈ A k.castSucc := by
        rw [hk]
        have h2 : b ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a :=
          cluster_mono (fun f => by
            by_cases hf : f = e
            · subst hf; simp
            · simp [Function.update_of_ne hf]) a hbD
        have h3 : b ∈ (A m : Set Site) := by
          rw [Auxiliary556.component (c.valid.2 m) ha]; exact h2
        exact_mod_cast h3
      exact far_not c he (m := k) (fun s hs => hk ▸ hem s hs) hy hyn hb hw hkb hbC

/-- The pivotal bonds of a piece in the closed configuration. -/
theorem b1b_piece_piv (c : Chain η A p) {x y : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    {m : Fin (d + 1)} {a b : Site} (ha : a ∈ A m) (hb : b ∈ A m)
    (hen : (m.val = 0 ∧ a = x) ∨ ∃ j : Fin d, j.succ = m ∧ ∃ u ∈ A j.castSucc,
      (p j).val = s(u, a))
    (hex : (m = Fin.last d ∧ b = y) ∨ ∃ k : Fin d, k.castSucc = m ∧ ∃ w ∈ A k.succ,
      (p k).val = s(b, w)) :
    pivotalBonds (Auxiliary107.setBonds (Finset.univ.image p) false η) a b =
      {e | e ∈ pivotalBonds η x y ∧ e ∉ Finset.univ.image p ∧ ∀ s ∈ e.val, s ∈ A m} := by
  ext e
  constructor
  · rintro ⟨hopen, hba, hnot⟩
    have hEe : e ∉ Finset.univ.image p := by
      intro h; simp only [Auxiliary107.setBonds, h, ite_true] at hopen; exact absurd hopen (by simp)
    have hηe : η e = true := by simpa only [Auxiliary107.setBonds, hEe, ite_false] using hopen
    have hem : ∀ s ∈ e.val, s ∈ A m := closed_pivot_inside c ha ⟨hopen, hba, hnot⟩
    have hyc : y ∈ cluster η x := by
      rw [b1b_joined c hx]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hy)
    exact ⟨⟨hηe, hyc, (b1b_pivot_iff c hx hy ha hen hex hEe hem).mp hnot⟩, hEe, hem⟩
  · rintro ⟨hpiv, hEe, hem⟩
    refine ⟨?_, ?_, (b1b_pivot_iff c hx hy ha hen hex hEe hem).mpr hpiv.2.2⟩
    · simp only [Auxiliary107.setBonds, hEe, ite_false]; exact hpiv.1
    · have : b ∈ (A m : Set Site) := by exact_mod_cast hb
      rw [Auxiliary556.component (c.valid.2 m) ha] at this
      exact this

/-- A chosen bond separates the root from a vertex exactly when it lies before its piece. -/
theorem b1b_piv_chain (c : Chain η A p) {x u : Site} (hx : x ∈ A 0) {t : Fin (d + 1)}
    (hu : u ∈ A t) (j : Fin d) : p j ∈ pivotalBonds η x u ↔ j.val < t.val := by
  have hside := side_chain c.valid c.fits c.open_ hx j
  have hopen : η (p j) = true := c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
  have huc : u ∈ cluster η x := by
    rw [b1b_joined c hx]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hu)
  change (η (p j) = true ∧ u ∈ cluster η x ∧ u ∉ cluster (Function.update η (p j) false) x) ↔ _
  rw [hside]
  constructor
  · rintro ⟨-, -, h⟩
    by_contra h'
    exact h ⟨t, by omega, hu⟩
  · intro h
    refine ⟨hopen, huc, ?_⟩
    rintro ⟨i, hi, hui⟩
    have := congrArg Fin.val (b1b_same c hui hu)
    omega

/-- The finite set of the first `t` chosen bonds. -/
theorem b1b_card_first (c : Chain η A p) (t : ℕ) (ht : t ≤ d) :
    (((Finset.univ : Finset (Fin d)).filter fun j => j.val < t).image p).card = t := by
  rw [Finset.card_image_of_injective _ (b1b_rigid c)]
  exact card_filter_lt d t ht

end chain

/-- Two configurations that agree on the bonds touching a set containing the cluster of `z`
have the same cluster of `z`. -/
theorem b1b_cluster_agree {ω ω' : Bond → Bool} {S : Set Site} {z : Site}
    (hS : cluster ω z ⊆ S) (hag : ∀ e : Bond, (∃ a ∈ S, a ∈ e.val) → ω e = ω' e) :
    cluster ω' z = cluster ω z := by
  apply Set.Subset.antisymm
  · intro y hy
    induction hy with
    | refl => exact mem_cluster_self _ _
    | @tail a b' _ hab ih =>
      obtain ⟨hne, ho⟩ := hab
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      rw [hag _ ⟨a, hS ih, Sym2.mem_mk_left a b'⟩]
      exact ho
  · intro y hy
    induction hy with
    | refl => exact mem_cluster_self _ _
    | @tail a b' ha hab ih =>
      obtain ⟨hne, ho⟩ := hab
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      rw [← hag _ ⟨a, hS ha, Sym2.mem_mk_left a b'⟩]
      exact ho

/-- An open bond with one endpoint in a cluster has both endpoints in it. -/
theorem b1b_open_ends {ω : Bond → Bool} {z : Site} {e : Bond} (ho : ω e = true)
    {a : Site} (ha : a ∈ e.val) (haz : a ∈ cluster ω z) : ∀ s ∈ e.val, s ∈ cluster ω z := by
  obtain ⟨v, hv⟩ := e
  induction v using Sym2.ind with
  | _ a1 b1 =>
    have hab : a1 ≠ b1 := fun h => hv (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have ho1 : ω ⟨s(a1, b1), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true := ho
    have ho2 : ω ⟨s(b1, a1), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ = true := by
      rw [show (⟨s(b1, a1), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) =
        ⟨s(a1, b1), Sym2.mk_isDiag_iff.not.mpr hab⟩ from Subtype.ext Sym2.eq_swap]
      exact ho1
    intro s hs
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hs with rfl | rfl
    · exact haz
    · exact Relation.ReflTransGen.tail haz ⟨hab, ho1⟩
    · exact Relation.ReflTransGen.tail haz ⟨hab.symm, ho2⟩
    · exact haz

/-- Pivotal bonds inside a finite cluster are read from the open bonds inside it. -/
theorem b1b_internal_piv {cfg : Bond → Bool} {F : Finset Site} {b : Site}
    (hF : cluster cfg b = (F : Set Site)) (u : Site) :
    pivotalBonds (fun e => decide (e ∈ (TreeWitnesses.toBonds F.sym2).filter
      fun e => cfg e = true)) b u = pivotalBonds cfg b u := by
  set ω' : Bond → Bool := fun e => decide (e ∈ (TreeWitnesses.toBonds F.sym2).filter
      fun e => cfg e = true) with hω'
  have hag : ∀ e : Bond, (∃ a ∈ (F : Set Site), a ∈ e.val) → cfg e = ω' e := by
    rintro e ⟨a, haF, hae⟩
    by_cases ho : cfg e = true
    · have hall := b1b_open_ends ho hae (hF ▸ haF)
      have hmem : e ∈ (TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true := by
        refine Finset.mem_filter.mpr ⟨TreeWitnesses.mem_toBonds.mpr ?_, ho⟩
        refine Finset.mem_sym2_iff.mpr fun s hs => ?_
        have := hall s hs
        rw [hF] at this
        exact_mod_cast this
      simp only [hω', hmem, decide_true, ho]
    · have hf : cfg e = false := by simpa using ho
      simp [hω', hf]
  have hupd : ∀ (f : Bond) (e : Bond), (∃ a ∈ (F : Set Site), a ∈ e.val) →
      Function.update cfg f false e = Function.update ω' f false e := by
    intro f e he
    by_cases hef : e = f
    · subst hef; simp
    · rw [Function.update_of_ne hef, Function.update_of_ne hef]; exact hag e he
  have hsub : ∀ f, cluster (Function.update cfg f false) b ⊆ (F : Set Site) := by
    intro f
    rw [← hF]
    exact cluster_mono (fun g => by
      by_cases hg : g = f
      · subst hg; simp
      · simp [Function.update_of_ne hg]) b
  have hc0 : cluster ω' b = cluster cfg b := b1b_cluster_agree hF.le hag
  have hc1 : ∀ f, cluster (Function.update ω' f false) b =
      cluster (Function.update cfg f false) b := fun f => b1b_cluster_agree (hsub f) (hupd f)
  ext e
  change (ω' e = true ∧ u ∈ cluster ω' b ∧ u ∉ cluster (Function.update ω' e false) b) ↔
    (cfg e = true ∧ u ∈ cluster cfg b ∧ u ∉ cluster (Function.update cfg e false) b)
  rw [hc0, hc1]
  by_cases ht : ∃ a ∈ (F : Set Site), a ∈ e.val
  · rw [hag e ht]
  · have heq : cluster (Function.update cfg e false) b = cluster cfg b := by
      refine b1b_cluster_agree (S := (F : Set Site)) hF.le fun f hf => ?_
      by_cases hfe : f = e
      · subst hfe; exact absurd hf ht
      · rw [Function.update_of_ne hfe]
    rw [heq]
    tauto

section full

variable {cfg : Bond → Bool} {b c : Site}

/-- The full chain of all pivotal bonds from `b` to `c`. -/
theorem b1b_full (hc : c ∈ cluster cfg b) (hfin : (cluster cfg b).Finite) :
    ∃ (B : Auxiliary556.Tuple (pivotalDist cfg b c + 1)) (q : Fin (pivotalDist cfg b c) → Bond),
      Chain cfg B q ∧ b ∈ B 0 ∧ c ∈ B (Fin.last _) ∧
        Set.range q = pivotalBonds cfg b c := by
  have hPf := pivotalBonds_finite hc
  have hN : pivotalDist cfg b c = hPf.toFinset.card := Set.ncard_eq_toFinset_card _ hPf
  obtain ⟨-, bw⟩ := b1b_bij cfg hfin.toFinset b c hfin.coe_toFinset.symm
    (hfin.mem_toFinset.mpr hc) (pivotalDist cfg b c)
  obtain ⟨⟨B, q⟩, hq, -⟩ := bw hPf.toFinset hN.symm (by simp)
  obtain ⟨-, hi, hv, hb, hc', hE, -, hp⟩ := hq
  refine ⟨B, q, ⟨?_, fun j => (hp j).2, ?_⟩, hb, hc', ?_⟩
  · rw [← hE]; exact ⟨hi, hv⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact (hp j).1
  · ext e
    have : e ∈ hPf.toFinset ↔ e ∈ Finset.univ.image q := by rw [hE]
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and] at this
    exact ⟨fun ⟨j, hj⟩ => this.mpr ⟨j, hj⟩, fun h => this.mp h⟩

/-- The rank key of a pivotal bond: the number of pivotal bonds before it. -/
@[expose] def b1b_key (cfg : Bond → Bool) (b c : Site) (e : Bond) : ℕ :=
  (pivotalBonds cfg b c ∩ {e' | kap cfg b e' < kap cfg b e}).ncard

/-- The chain position of a vertex: the number of pivotal bonds separating it from `b`. -/
@[expose] def b1b_cpos (cfg : Bond → Bool) (b c u : Site) : ℕ :=
  (pivotalBonds cfg b c ∩ pivotalBonds cfg b u).ncard

variable {N : ℕ} {B : Auxiliary556.Tuple (N + 1)} {q : Fin N → Bond}

theorem b1b_key_full (cq : Chain cfg B q) (hb : b ∈ B 0)
    (hr : Set.range q = pivotalBonds cfg b c) (j : Fin N) : b1b_key cfg b c (q j) = j.val := by
  have hset : pivotalBonds cfg b c ∩ {e' | kap cfg b e' < kap cfg b (q j)} =
      ↑(((Finset.univ : Finset (Fin N)).filter fun i => i.val < j.val).image q) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨he, hk⟩
      rw [← hr] at he
      obtain ⟨i, rfl⟩ := he
      refine ⟨i, ?_, rfl⟩
      by_contra hij
      rcases (Nat.lt_or_ge j.val i.val) with h | h
      · exact absurd (kap_chain_lt cq hb h) (by omega)
      · have : i = j := Fin.ext (by omega)
        subst this; omega
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hr ▸ ⟨i, rfl⟩, kap_chain_lt cq hb hi⟩
  unfold b1b_key
  rw [hset, Set.ncard_coe_finset, b1b_card_first cq j.val j.isLt.le]

theorem b1b_cpos_full (cq : Chain cfg B q) (hb : b ∈ B 0)
    (hr : Set.range q = pivotalBonds cfg b c) {u : Site} {t : Fin (N + 1)} (hu : u ∈ B t) :
    b1b_cpos cfg b c u = t.val := by
  have hset : pivotalBonds cfg b c ∩ pivotalBonds cfg b u =
      ↑(((Finset.univ : Finset (Fin N)).filter fun i => i.val < t.val).image q) := by
    ext e
    simp only [Set.mem_inter_iff, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨he, hu'⟩
      rw [← hr] at he
      obtain ⟨i, rfl⟩ := he
      exact ⟨i, (b1b_piv_chain cq hb hu i).mp hu', rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hr ▸ ⟨i, rfl⟩, (b1b_piv_chain cq hb hu i).mpr hi⟩
  unfold b1b_cpos
  rw [hset, Set.ncard_coe_finset, b1b_card_first cq t.val (by omega)]

end full

end
end ClockClosureCutCycleIdentification
end Z6
