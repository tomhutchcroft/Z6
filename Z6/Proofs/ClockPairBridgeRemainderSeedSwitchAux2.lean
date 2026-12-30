module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux

/-! # Chain topology of a pivotal tuple -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

variable {d : ℕ} {η : Bond → Bool} {A : Auxiliary556.Tuple (d + 1)} {p : Fin d → Bond}

/-- Every open bond from a site of a piece stays in the piece or is a chain bond. -/
theorem step (hv : Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.valid A)
    (hp : ∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b))
    {i : Fin (d + 1)} {a b : Site} (hne : a ≠ b)
    (hf : η ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true) (ha : a ∈ A i) :
    (b ∈ A i ∧ (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∉ Finset.univ.image p) ∨
      ∃ m : Fin d, (p m).val = s(a, b) ∧
      ((i = m.castSucc ∧ b ∈ A m.succ) ∨ (i = m.succ ∧ b ∈ A m.castSucc)) := by
  by_cases hm : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∈ Finset.univ.image p
  · right
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hm
    obtain ⟨u, hu, w, hw, hf'⟩ := hp m
    have heq : s(a, b) = s(u, w) := (congrArg Subtype.val hm.symm).trans hf'
    refine ⟨m, hf'.trans heq.symm, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨Auxiliary556.same hv ha hu, hw⟩
    · exact .inr ⟨Auxiliary556.same hv ha hw, hu⟩
  · left
    refine ⟨?_, hm⟩
    change b ∈ (A i : Set Site)
    rw [Auxiliary556.component (hv.2 _) ha]
    exact Relation.ReflTransGen.single ⟨hne, by simp only [Auxiliary107.setBonds, hm, ite_false]; exact hf⟩

/-- A set containing the root and closed under open bonds contains the cluster. -/
theorem cluster_subset {ω : Bond → Bool} {x : Site} (S : Set Site) (hx : x ∈ S)
    (h : ∀ a b : Site, a ∈ S → ∀ hne : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true → b ∈ S) : cluster ω x ⊆ S := by
  intro y hy
  induction hy with
  | refl => exact hx
  | tail _ hab ih => obtain ⟨hne, ho⟩ := hab; exact h _ _ ih hne ho

theorem closed_le_update (j : Fin d) :
    Auxiliary107.setBonds (Finset.univ.image p) false η ≤ Function.update η (p j) false := by
  intro e
  by_cases h : e = p j
  · subst h; simp [Auxiliary107.setBonds]
  · rw [Function.update_of_ne h]
    simp only [Auxiliary107.setBonds]
    split <;> simp

/-- The pieces up to a given position. -/
@[expose] def upTo (A : Auxiliary556.Tuple (d + 1)) (j : ℕ) : Set Site :=
  {s | ∃ i : Fin (d + 1), i.val ≤ j ∧ s ∈ A i}

theorem side_chain (hv : Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.valid A)
    (hp : ∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b))
    (ho : ∀ e ∈ Finset.univ.image p, η e = true) {x : Site} (hx : x ∈ A 0) (j : Fin d) :
    cluster (Function.update η (p j) false) x = upTo A j.val := by
  have hrig : Function.Injective p := Auxiliary556.rigid hv hp
  apply Set.Subset.antisymm
  · refine cluster_subset _ ⟨0, by simp, hx⟩ ?_
    rintro a b ⟨i, hij, hai⟩ hne hf
    have hne' : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ p j := by
      intro h; rw [h] at hf; simp at hf
    have hf' : η ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
      rwa [Function.update_of_ne hne'] at hf
    rcases step hv hp hne hf' hai with hb | ⟨m, hm, hcase⟩
    · exact ⟨i, hij, hb.1⟩
    · have hmj : m ≠ j := by
        rintro rfl
        exact hne' (Subtype.ext hm.symm)
      have hmj' : m.val ≠ j.val := fun h => hmj (Fin.ext h)
      rcases hcase with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact ⟨m.succ, by simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢; omega, hb⟩
      · exact ⟨m.castSucc, by simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢; omega, hb⟩
  · have hle := closed_le_update (η := η) (p := p) j
    have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → n ≤ j.val →
        (A i : Set Site) ⊆ cluster (Function.update η (p j) false) x := by
      intro n
      induction n with
      | zero =>
        intro i hi _
        have : i = 0 := Fin.ext hi
        subst this
        rw [Auxiliary556.component (hv.2 0) hx]
        exact cluster_mono hle x
      | succ n ih =>
        intro i hi hn
        have hlt : n < d := by have := j.isLt; omega
        let m : Fin d := ⟨n, hlt⟩
        have hmj : m ≠ j := by
          intro h; have := congrArg Fin.val h; simp [m] at this; omega
        have hi' : i = m.succ := Fin.ext (by simp [m, hi])
        subst hi'
        obtain ⟨u, hu, w, hw, hf⟩ := hp m
        have hu' : u ∈ cluster (Function.update η (p j) false) x := ih m.castSucc (by simp [m]) (by omega) hu
        have hne : u ≠ w := by
          intro h
          have := congrArg Fin.val (Auxiliary556.same hv hu (h ▸ hw : u ∈ A m.succ))
          simp at this
        have hopen : Function.update η (p j) false ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
          have hb : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p m := Subtype.ext hf.symm
          rw [hb, Function.update_of_ne (fun h => hmj (hrig h))]
          exact ho _ (Finset.mem_image_of_mem p (Finset.mem_univ m))
        have hw' : w ∈ cluster (Function.update η (p j) false) x :=
          Relation.ReflTransGen.tail hu' ⟨hne, hopen⟩
        rw [Auxiliary556.component (hv.2 _) hw, ← cluster_eq_of_mem hw']
        exact cluster_mono hle w
    rintro s ⟨i, hij, hs⟩
    exact key i.val i rfl hij hs

/-- Removing a bond with no endpoint in a cluster does not change the cluster. -/
theorem cluster_update_of_avoid {ω : Bond → Bool} {a : Site} {e : Bond}
    (h : ∀ s ∈ cluster ω a, s ∉ e.val) :
    cluster (Function.update ω e false) a = cluster ω a := by
  apply Set.Subset.antisymm
  · exact cluster_mono (fun f => by
      by_cases hf : f = e
      · subst hf; simp
      · simp [Function.update_of_ne hf]) a
  · intro t ht
    induction ht with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s t hs hst ih =>
      obtain ⟨hne, ho⟩ := hst
      have hne' : (⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := by
        intro hh
        exact h s hs (by rw [← hh]; simp)
      refine ih.tail ⟨hne, ?_⟩
      rw [Function.update_of_ne hne']
      exact ho

/-- The pieces other than the one holding an unchosen bond stay connected after removing it. -/
theorem piece_conn (hv : Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.valid A)
    {e : Bond} {i : Fin (d + 1)} (hi : ∀ s ∈ e.val, s ∉ A i) {a : Site} (ha : a ∈ A i) :
    (A i : Set Site) ⊆ cluster (Function.update η e false) a := by
  have hle : Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false ≤
      Function.update η e false := by
    intro f
    by_cases hf : f = e
    · subst hf; simp
    · rw [Function.update_of_ne hf, Function.update_of_ne hf]
      simp only [Auxiliary107.setBonds]
      split <;> simp
  rw [Auxiliary556.component (hv.2 i) ha]
  have hav : ∀ s ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a, s ∉ e.val := by
    intro s hs hse
    have : s ∈ (A i : Set Site) := by rw [Auxiliary556.component (hv.2 i) ha]; exact hs
    exact hi s hse (by simpa using this)
  rw [← cluster_update_of_avoid hav]
  exact cluster_mono hle a

/-- The hypotheses of a chain: the data of a tuple of pieces joined by open bonds. -/
structure Chain (η : Bond → Bool) (A : Auxiliary556.Tuple (d + 1)) (p : Fin d → Bond) : Prop where
  valid : Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.valid A
  fits : ∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b)
  open_ : ∀ e ∈ Finset.univ.image p, η e = true

theorem piece_avoid (c : Chain η A p) {e : Bond} {m : Fin (d + 1)}
    (hem : ∀ s ∈ e.val, s ∈ A m) {i : Fin (d + 1)} (hi : i ≠ m) :
    ∀ s ∈ e.val, s ∉ A i := fun s hs hsi => hi (Auxiliary556.same c.valid hsi (hem s hs))

/-- Reaching the next piece along an open chain bond. -/
theorem up_reach (c : Chain η A p) {e : Bond} (he : e ∉ Finset.univ.image p)
    {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m) {x : Site} {s0 n : ℕ}
    (hs0 : ∀ i : Fin (d + 1), i.val = s0 → (A i : Set Site) ⊆ cluster (Function.update η e false) x)
    (hav : ∀ j : Fin (d + 1), s0 ≤ j.val → j.val ≤ n → j ≠ m) :
    ∀ i : Fin (d + 1), s0 ≤ i.val → i.val ≤ n →
      (A i : Set Site) ⊆ cluster (Function.update η e false) x := by
  have key : ∀ t : ℕ, ∀ i : Fin (d + 1), i.val = s0 + t → i.val ≤ n →
      (A i : Set Site) ⊆ cluster (Function.update η e false) x := by
    intro t
    induction t with
    | zero => intro i hi _; exact hs0 i (by simpa using hi)
    | succ t ih =>
      intro i hi hn
      have hlt : s0 + t < d := by have := i.isLt; omega
      let j : Fin d := ⟨s0 + t, hlt⟩
      have hij : i = j.succ := Fin.ext (by simp [j, hi]; omega)
      subst hij
      have hC := ih j.castSucc (by simp [j]) (by simp [j]; omega)
      obtain ⟨u, hu, w, hw, hf⟩ := c.fits j
      have hu' := hC hu
      have hne : u ≠ w := by
        intro h
        have := congrArg Fin.val (Auxiliary556.same c.valid hu (h ▸ hw : u ∈ A j.succ))
        simp at this
      have hopen : Function.update η e false ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        have hb : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p j := Subtype.ext hf.symm
        have hne2 : p j ≠ e := fun h => he (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ j))
        rw [hb, Function.update_of_ne hne2]
        exact c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
      have hw' : w ∈ cluster (Function.update η e false) x :=
        Relation.ReflTransGen.tail hu' ⟨hne, hopen⟩
      have hjm : j.succ ≠ m := hav _ (by simp [j]; omega) (by simpa [j] using hn)
      rw [← cluster_eq_of_mem hw']
      exact piece_conn c.valid (piece_avoid c hem hjm) hw
  intro i h1 h2
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h1
  exact key t i ht h2

theorem before_side (c : Chain η A p) {e : Bond} (he : e ∉ Finset.univ.image p)
    {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m) {x : Site} (hx : x ∈ A 0) :
    ∀ i : Fin (d + 1), i.val < m.val → (A i : Set Site) ⊆ cluster (Function.update η e false) x := by
  intro i hi
  refine up_reach c he hem (s0 := 0) (n := m.val - 1) ?_ ?_ i (Nat.zero_le _) (by omega)
  · intro i0 hi0
    have hm0 : i0 = 0 := Fin.ext hi0
    subst hm0
    exact piece_conn (η := η) c.valid (e := e) (piece_avoid c hem
      (fun h => by subst h; simp at hi)) hx
  · intro j _ hj hjm
    subst hjm
    omega

/-- Crossing an open chain bond from a connected piece. -/
theorem cross (c : Chain η A p) {e : Bond} (he : e ∉ Finset.univ.image p) {x : Site} (j : Fin d)
    (hC : (A j.castSucc : Set Site) ⊆ cluster (Function.update η e false) x) :
    ∃ w ∈ A j.succ, w ∈ cluster (Function.update η e false) x := by
  obtain ⟨u, hu, w, hw, hf⟩ := c.fits j
  have hne : u ≠ w := by
    intro h
    have := congrArg Fin.val (Auxiliary556.same c.valid hu (h ▸ hw : u ∈ A j.succ))
    simp at this
  have hopen : Function.update η e false ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
    have hb : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p j := Subtype.ext hf.symm
    have hne2 : p j ≠ e := fun h => he (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ j))
    rw [hb, Function.update_of_ne hne2]
    exact c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
  exact ⟨w, hw, Relation.ReflTransGen.tail (hC hu) ⟨hne, hopen⟩⟩

/-- The endpoint of the next chain bond in the piece of an unchosen pivotal bond is cut off. -/
theorem far_not (c : Chain η A p) {e : Bond} (he : e ∉ Finset.univ.image p)
    {m : Fin d} (hem : ∀ s ∈ e.val, s ∈ A m.castSucc) {x y : Site} (hy : y ∈ A (Fin.last d))
    (hyn : y ∉ cluster (Function.update η e false) x) {u w : Site} (hu : u ∈ A m.castSucc)
    (hw : w ∈ A m.succ) (huw : (p m).val = s(u, w)) :
    u ∉ cluster (Function.update η e false) x := by
  intro hux
  have hne : u ≠ w := by
    intro h
    have := congrArg Fin.val (Auxiliary556.same c.valid hu (h ▸ hw : u ∈ A m.succ))
    simp at this
  have hopen : Function.update η e false ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
    have hb : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p m := Subtype.ext huw.symm
    have hne2 : p m ≠ e := fun h => he (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ m))
    rw [hb, Function.update_of_ne hne2]
    exact c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ m))
  have hwC : w ∈ cluster (Function.update η e false) x := Relation.ReflTransGen.tail hux ⟨hne, hopen⟩
  have hmne : m.succ ≠ m.castSucc := by simp [Fin.ext_iff]
  have hA : (A m.succ : Set Site) ⊆ cluster (Function.update η e false) x := by
    rw [← cluster_eq_of_mem hwC]
    exact piece_conn c.valid (piece_avoid c hem hmne) hw
  refine hyn (up_reach c he hem (s0 := m.val + 1) (n := d) ?_ ?_ (Fin.last d) ?_ (by simp) hy)
  · intro i hi; have : i = m.succ := Fin.ext (by simp [hi]); subst this; exact hA
  · intro j h1 _ hj
    have := congrArg Fin.val hj; simp at this; omega
  · simp

/-- The cluster of the root after removing an unchosen bond lies in the pieces up to its own. -/
theorem side_sub (c : Chain η A p) {e : Bond}
    {m : Fin d} {x : Site} (hx : x ∈ A 0) {u w : Site} (hu : u ∈ A m.castSucc)
    (hw : w ∈ A m.succ) (huw : (p m).val = s(u, w))
    (hun : u ∉ cluster (Function.update η e false) x) :
    cluster (Function.update η e false) x ⊆ upTo A m.castSucc.val := by
  intro t ht
  induction ht with
  | refl => exact ⟨0, by simp, hx⟩
  | @tail s t hs hst ih =>
    obtain ⟨hne, hf⟩ := hst
    have hne' : (⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := by
      intro hh; rw [hh] at hf; simp at hf
    have hf' : η ⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
      rwa [Function.update_of_ne hne'] at hf
    obtain ⟨i, hi, hsi⟩ := ih
    rcases step c.valid c.fits hne hf' hsi with ht | ⟨k, hk, hcase⟩
    · exact ⟨i, hi, ht.1⟩
    · rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
      · by_cases hkm : k = m
        · subst hkm
          have heq : s(s, t) = s(u, w) := hk.symm.trans huw
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
          · exact absurd hs hun
          · subst h1; subst h2
            have := congrArg Fin.val (Auxiliary556.same c.valid hsi hw)
            simp at this
        · refine ⟨k.succ, ?_, ht⟩
          have hk' : k.val ≠ m.val := fun h => hkm (Fin.ext h)
          simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢
          omega
      · exact ⟨k.castSucc, by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; omega, ht⟩

theorem upTo_finite (A : Auxiliary556.Tuple (d + 1)) (j : ℕ) : (upTo A j).Finite := by
  refine (Finset.finite_toSet (pathUnion A)).subset ?_
  rintro s ⟨i, _, hs⟩
  exact Finset.mem_coe.mpr (Auxiliary556.included A i hs)

/-- The ordering key of a bridge: the size of the root side after its removal. -/
@[expose] def kap (η : Bond → Bool) (x : Site) (e : Bond) : ℕ :=
  (cluster (Function.update η e false) x).ncard

theorem kap_chain (c : Chain η A p) {x : Site} (hx : x ∈ A 0) (j : Fin d) :
    kap η x (p j) = (upTo A j.val).ncard := by
  unfold kap
  rw [side_chain c.valid c.fits c.open_ hx j]

theorem kap_chain_lt (c : Chain η A p) {x : Site} (hx : x ∈ A 0) {i j : Fin d}
    (hij : i.val < j.val) : kap η x (p i) < kap η x (p j) := by
  rw [kap_chain c hx, kap_chain c hx]
  refine Set.ncard_lt_ncard ?_ (upTo_finite A _)
  have hsub : upTo A i.val ⊆ upTo A j.val := by
    rintro s ⟨k, hk, hs⟩
    exact ⟨k, by omega, hs⟩
  rw [Set.ssubset_iff_of_subset hsub]
  obtain ⟨u, hu, w, hw, _⟩ := c.fits i
  refine ⟨w, ⟨i.succ, by simp only [Fin.val_succ]; omega, hw⟩, ?_⟩
  rintro ⟨k, hk, hwk⟩
  have := congrArg Fin.val (Auxiliary556.same c.valid hwk hw)
  simp only [Fin.val_succ] at this hk
  omega

theorem side_finite {x : Site} (hfin : (cluster η x).Finite) (e : Bond) :
    (cluster (Function.update η e false) x).Finite :=
  hfin.subset (cluster_mono (fun f => by
    by_cases hf : f = e
    · subst hf; simp
    · simp [Function.update_of_ne hf]) x)

theorem kap_lt_chain (c : Chain η A p) {x : Site} (hx : x ∈ A 0) (hfin : (cluster η x).Finite)
    {e : Bond} (he : e ∉ Finset.univ.image p) {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m)
    {i : Fin d} (hi : i.val < m.val) : kap η x (p i) < kap η x e := by
  rw [kap_chain c hx]
  unfold kap
  refine Set.ncard_lt_ncard ?_ (side_finite hfin e)
  have hsub : upTo A i.val ⊆ cluster (Function.update η e false) x := by
    rintro s ⟨k, hk, hs⟩
    exact before_side c he hem hx k (by omega) hs
  rw [Set.ssubset_iff_of_subset hsub]
  have hm1 : m.val - 1 < d := by have := m.isLt; omega
  let j : Fin d := ⟨m.val - 1, hm1⟩
  have hjc := before_side c he hem hx j.castSucc (by show m.val - 1 < m.val; omega)
  obtain ⟨w, hw, hwC⟩ := cross c he j hjc
  have hjm : j.succ = m := Fin.ext (by simp [j]; omega)
  rw [hjm] at hw
  refine ⟨w, hwC, ?_⟩
  rintro ⟨k, hk, hwk⟩
  have := congrArg Fin.val (Auxiliary556.same c.valid hwk hw)
  omega

theorem kap_gt_chain (c : Chain η A p) {x y : Site} (hx : x ∈ A 0)
    {e : Bond} (he : e ∉ Finset.univ.image p) {m : Fin d} (hem : ∀ s ∈ e.val, s ∈ A m.castSucc)
    (hy : y ∈ A (Fin.last d)) (hyn : y ∉ cluster (Function.update η e false) x)
    {i : Fin d} (hi : m.val ≤ i.val) : kap η x e < kap η x (p i) := by
  rw [kap_chain c hx]
  unfold kap
  refine Set.ncard_lt_ncard ?_ (upTo_finite A _)
  obtain ⟨u, hu, w, hw, huw⟩ := c.fits m
  have hun := far_not c he hem hy hyn hu hw huw
  have hsub := side_sub c (e := e) hx hu hw huw hun
  have hsub' : cluster (Function.update η e false) x ⊆ upTo A i.val := by
    refine hsub.trans ?_
    rintro s ⟨k, hk, hs⟩
    exact ⟨k, by simp only [Fin.val_castSucc] at hk; omega, hs⟩
  rw [Set.ssubset_iff_of_subset hsub']
  exact ⟨u, ⟨m.castSucc, by simp only [Fin.val_castSucc]; omega, hu⟩, hun⟩

/-- Crossing a specific chain bond. -/
theorem cross' (c : Chain η A p) {e : Bond} (he : e ∉ Finset.univ.image p) {x : Site} (j : Fin d)
    {u w : Site} (hu : u ∈ A j.castSucc) (hw : w ∈ A j.succ) (hf : (p j).val = s(u, w))
    (hC : (A j.castSucc : Set Site) ⊆ cluster (Function.update η e false) x) :
    w ∈ cluster (Function.update η e false) x := by
  have hne : u ≠ w := by
    intro h
    have := congrArg Fin.val (Auxiliary556.same c.valid hu (h ▸ hw : u ∈ A j.succ))
    simp at this
  have hopen : Function.update η e false ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
    have hb : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p j := Subtype.ext hf.symm
    have hne2 : p j ≠ e := fun h => he (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ j))
    rw [hb, Function.update_of_ne hne2]
    exact c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
  exact Relation.ReflTransGen.tail (hC hu) ⟨hne, hopen⟩

theorem upd_closed_le (e : Bond) :
    Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false ≤
      Function.update η e false := by
  intro f
  by_cases hf : f = e
  · subst hf; simp
  · rw [Function.update_of_ne hf, Function.update_of_ne hf]
    simp only [Auxiliary107.setBonds]
    split <;> simp

theorem pivot_iff (c : Chain η A p) {x y : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    {k j : Fin d} (hjk : j.succ = k.castSucc) {u a b w : Site}
    (hu : u ∈ A j.castSucc) (ha : a ∈ A j.succ) (hja : (p j).val = s(u, a))
    (hb : b ∈ A k.castSucc) (hw : w ∈ A k.succ) (hkb : (p k).val = s(b, w))
    {e : Bond} (he : e ∉ Finset.univ.image p) (hopen : η e = true)
    (hem : ∀ s ∈ e.val, s ∈ A k.castSucc) :
    b ∉ cluster (Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false) a ↔
      y ∉ cluster (Function.update η e false) x := by
  have hjv : j.val + 1 = k.val := by
    have := congrArg Fin.val hjk; simpa using this
  constructor
  · intro hbD hyC
    set D := cluster (Function.update (Auxiliary107.setBonds (Finset.univ.image p) false η) e false) a
      with hD
    let T : Set Site := {s | ∃ i : Fin (d + 1), i.val < k.val ∧ s ∈ A i} ∪ D
    have hDk : ∀ s ∈ D, s ∈ A k.castSucc := by
      intro s hs
      have : s ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a :=
        cluster_mono (fun f => by
          by_cases hf : f = e
          · subst hf; simp
          · simp [Function.update_of_ne hf]) a hs
      have haA : a ∈ A k.castSucc := hjk ▸ ha
      have h2 : s ∈ (A k.castSucc : Set Site) := by
        rw [Auxiliary556.component (c.valid.2 k.castSucc) haA]
        exact this
      exact_mod_cast h2
    have hsub : cluster (Function.update η e false) x ⊆ T := by
      refine cluster_subset T (Or.inl ⟨0, by simp only [Fin.val_zero]; omega, hx⟩) ?_
      intro s t hs hne hf
      have hne' : (⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := by
        intro hh; rw [hh] at hf; simp at hf
      have hf' : η ⟨s(s, t), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        rwa [Function.update_of_ne hne'] at hf
      rcases hs with ⟨i, hi, hsi⟩ | hsD
      · rcases step c.valid c.fits hne hf' hsi with ht | ⟨m, hm, hcase⟩
        · exact Or.inl ⟨i, hi, ht.1⟩
        · rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
          · by_cases hmj : m = j
            · subst hmj
              have heq : s(s, t) = s(u, a) := hm.symm.trans hja
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inr (mem_cluster_self _ _)
              · subst h1
                have := congrArg Fin.val (Auxiliary556.same c.valid hsi ha)
                simp at this
            · refine Or.inl ⟨m.succ, ?_, ht⟩
              have : m.val ≠ j.val := fun h => hmj (Fin.ext h)
              simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢
              omega
          · exact Or.inl ⟨m.castSucc, by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; omega, ht⟩
      · have hsk := hDk s hsD
        rcases step c.valid c.fits hne hf' hsk with ht | ⟨m, hm, hcase⟩
        · refine Or.inr ?_
          refine Relation.ReflTransGen.tail hsD ⟨hne, ?_⟩
          rw [Function.update_of_ne hne']
          simp only [Auxiliary107.setBonds, ht.2, ite_false]
          exact hf'
        · rcases hcase with ⟨hmk, ht⟩ | ⟨hmk, ht⟩
          · have hmk' : m = k := Fin.castSucc_injective _ hmk.symm
            subst hmk'
            have heq : s(s, t) = s(b, w) := hm.symm.trans hkb
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
            · exact absurd hsD hbD
            · subst h1
              have := congrArg Fin.val (Auxiliary556.same c.valid hsk hw)
              simp at this
          · have hmj : m = j := by
              apply Fin.ext
              have := congrArg Fin.val hmk
              simp at this; omega
            subst hmj
            exact Or.inl ⟨m.castSucc, by simp only [Fin.val_castSucc]; omega, ht⟩
    have hyT := hsub hyC
    rcases hyT with ⟨i, hi, hyi⟩ | hyD
    · have := congrArg Fin.val (Auxiliary556.same c.valid hyi hy)
      simp at this
      have := k.isLt
      omega
    · have := congrArg Fin.val (Auxiliary556.same c.valid (hDk y hyD) hy)
      simp at this
      have := k.isLt
      omega
  · intro hyn hbD
    have hlt : j.castSucc.val < k.castSucc.val := by simp only [Fin.val_castSucc]; omega
    have hC := before_side c he hem hx j.castSucc hlt
    have haC := cross' c he j hu ha hja hC
    have hbC : b ∈ cluster (Function.update η e false) x := by
      have h1 : b ∈ cluster (Function.update η e false) a :=
        cluster_mono (upd_closed_le e) a hbD
      rw [cluster_eq_of_mem haC] at h1
      exact h1
    exact far_not c he hem hy hyn hb hw hkb hbC

theorem card_filter_lt (d n : ℕ) (hn : n ≤ d) :
    ((Finset.univ : Finset (Fin d)).filter fun i => i.val < n).card = n := by
  have : ((Finset.univ : Finset (Fin d)).filter fun i => i.val < n).map Fin.valEmbedding =
      Finset.range n := by
    ext t
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro ht; exact ⟨⟨t, by omega⟩, ht, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

theorem endpoint_in_cluster {x y : Site} {e : Bond} (he : e ∈ pivotalBonds η x y) :
    ∃ a ∈ e.val, a ∈ cluster η x := by
  by_contra hcon
  push Not at hcon
  apply he.2.2
  rw [cluster_update_of_avoid (fun s hs hse => hcon s hse hs)]
  exact he.2.1

theorem piece_pair (c : Chain η A p) {a b : Site} (hne : a ≠ b) {m : Fin (d + 1)} (ha : a ∈ A m)
    (hopen : η ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true)
    (hn : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∉ Finset.univ.image p) : b ∈ A m := by
  rcases step c.valid c.fits hne hopen ha with h | ⟨k, hk, _⟩
  · exact h.1
  · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Subtype.ext hk⟩) hn

theorem exists_piece (c : Chain η A p) {x y : Site} (hx : x ∈ A 0)
    {e : Bond} (he : e ∈ pivotalBonds η x y) (hn : e ∉ Finset.univ.image p) :
    ∃ m : Fin (d + 1), ∀ s ∈ e.val, s ∈ A m := by
  obtain ⟨a, ha, haC⟩ := endpoint_in_cluster he
  have hcl : cluster η x = (pathUnion A : Set Site) :=
    Auxiliary556.joined c.valid hx c.fits c.open_
  rw [hcl] at haC
  obtain ⟨m, _, ham⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp haC)
  refine ⟨m, ?_⟩
  obtain ⟨v, hv⟩ := e
  induction v using Sym2.ind with
  | _ a' b' =>
    have hab : a' ≠ b' := fun h => hv (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have heq : (⟨s(a', b'), hv⟩ : Bond) = ⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hab⟩ := rfl
    have hopen : η ⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true := he.1
    have hn' : (⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hab⟩ : Bond) ∉ Finset.univ.image p := hn
    have hn'' : (⟨s(b', a'), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) ∉ Finset.univ.image p := by
      rw [show (⟨s(b', a'), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) = ⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hab⟩ from
        Subtype.ext Sym2.eq_swap]
      exact hn'
    have hopen' : η ⟨s(b', a'), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ = true := by
      rw [show (⟨s(b', a'), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) = ⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hab⟩ from
        Subtype.ext Sym2.eq_swap]
      exact hopen
    intro t ht
    have ha2 : a = a' ∨ a = b' := Sym2.mem_iff.mp ha
    have ht2 : t = a' ∨ t = b' := Sym2.mem_iff.mp ht
    rcases ha2 with rfl | rfl
    · rcases ht2 with rfl | rfl
      · exact ham
      · exact piece_pair c hab ham hopen hn'
    · rcases ht2 with rfl | rfl
      · exact piece_pair c hab.symm ham hopen' hn''
      · exact ham

theorem kap_ne (c : Chain η A p) {x y : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    (hfin : (cluster η x).Finite) {e : Bond} (he : e ∈ pivotalBonds η x y)
    (hn : e ∉ Finset.univ.image p) {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m) (i : Fin d) :
    (kap η x (p i) < kap η x e ↔ i.val < m.val) ∧ (¬ i.val < m.val → kap η x e < kap η x (p i)) := by
  have hyn : y ∉ cluster (Function.update η e false) x := he.2.2
  constructor
  · constructor
    · intro h
      by_contra hge
      push Not at hge
      have hm : m.val < d := by have := i.isLt; omega
      have := kap_gt_chain c hx hn (m := ⟨m.val, hm⟩) (by
        intro s hs; have := hem s hs; exact this) hy hyn (i := i) hge
      omega
    · exact kap_lt_chain c hx hfin hn hem
  · intro hge
    push Not at hge
    have hm : m.val < d := by have := i.isLt; omega
    exact kap_gt_chain c hx hn (m := ⟨m.val, hm⟩) (fun s hs => hem s hs) hy hyn (i := i) hge

theorem rank_card (c : Chain η A p) {x y : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    (hfin : (cluster η x).Finite) {e : Bond} (he : e ∈ pivotalBonds η x y)
    (hn : e ∉ Finset.univ.image p) {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m) :
    ((Finset.univ.image p).filter fun e' => kap η x e' < kap η x e).card = m.val := by
  have hrig : Function.Injective p := Auxiliary556.rigid c.valid c.fits
  have : (Finset.univ.image p).filter (fun e' => kap η x e' < kap η x e) =
      ((Finset.univ : Finset (Fin d)).filter fun i => i.val < m.val).image p := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, ((kap_ne c hx hy hfin he hn hem i).1.1 h), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (kap_ne c hx hy hfin he hn hem i).1.2 hi⟩
  rw [this, Finset.card_image_of_injective _ hrig]
  exact card_filter_lt d m.val (by have := m.isLt; omega)

/-- A fixed injection of the bonds into the naturals. -/
@[expose] def bnum : Bond → ℕ := Classical.choose (exists_injective_nat Bond)

theorem bnum_inj : Function.Injective bnum := Classical.choose_spec (exists_injective_nat Bond)

/-- A key with injectivity on a finite set that refines the order by `kap`. -/
@[expose] def bkey (K : ℕ) (η : Bond → Bool) (x : Site) (e : Bond) : ℕ :=
  bnum e + (K + 1) * kap η x e

theorem bkey_lt {K : ℕ} {η : Bond → Bool} {x : Site} {e e' : Bond}
    (he : bnum e ≤ K) (he' : bnum e' ≤ K)
    (h : kap η x e' ≠ kap η x e) : bkey K η x e' < bkey K η x e ↔ kap η x e' < kap η x e := by
  unfold bkey
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hgt : kap η x e < kap η x e' := lt_of_le_of_ne hge (Ne.symm h)
    nlinarith
  · intro hlt
    nlinarith

theorem bkey_injOn {K : ℕ} (η : Bond → Bool) (x : Site) (S : Finset Bond)
    (hS : ∀ e ∈ S, bnum e ≤ K) : Set.InjOn (bkey K η x) S := by
  intro e he e' he' h
  unfold bkey at h
  have h1 : bnum e < K + 1 := Nat.lt_succ_of_le (hS e he)
  have h2 : bnum e' < K + 1 := Nat.lt_succ_of_le (hS e' he')
  have hm := congrArg (· % (K + 1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
  exact bnum_inj hm

theorem closed_pivot_inside (c : Chain η A p) {m : Fin (d + 1)} {a b : Site} (ha : a ∈ A m)
    {e : Bond} (he : e ∈ pivotalBonds (Auxiliary107.setBonds (Finset.univ.image p) false η) a b) :
    ∀ s ∈ e.val, s ∈ A m := by
  obtain ⟨a', ha', haC⟩ := endpoint_in_cluster he
  have hA : ∀ t, t ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a → t ∈ A m := by
    intro t ht
    have : t ∈ (A m : Set Site) := by rw [Auxiliary556.component (c.valid.2 m) ha]; exact ht
    exact_mod_cast this
  have ha'm : a' ∈ A m := hA a' haC
  obtain ⟨v, hv⟩ := e
  induction v using Sym2.ind with
  | _ a1 b1 =>
    have hab : a1 ≠ b1 := fun h => hv (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hopen : Auxiliary107.setBonds (Finset.univ.image p) false η
        ⟨s(a1, b1), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true := he.1
    have hopen' : Auxiliary107.setBonds (Finset.univ.image p) false η
        ⟨s(b1, a1), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ = true := by
      rw [show (⟨s(b1, a1), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) =
        ⟨s(a1, b1), Sym2.mk_isDiag_iff.not.mpr hab⟩ from Subtype.ext Sym2.eq_swap]
      exact hopen
    intro t ht
    have ha2 : a' = a1 ∨ a' = b1 := Sym2.mem_iff.mp ha'
    have ht2 : t = a1 ∨ t = b1 := Sym2.mem_iff.mp ht
    have hx1 : ∀ {z w : Site} (hzw : z ≠ w), z ∈ A m →
        Auxiliary107.setBonds (Finset.univ.image p) false η ⟨s(z, w), Sym2.mk_isDiag_iff.not.mpr hzw⟩ = true →
        w ∈ A m := by
      intro z w hzw hz ho
      have : w ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a :=
        Relation.ReflTransGen.tail ((by rw [← Auxiliary556.component (c.valid.2 m) ha]; exact_mod_cast hz :
          z ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a)) ⟨hzw, ho⟩
      exact hA w this
    rcases ha2 with rfl | rfl
    · rcases ht2 with rfl | rfl
      · exact ha'm
      · exact hx1 hab ha'm hopen
    · rcases ht2 with rfl | rfl
      · exact hx1 hab.symm ha'm hopen'
      · exact ha'm

/-- The chosen-bridge count of the clock test equals the pivotal distance inside the fourth piece. -/
theorem count_pivotal (c : Chain η A p) {x y u v : Site} (hx : x ∈ A 0) (hy : y ∈ A (Fin.last d))
    (hu : u ∈ A 0) (hv : v ∈ A (Fin.last d)) (hfin : (cluster η x).Finite) {K : ℕ}
    (Bset : Finset Bond)
    (hB : ∀ e, e ∈ Bset ↔ e ∈ pivotalBonds η x y ∧ u ∈ cluster (Function.update η e false) x ∧
      v ∈ cluster (Function.update η e false) y)
    (hEB : ∀ e ∈ Finset.univ.image p, e ∈ Bset) (hK : ∀ e ∈ Bset, bnum e ≤ K)
    {k j : Fin d} (hjk : j.succ = k.castSucc) (hk3 : k.val = 3) {u₁ a b w : Site}
    (hu₁ : u₁ ∈ A j.castSucc) (ha : a ∈ A j.succ) (hja : (p j).val = s(u₁, a))
    (hb : b ∈ A k.castSucc) (hw : w ∈ A k.succ) (hkb : (p k).val = s(b, w)) :
    (Bset.filter fun e => e ∉ Finset.univ.image p ∧
        ((Finset.univ.image p).filter fun e' => bkey K η x e' < bkey K η x e).card = 3).card =
      pivotalDist (Auxiliary107.setBonds (Finset.univ.image p) false η) a b := by
  unfold pivotalDist
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Finset.coe_filter]
  have hkd : k.val < d := k.isLt
  have haA : a ∈ A k.castSucc := hjk ▸ ha
  constructor
  · rintro ⟨heB, heE, hcard⟩
    obtain ⟨hpiv, hxu, hvy⟩ := (hB e).mp heB
    obtain ⟨m, hem⟩ := exists_piece c hx hpiv heE
    have hrank := rank_card c hx hy hfin hpiv heE hem
    have hfilt : ((Finset.univ.image p).filter fun e' => bkey K η x e' < bkey K η x e) =
        ((Finset.univ.image p).filter fun e' => kap η x e' < kap η x e) := by
      refine Finset.filter_congr fun e' he' => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he'
      have hne : kap η x (p i) ≠ kap η x e := by
        by_cases hi : i.val < m.val
        · exact ((kap_ne c hx hy hfin hpiv heE hem i).1.2 hi).ne
        · exact ((kap_ne c hx hy hfin hpiv heE hem i).2 hi).ne'
      exact bkey_lt (hK e heB) (hK _ (hEB _ he')) hne
    rw [hfilt, hrank] at hcard
    have hmk : m = k.castSucc := Fin.ext (by simp [hcard, hk3])
    subst hmk
    have hopen : η e = true := hpiv.1
    refine ⟨?_, ?_, ?_⟩
    · -- open in the closed configuration
      simp only [Auxiliary107.setBonds, heE, ite_false]; exact hopen
    · -- connected
      have hba : b ∈ cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) a := by
        rw [← Auxiliary556.component (c.valid.2 k.castSucc) haA]; exact_mod_cast hb
      exact hba
    · intro hcl
      exact ((pivot_iff c hx hy hjk hu₁ ha hja hb hw hkb heE hopen hem).mpr hpiv.2.2) hcl
  · rintro ⟨hopen, hba, hnot⟩
    have hEe : e ∉ Finset.univ.image p := by
      intro h; simp only [Auxiliary107.setBonds, h, ite_true] at hopen; exact absurd hopen (by simp)
    have hηe : η e = true := by simpa only [Auxiliary107.setBonds, hEe, ite_false] using hopen
    have hem : ∀ s ∈ e.val, s ∈ A k.castSucc :=
      closed_pivot_inside c haA ⟨hopen, hba, hnot⟩
    have hyC : y ∉ cluster (Function.update η e false) x :=
      (pivot_iff c hx hy hjk hu₁ ha hja hb hw hkb hEe hηe hem).mp hnot
    have hyc : y ∈ cluster η x := by
      have hcl : cluster η x = (pathUnion A : Set Site) := Auxiliary556.joined c.valid hx c.fits c.open_
      rw [hcl]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hy)
    have hpiv : e ∈ pivotalBonds η x y := ⟨hηe, hyc, hyC⟩
    have hk0 : k.castSucc ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hkl : k.castSucc ≠ Fin.last d := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hxe : u ∈ cluster (Function.update η e false) x :=
      piece_conn c.valid (piece_avoid c hem (Ne.symm hk0)) hx hu
    have hye : v ∈ cluster (Function.update η e false) y :=
      piece_conn c.valid (piece_avoid c hem (Ne.symm hkl)) hy hv
    have heB : e ∈ Bset := (hB e).mpr ⟨hpiv, hxe, hye⟩
    refine ⟨heB, hEe, ?_⟩
    have hrank := rank_card c hx hy hfin hpiv hEe hem
    have hfilt : ((Finset.univ.image p).filter fun e' => bkey K η x e' < bkey K η x e) =
        ((Finset.univ.image p).filter fun e' => kap η x e' < kap η x e) := by
      refine Finset.filter_congr fun e' he' => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he'
      have hne : kap η x (p i) ≠ kap η x e := by
        by_cases hi : i.val < (k.castSucc).val
        · exact ((kap_ne c hx hy hfin hpiv hEe hem i).1.2 hi).ne
        · exact ((kap_ne c hx hy hfin hpiv hEe hem i).2 hi).ne'
      exact bkey_lt (hK e heB) (hK _ (hEB _ he')) hne
    rw [hfilt, hrank]
    simp [hk3]

end
end SeedSwitch
end Auxiliary2986
end Z6
