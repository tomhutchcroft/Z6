module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux

/-!
# Path normal form of a connected graph of maximal degree two with a leaf

The proof follows a longest simple path starting at the leaf.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

open Z6.Auxiliary2113

/-- Contact `e` joins `a` and `b` (in either orientation). -/
private abbrev pie_J {v s : ℕ} (u w : Fin s → Fin v) (e : Fin s) (a b : Fin v) : Prop :=
  (u e = a ∧ w e = b) ∨ (u e = b ∧ w e = a)

private theorem pie_J_ne {v s : ℕ} {u w : Fin s → Fin v} (hl : ∀ j, u j ≠ w j) {e : Fin s}
    {a b : Fin v} (h : pie_J u w e a b) : a ≠ b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro hab; exact hl e (h1.trans (hab.trans h2.symm))
  · intro hab; exact hl e (h1.trans (hab.symm.trans h2.symm))

private theorem pie_J_inc {v s : ℕ} {u w : Fin s → Fin v} {e : Fin s} {a b : Fin v}
    (h : pie_J u w e a b) : u e = a ∨ w e = a := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

private theorem pie_J_symm {v s : ℕ} {u w : Fin s → Fin v} {e : Fin s} {a b : Fin v}
    (h : pie_J u w e a b) : pie_J u w e b a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem pie_J_eq {v s : ℕ} {u w : Fin s → Fin v} {e : Fin s} {a b c d : Fin v}
    (h : pie_J u w e a b) (h' : pie_J u w e c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

private theorem pie_two {v s : ℕ} {u w : Fin s → Fin v} {i : Fin v}
    (hleaf : (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    {e e' : Fin s} (h : u e = i ∨ w e = i) (h' : u e' = i ∨ w e' = i) : e = e' :=
  Finset.card_le_one.mp hleaf.le e (by simpa using h) e' (by simpa using h')

private theorem pie_three {v s : ℕ} {u w : Fin s → Fin v}
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2) {i : Fin v}
    {e₁ e₂ e₃ : Fin s} (h₁ : u e₁ = i ∨ w e₁ = i) (h₂ : u e₂ = i ∨ w e₂ = i)
    (h₃ : u e₃ = i ∨ w e₃ = i) : e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  by_contra h
  push Not at h
  have hsub : ({e₁, e₂, e₃} : Finset (Fin s)) ⊆
      Finset.univ.filter fun j => u j = i ∨ w j = i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
  have h3 : ({e₁, e₂, e₃} : Finset (Fin s)).card = 3 :=
    Finset.card_eq_three.mpr ⟨e₁, e₂, e₃, h.1, h.2.1, h.2.2, rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 := hdeg i
  omega

/-- A simple path of `r` contacts starting at the position `i0`. -/
private structure pie_PS {v s : ℕ} (u w : Fin s → Fin v) (i0 : Fin v) (r : ℕ)
    (x : ℕ → Fin v) : Prop where
  start : x 0 = i0
  inj : ∀ a b, a ≤ r → b ≤ r → x a = x b → a = b
  adj : ∀ k, k < r → ∃ e, pie_J u w e (x k) (x (k + 1))

private theorem pie_PS_bound {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hP : pie_PS u w i0 r x) : r + 1 ≤ v := by
  have hinj : Function.Injective (fun k : Fin (r + 1) => x k) := by
    intro a b hab
    exact Fin.ext (hP.inj a b (by omega) (by omega) hab)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem pie_PS_zero {v s : ℕ} (u w : Fin s → Fin v) (i0 : Fin v) :
    pie_PS u w i0 0 (fun _ => i0) where
  start := rfl
  inj a b ha hb _ := by omega
  adj k hk := by omega

private theorem pie_extend {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hP : pie_PS u w i0 r x) {y : Fin v} (hy : ∀ k ≤ r, x k ≠ y)
    {e : Fin s} (he : pie_J u w e (x r) y) :
    pie_PS u w i0 (r + 1) (fun k => if k ≤ r then x k else y) where
  start := by simpa using hP.start
  inj a b ha hb hab := by
    by_cases h1 : a ≤ r <;> by_cases h2 : b ≤ r
    · simp only [h1, h2, ite_true] at hab
      exact hP.inj a b h1 h2 hab
    · simp only [h1, h2, ite_true, ite_false] at hab
      exact absurd hab (hy a h1)
    · simp only [h1, h2, ite_true, ite_false] at hab
      exact absurd hab.symm (hy b h2)
    · omega
  adj k hk := by
    by_cases h : k < r
    · obtain ⟨f, hf⟩ := hP.adj k h
      refine ⟨f, ?_⟩
      have h1 : k ≤ r := h.le
      have h2 : k + 1 ≤ r := h
      simpa [h1, h2] using hf
    · have : k = r := by omega
      subst this
      refine ⟨e, ?_⟩
      simpa using he

private theorem pie_exists_max {v s : ℕ} (u w : Fin s → Fin v) (i0 : Fin v) :
    ∃ (r : ℕ) (x : ℕ → Fin v), pie_PS u w i0 r x ∧ ∀ x', ¬ pie_PS u w i0 (r + 1) x' := by
  by_contra h
  push Not at h
  have hall : ∀ n, ∃ x, pie_PS u w i0 n x := by
    intro n
    induction n with
    | zero => exact ⟨_, pie_PS_zero u w i0⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact h n x hx
  obtain ⟨x, hx⟩ := hall v
  have := pie_PS_bound hx
  omega

private theorem pie_nbr {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ} {x : ℕ → Fin v}
    (hl : ∀ j, u j ≠ w j)
    (hleaf : (Finset.univ.filter fun j => u j = i0 ∨ w j = i0).card = 1)
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hP : pie_PS u w i0 r x) {k : ℕ} (hk : k < r) {e : Fin s} {b : Fin v}
    (h : pie_J u w e (x k) b) : b = x (k + 1) ∨ ∃ m, k = m + 1 ∧ b = x m := by
  obtain ⟨f, hf⟩ := hP.adj k hk
  cases k with
  | zero =>
    have hef : e = f := pie_two (i := i0) hleaf (by rw [← hP.start]; exact pie_J_inc h)
      (by rw [← hP.start]; exact pie_J_inc hf)
    subst hef
    left
    rcases pie_J_eq h hf with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (pie_J_ne hl hf)
  | succ m =>
    obtain ⟨g, hg⟩ := hP.adj m (by omega)
    rcases pie_three hdeg (i := x (m + 1)) (pie_J_inc h) (pie_J_inc hf)
      (pie_J_inc (pie_J_symm hg)) with hef | heg | hfg
    · subst hef
      left
      rcases pie_J_eq h hf with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (pie_J_ne hl hf)
    · subst heg
      right
      refine ⟨m, rfl, ?_⟩
      rcases pie_J_eq h (pie_J_symm hg) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1.symm (pie_J_ne hl hg)
    · subst hfg
      exfalso
      rcases pie_J_eq hf hg with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hP.inj _ _ (by omega) (by omega) h1
        omega
      · have := hP.inj _ _ (by omega) (by omega) h2
        omega

private theorem pie_double {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v}
    (hleaf : (Finset.univ.filter fun j => u j = i0 ∨ w j = i0).card = 1)
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hP : pie_PS u w i0 r x) {k : ℕ} (hk : k < r) {e e' : Fin s}
    (h : pie_J u w e (x k) (x (k + 1))) (h' : pie_J u w e' (x k) (x (k + 1))) : e = e' := by
  cases k with
  | zero =>
    exact pie_two (i := i0) hleaf (by rw [← hP.start]; exact pie_J_inc h)
      (by rw [← hP.start]; exact pie_J_inc h')
  | succ m =>
    obtain ⟨g, hg⟩ := hP.adj m (by omega)
    rcases pie_three hdeg (i := x (m + 1)) (pie_J_inc h) (pie_J_inc h')
      (pie_J_inc (pie_J_symm hg)) with hee | heg | heg'
    · exact hee
    · exfalso
      subst heg
      rcases pie_J_eq h hg with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hP.inj _ _ (by omega) (by omega) h1
        omega
      · have := hP.inj _ _ (by omega) (by omega) h2
        omega
    · exfalso
      subst heg'
      rcases pie_J_eq h' hg with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hP.inj _ _ (by omega) (by omega) h1
        omega
      · have := hP.inj _ _ (by omega) (by omega) h2
        omega

private theorem pie_k_unique {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hP : pie_PS u w i0 r x) {a b : ℕ} (ha : a < r) (hb : b < r) {e : Fin s}
    (h : pie_J u w e (x a) (x (a + 1))) (h' : pie_J u w e (x b) (x (b + 1))) : a = b := by
  rcases pie_J_eq h h' with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hP.inj a b (by omega) (by omega) h1
  · have h1' := hP.inj a (b + 1) (by omega) (by omega) h1
    have h2' := hP.inj (a + 1) b (by omega) (by omega) h2
    omega

private theorem pie_cover {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hl : ∀ j, u j ≠ w j)
    (hleaf : (Finset.univ.filter fun j => u j = i0 ∨ w j = i0).card = 1)
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hP : pie_PS u w i0 r x) (hmax : ∀ x', ¬ pie_PS u w i0 (r + 1) x') :
    ∀ i, ∃ k ≤ r, x k = i := by
  by_contra hne
  push Not at hne
  obtain ⟨y, hy⟩ := hne
  have key : ∀ a b, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) a b →
      (∃ k ≤ r, x k = a) → ¬ (∃ k ≤ r, x k = b) →
      ∃ a' b', (∃ k ≤ r, x k = a') ∧ ¬ (∃ k ≤ r, x k = b') ∧ ∃ e, pie_J u w e a' b' := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact absurd ha hb
    | @tail b c _ hbc ih =>
      intro ha hc'
      by_cases hb : ∃ k ≤ r, x k = b
      · exact ⟨b, c, hb, hc', hbc⟩
      · exact ih ha hb
  obtain ⟨a', b', ⟨k, hk, rfl⟩, hb', e, he⟩ := key i0 y (hc i0 y) ⟨0, by omega, hP.start⟩
    (fun ⟨k, hk, h⟩ => hy k hk h)
  rcases Nat.lt_or_ge k r with hkr | hkr
  · rcases pie_nbr hl hleaf hdeg hP hkr he with h | ⟨m, rfl, h⟩
    · exact hb' ⟨k + 1, by omega, h.symm⟩
    · exact hb' ⟨m, by omega, h.symm⟩
  · have hkr' : k = r := by omega
    subst hkr'
    exact hmax _ (pie_extend hP (fun j hj hj' => hb' ⟨j, hj, hj'⟩) he)

private theorem pie_edges {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hl : ∀ j, u j ≠ w j)
    (hleaf : (Finset.univ.filter fun j => u j = i0 ∨ w j = i0).card = 1)
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hP : pie_PS u w i0 r x) (hcov : ∀ i, ∃ k ≤ r, x k = i) (e : Fin s) :
    ∃ k, k < r ∧ pie_J u w e (x k) (x (k + 1)) := by
  obtain ⟨i, hi, hiu⟩ := hcov (u e)
  obtain ⟨j, hj, hjw⟩ := hcov (w e)
  have hJ : pie_J u w e (x i) (x j) := Or.inl ⟨hiu.symm, hjw.symm⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hl e (hiu.symm.trans hjw)
  rcases lt_or_gt_of_ne hij with h | h
  · have hir : i < r := by omega
    rcases pie_nbr hl hleaf hdeg hP hir hJ with h1 | ⟨m, hm, h1⟩
    · have hj' : j = i + 1 := hP.inj j (i + 1) hj (by omega) h1
      subst hj'
      exact ⟨i, hir, hJ⟩
    · have := hP.inj j m hj (by omega) h1
      omega
  · have hjr : j < r := by omega
    have hJ' := pie_J_symm hJ
    rcases pie_nbr hl hleaf hdeg hP hjr hJ' with h1 | ⟨m, hm, h1⟩
    · have hi' : i = j + 1 := hP.inj i (j + 1) hi (by omega) h1
      subst hi'
      exact ⟨j, hjr, hJ'⟩
    · have := hP.inj i m hi (by omega) h1
      omega

private theorem pie_color {v s : ℕ} {u w : Fin s → Fin v} {i0 : Fin v} {r : ℕ}
    {x : ℕ → Fin v} (hP : pie_PS u w i0 r x) (odd : Fin v → Bool)
    (hodd : ∀ j, odd (u j) ≠ odd (w j)) :
    ∀ k, k ≤ r → odd (x k) = ((k % 2 == 1) != odd (x 0)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h0 := ih (by omega)
    obtain ⟨f, hf⟩ := hP.adj k (by omega)
    have hne : odd (x k) ≠ odd (x (k + 1)) := by
      rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hodd f
        rwa [h1, h2] at this
      · have := hodd f
        rw [h1, h2] at this
        exact this.symm
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      rw [h'] at *
      rw [h] at h0
      revert h0 hne
      generalize odd (x k) = b
      generalize odd (x (k + 1)) = b'
      generalize odd (x 0) = c
      cases b <;> cases b' <;> cases c <;> simp
    · have h' : (k + 1) % 2 = 0 := by omega
      rw [h'] at *
      rw [h] at h0
      revert h0 hne
      generalize odd (x k) = b
      generalize odd (x (k + 1)) = b'
      generalize odd (x 0) = c
      cases b <;> cases b' <;> cases c <;> simp

theorem path_iso_exists :
    ∀ (v s : ℕ) (u w : Fin s → Fin v), 0 < s → (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ odd : Fin v → Bool, (∀ j, odd (u j) ≠ odd (w j)) →
    (∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2) →
    (∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∃ (r : ℕ) (c : Bool) (φ : GraphIso (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
      (ContactGraph.path r c)), ∀ i, (ContactGraph.path r c).odd (φ.pos i) = odd i := by
  intro v s u w _hs hl hc odd hodd hdeg ⟨i0, hleaf⟩
  obtain ⟨r, x, hP, hmax⟩ := pie_exists_max u w i0
  have hcov := pie_cover hl hleaf hdeg hc hP hmax
  have hedge := pie_edges hl hleaf hdeg hP hcov
  have hcol := pie_color hP odd hodd
  choose kf hkf hkx using hcov
  choose ke hke hkJ using hedge
  have hkfx : ∀ k ≤ r, kf (x k) = k := fun k hk => hP.inj _ _ (hkf _) hk (hkx _)
  obtain ⟨pos, hpos⟩ : ∃ pos : Fin v ≃ Fin (r + 1), ∀ i, (pos i).val = kf i := by
    refine ⟨Equiv.ofBijective (fun i => ⟨kf i, Nat.lt_succ_of_le (hkf i)⟩) ⟨?_, ?_⟩,
      fun i => rfl⟩
    · intro a b hab
      have h1 : kf a = kf b := congrArg Fin.val hab
      calc a = x (kf a) := (hkx a).symm
        _ = x (kf b) := by rw [h1]
        _ = b := hkx b
    · intro k
      refine ⟨x k, Fin.ext ?_⟩
      exact hkfx k (by omega)
  obtain ⟨con, hcon⟩ : ∃ con : Fin s ≃ Fin r, ∀ e, (con e).val = ke e := by
    refine ⟨Equiv.ofBijective (fun e => ⟨ke e, hke e⟩) ⟨?_, ?_⟩, fun e => rfl⟩
    · intro e e' hee
      have h1 : ke e = ke e' := congrArg Fin.val hee
      have h2 := hkJ e
      rw [h1] at h2
      exact pie_double hleaf hdeg hP (hke e') h2 (hkJ e')
    · intro k
      obtain ⟨f, hf⟩ := hP.adj k k.2
      exact ⟨f, Fin.ext (pie_k_unique hP (hke f) k.2 (hkJ f) hf)⟩
  have hposx : ∀ k ≤ r, (pos (x k)).val = k := fun k hk => by rw [hpos]; exact hkfx k hk
  refine ⟨r, odd (x 0), ⟨pos, con, fun e => decide (u e ≠ x (ke e)), ?_⟩, ?_⟩
  · intro e
    have hlt := hke e
    have hends : (ContactGraph.path r (odd (x 0))).ends (con e) =
        ((⟨ke e, by omega⟩ : Fin (r + 1)), (⟨ke e + 1, by omega⟩ : Fin (r + 1))) := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · simp [ContactGraph.path, hcon]
      · simp [ContactGraph.path, hcon]
    refine hends.trans ?_
    rcases hkJ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hf : ¬ (decide (u e ≠ x (ke e)) = true) := by simp [h1]
      simp only [hf]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show ke e = (pos (u e)).val
        rw [h1, hposx _ hlt.le]
      · show ke e + 1 = (pos (w e)).val
        rw [h2, hposx _ (by omega)]
    · have hne : u e ≠ x (ke e) := by
        intro h
        have := hP.inj _ _ (by omega) hlt.le (h1.symm.trans h)
        omega
      have hf : decide (u e ≠ x (ke e)) = true := by simp [hne]
      simp only [hf, ↓reduceIte]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show ke e = (pos (w e)).val
        rw [h2, hposx _ hlt.le]
      · show ke e + 1 = (pos (u e)).val
        rw [h1, hposx _ (by omega)]
  · intro i
    have h1 := hcol (kf i) (hkf i)
    rw [hkx i] at h1
    have e1 : (ContactGraph.path r (odd (x 0))).odd (pos i) = ((kf i % 2 == 1) != odd (x 0)) := by
      show (((pos i).val % 2 == 1) != odd (x 0)) = _
      rw [hpos i]
    exact e1.trans h1.symm

end Aux5Split
end Z6
