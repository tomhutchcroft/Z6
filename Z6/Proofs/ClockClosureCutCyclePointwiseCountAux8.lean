module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux7
import all Z6.Proofs.PathSwitchingCollapseIdentityAux

/-!
# The forward map is surjective

Every chosen cut subset of the pivotal chain of the seed is the rank set of a chain of seed
pieces, by the pivotal subset bijection; with the cluster at position zero this is a cluster tuple
of the configuration with the chosen bonds closed.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

theorem b1b_dite_pos {α : Sort*} {c : Prop} [h : Decidable c] (hc : c) (a : c → α)
    (b : ¬c → α) : dite c a b = a hc := by
  cases h with
  | isTrue _ => rfl
  | isFalse h' => exact absurd hc h'

theorem b1b_dite_neg {α : Sort*} {c : Prop} [h : Decidable c] (hc : ¬c) (a : c → α)
    (b : ¬c → α) : dite c a b = b hc := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

theorem b1b_build {L k : ℕ} (hk : 1 ≤ k) {cfg : Bond → Bool}
    (hfin : ∀ x : Site, (cluster cfg x).Finite)
    (hrate : ∀ e : Bond, cfg e = true → bondRate L e = entryJ L)
    {A0 F : Finset Site} {x b c y : Site}
    (hA0 : (A0 : Set Site) ∈ clusters cfg) (hFc : cluster cfg b = (F : Set Site))
    (hne : ∀ z ∈ A0, z ∉ F) (h0 : (0 : Site) ∈ A0) (hx : x ∈ A0) (hc : c ∈ F)
    (hy : y ∈ A0) {S : Finset ℕ}
    (hS : S ∈ (Finset.range (pivotalDist cfg b c)).powersetCard (2 * k - 2)) :
    ∃ (A : Fin (2 * k) → Finset Site) (ℓ : Fin (2 * k) → Site × Site) (R : b1b_Ins k ↪ Bond),
      b1b_PL L k hk cfg A ℓ R ∧ A ⟨0, by omega⟩ = A0 ∧ pathUnion (b1b_tail hk A) = F ∧
        ℓ ⟨0, by omega⟩ = (x, b) ∧ ℓ ⟨2 * k - 1, by omega⟩ = (c, y) ∧
        (Finset.univ.image (b1b_pOf R)).image (b1b_key cfg b c) = S := by
  have hcc : c ∈ cluster cfg b := by rw [hFc]; exact hc
  have hPm : ∀ e, e ∈ (pivotalBonds_finite hcc).toFinset ↔ e ∈ pivotalBonds cfg b c :=
    fun e => Set.Finite.mem_toFinset _
  obtain ⟨hinjK, himg⟩ := b1b_key_range hcc (hfin b) _ hPm
  rw [Finset.mem_powersetCard] at hS
  let E := (pivotalBonds_finite hcc).toFinset.filter fun e => b1b_key cfg b c e ∈ S
  have hES : E.image (b1b_key cfg b c) = S := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, E]
    constructor
    · rintro ⟨e, ⟨-, he⟩, rfl⟩; exact he
    · intro ht
      have : t ∈ (pivotalBonds_finite hcc).toFinset.image (b1b_key cfg b c) := himg ▸ hS.1 ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp this
      exact ⟨e, ⟨he, ht⟩, rfl⟩
  have hEP : E ⊆ (pivotalBonds_finite hcc).toFinset := Finset.filter_subset _ _
  have hEcard : E.card = 2 * k - 2 := by
    rw [← hS.2, ← hES, Finset.card_image_of_injOn (hinjK.mono (Finset.coe_subset.mpr hEP))]
  have hEsub : (E : Set Bond) ⊆ pivotalBonds cfg b c := fun e he => (hPm e).mp (hEP he)
  obtain ⟨⟨T, p⟩, hcut, -⟩ := (b1b_bij cfg F b c hFc hc (2 * k - 2)).2 E hEcard hEsub
  change Auxiliary556.cut cfg F b c (2 * k - 2) E T p at hcut
  obtain ⟨hU, hTinj, hTcl, hbT, hcT, hEp, hpinj, hp⟩ := hcut
  choose u hu w hw huw using fun j => (hp j).2
  have hTF : ∀ t z, z ∈ T t → z ∈ F := fun t z hz => hU ▸ Auxiliary556.included T t hz
  let A : Fin (2 * k) → Finset Site := fun l =>
    if l.val = 0 then A0 else T ⟨l.val - 1, by have := l.isLt; omega⟩
  let ℓ : Fin (2 * k) → Site × Site := fun e => if h0 : e.val = 0 then (x, b) else
    if h : e.val + 1 < 2 * k then (u ⟨e.val - 1, by omega⟩, w ⟨e.val - 1, by omega⟩)
    else (c, y)
  have hRinj : Function.Injective
      (fun e : b1b_Ins k => p ⟨e.val.val - 1, by have := e.2; omega⟩) := by
    rintro ⟨⟨v, hv⟩, h1, h2⟩ ⟨⟨v', hv'⟩, h1', h2'⟩ h
    have := congrArg Fin.val (hpinj h)
    simp only at this h1 h1'
    exact Subtype.ext (Fin.ext (by simp only; omega))
  let R : b1b_Ins k ↪ Bond := ⟨_, hRinj⟩
  have hAt : b1b_tail hk A = T := by
    funext t
    simp only [b1b_tail, A]
    rw [b1b_ite_neg (by omega)]
    congr 1
  have hpR : b1b_pOf R = p := by
    funext s
    simp only [b1b_pOf, R, Function.Embedding.coeFn_mk]
    congr 1
  have hA0' : A ⟨0, by omega⟩ = A0 := b1b_ite_pos rfl _ _
  have hAl : ∀ l : Fin (2 * k), l.val ≠ 0 →
      A l = T ⟨l.val - 1, by have := l.isLt; omega⟩ := fun l hl => b1b_ite_neg hl _ _
  have hl0 : ℓ ⟨0, by omega⟩ = (x, b) := b1b_dite_pos rfl _ _
  have hl1 : ℓ ⟨2 * k - 1, by omega⟩ = (c, y) :=
    (b1b_dite_neg (show ¬ (2 * k - 1 = 0) by omega) _ _).trans
      (b1b_dite_neg (show ¬ (2 * k - 1 + 1 < 2 * k) by omega) _ _)
  have hli : ∀ e : Fin (2 * k), ∀ (h0 : e.val ≠ 0) (h : e.val + 1 < 2 * k),
      ℓ e = (u ⟨e.val - 1, by omega⟩, w ⟨e.val - 1, by omega⟩) := by
    intro e h0 h
    exact (b1b_dite_neg h0 _ _).trans (b1b_dite_pos h _ _)
  have hdisj : ∀ t, ∀ z ∈ T t, z ∉ A0 := fun t z hz hz0 => hne z hz0 (hTF t z hz)
  have hcl' : b1b_closed cfg R = Auxiliary107.setBonds E false cfg := by
    rw [b1b_closed_eq R, hpR, ← hEp]
  have hclA : ∀ l, (A l : Set Site) ∈ clusters (b1b_closed cfg R) := by
    rw [hcl']
    intro l
    by_cases hl : l.val = 0
    · rw [show A l = A0 from b1b_ite_pos hl _ _]
      have hc0 := Auxiliary556.component hA0 h0
      have hag : ∀ e : Bond, (∃ a ∈ (A0 : Set Site), a ∈ e.val) →
          cfg e = Auxiliary107.setBonds E false cfg e := by
        rintro e ⟨a, ha, hae⟩
        unfold Auxiliary107.setBonds
        have hn : e ∉ E := by
          intro he
          rw [hEp] at he
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
          rw [huw j] at hae
          rcases Sym2.mem_iff.mp hae with rfl | rfl
          · exact hdisj _ _ (hu j) ha
          · exact hdisj _ _ (hw j) ha
        rw [b1b_ite_neg hn]
      have heq := b1b_cluster_agree (ω := cfg) (ω' := Auxiliary107.setBonds E false cfg)
        hc0.symm.le hag
      exact ⟨0, heq.trans hc0.symm⟩
    · rw [hAl l hl]; exact hTcl _
  have hinjA : Function.Injective A := by
    intro l1 l2 h
    have hne0 : ∀ t, A0 ≠ T t := by
      intro t h'
      obtain ⟨z, hz⟩ := hTcl t
      have hzt : z ∈ T t := by
        have : z ∈ cluster (Auxiliary107.setBonds E false cfg) z := mem_cluster_self _ _
        rw [hz] at this
        exact_mod_cast this
      exact hdisj t z hzt (h' ▸ hzt)
    by_cases h1 : l1.val = 0 <;> by_cases h2 : l2.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · rw [show A l1 = A0 from b1b_ite_pos h1 _ _, hAl l2 h2] at h; exact absurd h (hne0 _)
    · rw [hAl l1 h1, show A l2 = A0 from b1b_ite_pos h2 _ _] at h; exact absurd h.symm (hne0 _)
    · rw [hAl l1 h1, hAl l2 h2] at h
      have := congrArg Fin.val (hTinj h)
      simp only at this
      exact Fin.ext (by omega)
  have hRc : ∀ e : b1b_Ins k, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
      (R e).val = s((ℓ e.val).1, (ℓ e.val).2) := by
    rintro ⟨e, h1, h2⟩
    have hRe : R ⟨e, h1, h2⟩ = p ⟨e.val - 1, by omega⟩ := rfl
    have ho : cfg (p ⟨e.val - 1, by omega⟩) = true := (hp _).1
    refine ⟨by rw [hRe]; exact ho, by rw [hRe]; exact hrate _ ho, ?_⟩
    rw [hRe, huw, hli e (by omega) h2]
  have hend : ∀ e : Fin (2 * k), (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2 * k) e) := by
    intro e
    have he := e.isLt
    by_cases h0e : e.val = 0
    · have hr : finRotate (2 * k) e = ⟨1, by omega⟩ := Fin.ext (by
        rw [b1b_rot]; split_ifs <;> (try simp only) <;> omega)
      rw [hr, show e = ⟨0, by omega⟩ from Fin.ext h0e, hl0, hA0', hAl ⟨1, by omega⟩ one_ne_zero]
      exact ⟨hx, hbT⟩
    by_cases hle : e.val + 1 < 2 * k
    · have hr : finRotate (2 * k) e = ⟨e.val + 1, hle⟩ := Fin.ext (by
        rw [b1b_rot, b1b_ite_neg (by omega)])
      rw [hr, hli e h0e hle, hAl e h0e, hAl ⟨e.val + 1, hle⟩ (by simp)]
      refine ⟨hu _, ?_⟩
      have := hw ⟨e.val - 1, by omega⟩
      have e1 : (⟨e.val - 1, by omega⟩ : Fin (2 * k - 2)).succ =
          ⟨e.val + 1 - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e1] at this
      exact this
    · have hr : finRotate (2 * k) e = ⟨0, by omega⟩ := Fin.ext (by
        rw [b1b_rot, b1b_ite_pos (by omega)])
      rw [hr, show e = ⟨2 * k - 1, by omega⟩ from Fin.ext (by show e.val = 2 * k - 1; omega), hl1, hA0',
        hAl ⟨2 * k - 1, by omega⟩ (by simp only; omega)]
      refine ⟨?_, hy⟩
      have e1 : (⟨2 * k - 1 - 1, by omega⟩ : Fin (2 * k - 2 + 1)) = Fin.last _ :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [e1]
      exact hcT
  refine ⟨A, ℓ, R, ⟨⟨by rw [hA0']; exact h0, hinjA⟩, hclA, hRc, hend⟩, hA0',
    by rw [hAt, hU], hl0, hl1, by rw [hpR, ← hEp, hES]⟩

end
end ClockClosureCutCycleIdentification
end Z6
