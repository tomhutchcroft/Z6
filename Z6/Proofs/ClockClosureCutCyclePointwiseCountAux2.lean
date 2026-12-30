module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux

/-!
# Ranks of chosen and unchosen pivotal bonds

For a chain of clusters joined by chosen pivotal bonds from `b` to `c`, the chosen bonds before a
vertex are counted by its chain position, the chosen bonds before an unchosen pivotal bond by its
piece, and the gaps of the pieces are counted by the rank key.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

/-- Transport of a vertex rank along an injective key. -/
theorem b1b_tr_pos {α : Type*} {E : Finset α} {κ : α → ℕ} (hκ : Set.InjOn κ E) (T : ℕ) :
    ((E.image κ).filter fun t => t < T).card = (E.filter fun e => κ e < T).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (hκ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]

/-- Transport of a gap count along an injective key. -/
theorem b1b_tr_gap {α : Type*} {P E : Finset α} {κ : α → ℕ} (hκ : Set.InjOn κ P)
    (hE : E ⊆ P) (r : ℕ) :
    ((P.image κ).filter fun t => t ∉ E.image κ ∧
        ((E.image κ).filter fun t' => t' < t).card + 1 = r).card =
      (P.filter fun e => e ∉ E ∧ (E.filter fun e' => κ e' < κ e).card + 1 = r).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (hκ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  refine Finset.filter_congr fun e he => ?_
  rw [b1b_tr_pos (hκ.mono (Finset.coe_subset.mpr hE))]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Finset.mem_image_of_mem κ h), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, h2⟩
    obtain ⟨e', he', hee⟩ := Finset.mem_image.mp h
    exact (hκ (hE he') he hee) ▸ he'

section coarse

variable {cfg : Bond → Bool} {b c : Site}

theorem b1b_F1 (hc : c ∈ cluster cfg b) (hfin : (cluster cfg b).Finite) {e : Bond}
    (he : e ∈ pivotalBonds cfg b c) {u : Site} (hu : u ∈ cluster cfg b) :
    b1b_key cfg b c e < b1b_cpos cfg b c u ↔ e ∈ pivotalBonds cfg b u := by
  obtain ⟨B, q, cq, hb, -, hr⟩ := b1b_full hc hfin
  rw [b1b_joined cq hb] at hu
  obtain ⟨t, -, hut⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
  rw [← hr] at he
  obtain ⟨j, rfl⟩ := he
  rw [b1b_key_full cq hb hr, b1b_cpos_full cq hb hr hut, b1b_piv_chain cq hb hut]

theorem b1b_key_range (hc : c ∈ cluster cfg b) (hfin : (cluster cfg b).Finite)
    (P : Finset Bond) (hP : ∀ e, e ∈ P ↔ e ∈ pivotalBonds cfg b c) :
    Set.InjOn (b1b_key cfg b c) ↑P ∧
      P.image (b1b_key cfg b c) = Finset.range (pivotalDist cfg b c) := by
  obtain ⟨B, q, cq, hbB, -, hr⟩ := b1b_full hc hfin
  have hP' : ∀ e, e ∈ P ↔ ∃ j, q j = e := fun e => by rw [hP, ← hr]; rfl
  constructor
  · intro e he e' he' h
    obtain ⟨j, rfl⟩ := (hP' e).mp he
    obtain ⟨j', rfl⟩ := (hP' e').mp he'
    rw [b1b_key_full cq hbB hr, b1b_key_full cq hbB hr] at h
    exact congrArg q (Fin.ext h)
  · ext t
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨j, rfl⟩ := (hP' e).mp he
      rw [b1b_key_full cq hbB hr]; exact j.isLt
    · intro ht
      exact ⟨q ⟨t, ht⟩, (hP' _).mpr ⟨_, rfl⟩, by rw [b1b_key_full cq hbB hr]⟩

variable {d : ℕ} {A : Auxiliary556.Tuple (d + 1)} {p : Fin d → Bond}

theorem b1b_chosen_piv (cA : Chain cfg A p) (hb : b ∈ A 0) (hc : c ∈ A (Fin.last d))
    (j : Fin d) : p j ∈ pivotalBonds cfg b c :=
  (b1b_piv_chain cA hb hc j).mpr (by simp)

/-- The chosen bonds before a vertex are counted by its piece. -/
theorem b1b_rank_vertex (hfin : (cluster cfg b).Finite) (cA : Chain cfg A p) (hb : b ∈ A 0)
    (hc : c ∈ A (Fin.last d)) {u : Site} {m : Fin (d + 1)} (hu : u ∈ A m) :
    ((Finset.univ.image p).filter fun e' =>
      b1b_key cfg b c e' < b1b_cpos cfg b c u).card = m.val := by
  have hcc : c ∈ cluster cfg b := by
    rw [b1b_joined cA hb]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hc)
  have huc : u ∈ cluster cfg b := by
    rw [b1b_joined cA hb]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hu)
  have : (Finset.univ.image p).filter (fun e' => b1b_key cfg b c e' < b1b_cpos cfg b c u) =
      ((Finset.univ : Finset (Fin d)).filter fun j => j.val < m.val).image p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨j, (b1b_piv_chain cA hb hu j).mp
        ((b1b_F1 hcc hfin (b1b_chosen_piv cA hb hc j) huc).mp h), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, (b1b_F1 hcc hfin (b1b_chosen_piv cA hb hc j) huc).mpr
        ((b1b_piv_chain cA hb hu j).mpr hj)⟩
  rw [this, b1b_card_first cA m.val (by omega)]

/-- The chosen bonds before a pivotal bond inside a piece are counted by the piece. -/
theorem b1b_rank_bond (hfin : (cluster cfg b).Finite) (cA : Chain cfg A p) (hb : b ∈ A 0)
    (hc : c ∈ A (Fin.last d)) {e : Bond} (he : e ∈ pivotalBonds cfg b c)
    {m : Fin (d + 1)} (hem : ∀ s ∈ e.val, s ∈ A m) :
    ((Finset.univ.image p).filter fun e' =>
      b1b_key cfg b c e' < b1b_key cfg b c e).card = m.val := by
  have hcc : c ∈ cluster cfg b := by
    rw [b1b_joined cA hb]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hc)
  obtain ⟨B, q, cq, hbB, -, hr⟩ := b1b_full hcc hfin
  have he' := he
  rw [← hr] at he'
  obtain ⟨j, rfl⟩ := he'
  obtain ⟨z, hz, w, -, hzw⟩ := cq.fits j
  have hzm : z ∈ A m := hem z (by rw [hzw]; exact Sym2.mem_mk_left z w)
  have h1 : b1b_cpos cfg b c z = j.val := by rw [b1b_cpos_full cq hbB hr hz]; simp
  rw [b1b_key_full cq hbB hr j, ← h1]
  exact b1b_rank_vertex hfin cA hb hc hzm

/-- The gap of a piece: its pivotal distance in the closed configuration, as a rank count. -/
theorem b1b_gap (hfin : (cluster cfg b).Finite) (cA : Chain cfg A p) (hb : b ∈ A 0)
    (hc : c ∈ A (Fin.last d)) (P : Finset Bond)
    (hP : ∀ e, e ∈ P ↔ e ∈ pivotalBonds cfg b c)
    {m : Fin (d + 1)} {a b' : Site} (ha : a ∈ A m) (hb' : b' ∈ A m)
    (hen : (m.val = 0 ∧ a = b) ∨ ∃ j : Fin d, j.succ = m ∧ ∃ u ∈ A j.castSucc,
      (p j).val = s(u, a))
    (hex : (m = Fin.last d ∧ b' = c) ∨ ∃ k : Fin d, k.castSucc = m ∧ ∃ w ∈ A k.succ,
      (p k).val = s(b', w)) :
    (P.filter fun e => e ∉ Finset.univ.image p ∧
        ((Finset.univ.image p).filter fun e' =>
          b1b_key cfg b c e' < b1b_key cfg b c e).card + 1 = m.val + 1).card =
      pivotalDist (Auxiliary107.setBonds (Finset.univ.image p) false cfg) a b' := by
  unfold pivotalDist
  rw [b1b_piece_piv cA hb hc ha hb' hen hex, ← Set.ncard_coe_finset]
  congr 1
  ext e
  rw [Finset.mem_coe, Finset.mem_filter, hP]
  constructor
  · rintro ⟨hpiv, hn, hr⟩
    obtain ⟨m', hm'⟩ := exists_piece cA hb hpiv hn
    rw [b1b_rank_bond hfin cA hb hc hpiv hm'] at hr
    have : m' = m := Fin.ext (by omega)
    subst this
    exact ⟨hpiv, hn, hm'⟩
  · rintro ⟨hpiv, hn, hem⟩
    exact ⟨hpiv, hn, by rw [b1b_rank_bond hfin cA hb hc hpiv hem]⟩

end coarse

end
end ClockClosureCutCycleIdentification
end Z6
