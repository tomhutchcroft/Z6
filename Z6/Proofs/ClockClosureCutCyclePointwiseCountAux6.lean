module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux5

/-!
# Entry and exit labels of the seed pieces

The forward map from the switched integrand to the seed integrand: the clusters, contact labels
and the chosen cut subset, its support and its value.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

section dec

variable {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool} {A : Fin (2 * k) → Finset Site}
  {ℓ : Fin (2 * k) → Site × Site} {R : b1b_Ins k ↪ Bond}

/-- The entry label of a seed piece. -/
theorem b1b_entry (hP : b1b_PL L k hk cfg A ℓ R) (m : Fin (2 * k - 2 + 1)) :
    (ℓ ⟨m.val, by have := m.isLt; omega⟩).2 ∈ b1b_tail hk A m ∧
      ((m.val = 0 ∧ (ℓ ⟨m.val, by have := m.isLt; omega⟩).2 = (ℓ ⟨0, by omega⟩).2) ∨
        ∃ j : Fin (2 * k - 2), j.succ = m ∧ ∃ u ∈ b1b_tail hk A j.castSucc,
          (b1b_pOf R j).val = s(u, (ℓ ⟨m.val, by have := m.isLt; omega⟩).2)) := by
  have hm := m.isLt
  constructor
  · have he := (hP.2.2.2 ⟨m.val, by omega⟩).2
    have hr : finRotate (2 * k) ⟨m.val, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [b1b_rot]
      simp only
      split_ifs <;> omega
    rw [hr] at he
    exact he
  · by_cases h0 : m.val = 0
    · left
      refine ⟨h0, ?_⟩
      have : (⟨m.val, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := Fin.ext h0
      rw [this]
    · right
      let j : Fin (2 * k - 2) := ⟨m.val - 1, by omega⟩
      obtain ⟨h1, -, h3⟩ := b1b_inner hP j
      have e1 : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (2 * k)) = ⟨m.val, by omega⟩ :=
        Fin.ext (by simp only [j]; omega)
      rw [e1] at h1 h3
      exact ⟨j, Fin.ext (by simp only [j, Fin.val_succ]; omega), _, h1, h3⟩

/-- The exit label of a seed piece. -/
theorem b1b_exit (hP : b1b_PL L k hk cfg A ℓ R) (m : Fin (2 * k - 2 + 1)) :
    (ℓ ⟨m.val + 1, by have := m.isLt; omega⟩).1 ∈ b1b_tail hk A m ∧
      ((m = Fin.last _ ∧ (ℓ ⟨m.val + 1, by have := m.isLt; omega⟩).1 =
          (ℓ ⟨2 * k - 1, by omega⟩).1) ∨
        ∃ k' : Fin (2 * k - 2), k'.castSucc = m ∧ ∃ w ∈ b1b_tail hk A k'.succ,
          (b1b_pOf R k').val = s((ℓ ⟨m.val + 1, by have := m.isLt; omega⟩).1, w)) := by
  have hm := m.isLt
  refine ⟨(hP.2.2.2 ⟨m.val + 1, by omega⟩).1, ?_⟩
  by_cases hl : m.val = 2 * k - 2
  · left
    refine ⟨Fin.ext (by simp [hl]), ?_⟩
    have : (⟨m.val + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := Fin.ext (by
      simp only; omega)
    rw [this]
  · right
    let k' : Fin (2 * k - 2) := ⟨m.val, by omega⟩
    obtain ⟨-, h2, h3⟩ := b1b_inner hP k'
    exact ⟨k', Fin.ext rfl, _, h2, h3⟩

theorem b1b_cc (hP : b1b_PL L k hk cfg A ℓ R) :
    cluster cfg (ℓ ⟨0, by omega⟩).2 = pathUnion (b1b_tail hk A) :=
  b1b_joined (b1b_chain hP) (b1b_first hP)

theorem b1b_ccmem (hP : b1b_PL L k hk cfg A ℓ R) :
    (ℓ ⟨2 * k - 1, by omega⟩).1 ∈ cluster cfg (ℓ ⟨0, by omega⟩).2 := by
  rw [b1b_cc hP]; exact Finset.mem_coe.mpr (Auxiliary556.included _ _ (b1b_last hP))

theorem b1b_EP (hP : b1b_PL L k hk cfg A ℓ R) :
    Finset.univ.image (b1b_pOf R) ⊆ (pivotalBonds_finite (b1b_ccmem hP)).toFinset := by
  intro e he
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp he
  exact (Set.Finite.mem_toFinset _).mpr
    (b1b_chosen_piv (b1b_chain hP) (b1b_first hP) (b1b_last hP) s)

end dec

/-- The forward clusters: position zero and the seed. -/
@[expose] def b1b_fwdA {k : ℕ} (hk : 1 ≤ k) (A : Fin (2 * k) → Finset Site) :
    Fin (ContactGraph.cycle 1).n → Finset Site :=
  fun l => if l.val = 0 then A ⟨0, by omega⟩ else pathUnion (b1b_tail hk A)

/-- The forward contact labels: the two contacts of position zero. -/
@[expose] def b1b_fwdl {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (2 * k) → Site × Site) :
    Fin (ContactGraph.cycle 1).m → Site × Site :=
  fun e => if e.val = 0 then ℓ ⟨0, by omega⟩ else ℓ ⟨2 * k - 1, by omega⟩

/-- The forward cut subset: the ranks of the chosen bonds. -/
@[expose] def b1b_fwdS {k : ℕ} (hk : 1 ≤ k) (cfg : Bond → Bool) (ℓ : Fin (2 * k) → Site × Site)
    (R : b1b_Ins k ↪ Bond) : Finset ℕ :=
  (Finset.univ.image (b1b_pOf R)).image
    (b1b_key cfg (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1)

theorem b1b_fwdA0 {k : ℕ} (hk : 1 ≤ k) (A : Fin (2 * k) → Finset Site) :
    b1b_fwdA hk A ⟨0, show 0 < 2 * 1 by norm_num⟩ = A ⟨0, by omega⟩ := b1b_ite_pos rfl _ _

theorem b1b_fwdA1 {k : ℕ} (hk : 1 ≤ k) (A : Fin (2 * k) → Finset Site) :
    b1b_fwdA hk A ⟨1, show 1 < 2 * 1 by norm_num⟩ = pathUnion (b1b_tail hk A) :=
  b1b_ite_neg one_ne_zero _ _

theorem b1b_fwdl0 {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (2 * k) → Site × Site) :
    b1b_fwdl hk ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩ = ℓ ⟨0, by omega⟩ := b1b_ite_pos rfl _ _

theorem b1b_fwdl1 {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (2 * k) → Site × Site) :
    b1b_fwdl hk ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩ = ℓ ⟨2 * k - 1, by omega⟩ :=
  b1b_ite_neg one_ne_zero _ _

section fwd

variable {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool} {A : Fin (2 * k) → Finset Site}
  {ℓ : Fin (2 * k) → Site × Site} {R : b1b_Ins k ↪ Bond}

theorem b1b_fwd_PR (hP : b1b_PL L k hk cfg A ℓ R) :
    b1b_PR k cfg (b1b_fwdA hk A) (b1b_fwdl hk ℓ) (b1b_fwdS hk cfg ℓ R) := by
  have cA := b1b_chain hP
  have hb := b1b_first hP
  have hc := b1b_last hP
  have hcl := b1b_cc hP
  obtain ⟨hz, hdis⟩ := b1b_zero_cluster hP
  have hbU : (ℓ ⟨0, by omega⟩).2 ∈ pathUnion (b1b_tail hk A) := Auxiliary556.included _ _ hb
  have hcU : (ℓ ⟨2 * k - 1, by omega⟩).1 ∈ pathUnion (b1b_tail hk A) := Auxiliary556.included _ _ hc
  have key : A ⟨0, by omega⟩ ≠ pathUnion (b1b_tail hk A) := fun h' => hdis _ (h' ▸ hbU) hbU
  unfold b1b_PR
  rw [b1b_fwdA0, b1b_fwdA1, b1b_fwdl0, b1b_fwdl1]
  refine ⟨⟨⟨fun l => ?_, ?_⟩, hP.1.1⟩, ⟨(hP.2.2.2 ⟨0, by omega⟩).1, hbU⟩, ⟨hcU, b1b_last' hP⟩, ?_⟩
  · unfold b1b_fwdA
    by_cases hl : l.val = 0
    · rw [b1b_ite_pos hl]; exact hz
    · rw [b1b_ite_neg hl]; exact ⟨_, hcl⟩
  · intro l1 l2 h
    by_contra hne
    have hv : ∀ l : Fin (ContactGraph.cycle 1).n, l.val = 0 ∨ l.val = 1 := fun l => by
      have : l.val < 2 := l.isLt
      omega
    unfold b1b_fwdA at h
    rcases hv l1 with h1 | h1 <;> rcases hv l2 with h2 | h2
    · exact hne (Fin.ext (h1.trans h2.symm))
    · rw [b1b_ite_pos h1, b1b_ite_neg (by omega)] at h; exact key h
    · rw [b1b_ite_neg (by omega), b1b_ite_pos h2] at h; exact key h.symm
    · exact hne (Fin.ext (h1.trans h2.symm))
  · rw [Finset.mem_powersetCard]
    obtain ⟨hinj, himg⟩ := b1b_key_range (b1b_ccmem hP) (Set.toFinite _ |>.subset
      (by rw [hcl])) (pivotalBonds_finite (b1b_ccmem hP)).toFinset
      (fun e => Set.Finite.mem_toFinset _)
    unfold b1b_fwdS
    constructor
    · rw [← himg]; exact Finset.image_subset_image (b1b_EP hP)
    · rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (b1b_EP hP))),
        Finset.card_image_of_injective _ (b1b_rigid cA), Finset.card_univ, Fintype.card_fin]

end fwd

theorem b1b_Xf (L k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (2 * k) → Site × Site) :
    (∏ e : Fin (2 * k), if 0 < e.val ∧ e.val + 1 < 2 * k then 1 else
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) =
      ENNReal.ofReal (interaction L ((ℓ ⟨0, by omega⟩).2 - (ℓ ⟨0, by omega⟩).1)) *
        ENNReal.ofReal (interaction L ((ℓ ⟨2 * k - 1, by omega⟩).2 -
          (ℓ ⟨2 * k - 1, by omega⟩).1)) := by
  have h1 : ∀ e ∈ (Finset.univ : Finset (Fin (2 * k))),
      e ≠ ⟨0, by omega⟩ ∧ e ≠ ⟨2 * k - 1, by omega⟩ →
      (if 0 < e.val ∧ e.val + 1 < 2 * k then 1 else
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) = 1 := by
    intro e _ h
    have h1 : e.val ≠ 0 := fun h' => h.1 (Fin.ext h')
    have h2 : e.val ≠ 2 * k - 1 := fun h' => h.2 (Fin.ext h')
    have := e.isLt
    exact b1b_ite_pos ⟨by omega, by omega⟩ _ _
  rw [Finset.prod_eq_mul (⟨0, by omega⟩ : Fin (2 * k)) ⟨2 * k - 1, by omega⟩
    (fun h => by have := congrArg Fin.val h; simp at this; omega) h1 (by simp) (by simp)]
  rw [b1b_ite_neg (by simp), b1b_ite_neg (by simp only; omega)]

section val

variable {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool} {A : Fin (2 * k) → Finset Site}
  {ℓ : Fin (2 * k) → Site × Site} {R : b1b_Ins k ↪ Bond}

theorem b1b_G1 (hfin : ∀ x : Site, (cluster cfg x).Finite) (hP : b1b_PL L k hk cfg A ℓ R)
    (q : Fin (2 * k)) :
    (if q.val = 0 then 0 else
      ((Finset.range (pivotalDist cfg (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1)).filter
        fun e => e ∉ b1b_fwdS hk cfg ℓ R ∧
          ((b1b_fwdS hk cfg ℓ R).filter fun e' => e' < e).card + 1 = q.val).card) =
      b1b_gaps k (b1b_closed cfg R) ℓ q := by
  unfold b1b_gaps
  by_cases hq : q.val = 0
  · rw [b1b_ite_pos hq, b1b_ite_pos hq]
  rw [b1b_ite_neg hq, b1b_ite_neg hq]
  have hqlt := q.isLt
  let m : Fin (2 * k - 2 + 1) := ⟨q.val - 1, by omega⟩
  have hsymm : (finRotate (2 * k)).symm q = ⟨m.val, by omega⟩ :=
    Fin.ext (by rw [b1b_rot_symm _ _ hq])
  have hq' : (ℓ q).1 = (ℓ ⟨m.val + 1, by omega⟩).1 := by
    congr 2; exact Fin.ext (by simp only [m]; omega)
  have hqv : q.val = m.val + 1 := by simp only [m]; omega
  rw [hsymm, b1b_closed_eq R, hq', hqv]
  obtain ⟨ha, hen⟩ := b1b_entry hP m
  obtain ⟨hb', hex⟩ := b1b_exit hP m
  rw [← b1b_gap (hfin _) (b1b_chain hP) (b1b_first hP) (b1b_last hP)
    (pivotalBonds_finite (b1b_ccmem hP)).toFinset (fun e => Set.Finite.mem_toFinset _)
    ha hb' hen hex]
  obtain ⟨hinj, himg⟩ := b1b_key_range (b1b_ccmem hP) (hfin _)
    (pivotalBonds_finite (b1b_ccmem hP)).toFinset (fun e => Set.Finite.mem_toFinset _)
  unfold b1b_fwdS
  rw [← himg, b1b_tr_gap hinj (b1b_EP hP)]
  convert rfl

theorem b1b_G2 (hfin : ∀ x : Site, (cluster cfg x).Finite) (hP : b1b_PL L k hk cfg A ℓ R)
    {u : Site} (hu : u ∈ pathUnion (b1b_tail hk A)) :
    (⟨(((b1b_fwdS hk cfg ℓ R).filter fun e => e <
        (pivotalBonds (fun e => decide (e ∈ (TreeWitnesses.toBonds
            (pathUnion (b1b_tail hk A)).sym2).filter fun e => cfg e = true))
            (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1 ∩
          pivotalBonds (fun e => decide (e ∈ (TreeWitnesses.toBonds
            (pathUnion (b1b_tail hk A)).sym2).filter fun e => cfg e = true))
            (ℓ ⟨0, by omega⟩).2 u).ncard).card + 1) % (2 * k),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = b1b_pc A ⟨0, by omega⟩ u := by
  obtain ⟨m, -, hum⟩ := Finset.mem_biUnion.mp hu
  rw [b1b_internal_piv (b1b_cc hP), b1b_internal_piv (b1b_cc hP)]
  rw [show (pivotalBonds cfg (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1 ∩
      pivotalBonds cfg (ℓ ⟨0, by omega⟩).2 u).ncard =
      b1b_cpos cfg (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1 u from rfl]
  obtain ⟨hinj, -⟩ := b1b_key_range (b1b_ccmem hP) (hfin _)
    (pivotalBonds_finite (b1b_ccmem hP)).toFinset (fun e => Set.Finite.mem_toFinset _)
  unfold b1b_fwdS
  rw [b1b_tr_pos (hinj.mono (Finset.coe_subset.mpr (b1b_EP hP))),
    b1b_rank_vertex (hfin _) (b1b_chain hP) (b1b_first hP) (b1b_last hP) hum]
  have hm := m.isLt
  rw [b1b_pc_eq hk hP.1.2 hP.2.1 (l := ⟨m.val + 1, by omega⟩) (by simp) hum]
  exact Fin.ext (by simp only; rw [Nat.mod_eq_of_lt (by omega)])

theorem b1b_fwd_val (i : ℕ) (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞)
    (hfin : ∀ x : Site, (cluster cfg x).Finite) (hP : b1b_PL L k hk cfg A ℓ R) :
    b1b_valR L k hk i Φ cfg (b1b_fwdA hk A) (b1b_fwdl hk ℓ) (b1b_fwdS hk cfg ℓ R) =
      b1b_valL L k hk i Φ cfg A ℓ R := by
  unfold b1b_valR b1b_valL
  rw [b1b_fwdA0, b1b_fwdA1, b1b_fwdl0, b1b_fwdl1, b1b_Xf L k hk ℓ]
  congr 3
  unfold b1b_W
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  · funext q
    exact b1b_G1 hfin hP q
  · funext s
    exact b1b_G2 hfin hP (w s).2

end val

end
end ClockClosureCutCycleIdentification
end Z6
