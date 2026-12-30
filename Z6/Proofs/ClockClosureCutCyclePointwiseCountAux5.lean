module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux4
import all Z6.Proofs.PathSwitchingCollapseIdentityAux

/-!
# Decoding the switched integrand

A cluster tuple of the configuration with the interior bonds closed, joined by them, is a cluster
of the configuration at position zero and a chain of seed pieces from `b` to `c` whose union is
one cluster.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

theorem b1b_rot (n : ℕ) (e : Fin n) :
    (finRotate n e).val = if e.val + 1 = n then 0 else e.val + 1 := by
  cases n with
  | zero => exact e.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : e = Fin.last m
    · subst h; simp
    · have : (e : ℕ) ≠ m := fun h' => h (Fin.ext (by simp; omega))
      simp [h, this]

theorem b1b_rot_symm (n : ℕ) (q : Fin n) (hq : q.val ≠ 0) :
    ((finRotate n).symm q).val = q.val - 1 := by
  have h := b1b_rot n ((finRotate n).symm q)
  rw [Equiv.apply_symm_apply] at h
  split_ifs at h <;> omega

/-- The chosen interior bonds as a tuple indexed by the seed contacts. -/
@[expose] def b1b_pOf {k : ℕ} (R : b1b_Ins k ↪ Bond) : Fin (2 * k - 2) → Bond :=
  fun s => R ⟨⟨s.val + 1, by have := s.isLt; omega⟩, by have := s.isLt; simp only; omega⟩

section dec

variable {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool} {A : Fin (2 * k) → Finset Site}
  {ℓ : Fin (2 * k) → Site × Site} {R : b1b_Ins k ↪ Bond}

theorem b1b_closed_eq (R : b1b_Ins k ↪ Bond) :
    b1b_closed cfg R = Auxiliary107.setBonds (Finset.univ.image (b1b_pOf R)) false cfg := by
  funext e
  unfold b1b_closed Auxiliary107.setBonds
  have h : e ∈ Set.range R ↔ e ∈ Finset.univ.image (b1b_pOf R) := by
    simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨v, hv⟩, h1, h2⟩, rfl⟩
      refine ⟨⟨v - 1, by simp only at h1 h2; omega⟩, ?_⟩
      unfold b1b_pOf
      congr 3
      simp only at h1 ⊢; omega
    · rintro ⟨s, rfl⟩
      exact ⟨_, rfl⟩
  by_cases he : e ∈ Set.range R
  · rw [b1b_ite_pos he, b1b_ite_pos (h.mp he)]
  · rw [b1b_ite_neg he, b1b_ite_neg (fun h' => he (h.mpr h'))]

theorem b1b_tail_inj (hinj : Function.Injective A) : Function.Injective (b1b_tail hk A) := by
  intro s t h
  have := hinj h
  exact Fin.ext (by have := congrArg Fin.val this; simp only at this; omega)

/-- The interior contacts as seed contacts. -/
theorem b1b_inner (hP : b1b_PL L k hk cfg A ℓ R) (s : Fin (2 * k - 2)) :
    (ℓ ⟨s.val + 1, by have := s.isLt; omega⟩).1 ∈ b1b_tail hk A s.castSucc ∧
      (ℓ ⟨s.val + 1, by have := s.isLt; omega⟩).2 ∈ b1b_tail hk A s.succ ∧
      (b1b_pOf R s).val = s((ℓ ⟨s.val + 1, by have := s.isLt; omega⟩).1,
        (ℓ ⟨s.val + 1, by have := s.isLt; omega⟩).2) := by
  obtain ⟨-, -, hR, hend⟩ := hP
  have he := hend ⟨s.val + 1, by have := s.isLt; omega⟩
  refine ⟨he.1, ?_, (hR _).2.2⟩
  have hr : finRotate (2 * k) ⟨s.val + 1, by have := s.isLt; omega⟩ =
      ⟨s.val + 1 + 1, by have := s.isLt; omega⟩ := by
    apply Fin.ext
    rw [b1b_rot]
    have := s.isLt
    simp only
    split_ifs <;> omega
  have h2 := he.2
  rw [hr] at h2
  exact h2

theorem b1b_first (hP : b1b_PL L k hk cfg A ℓ R) :
    (ℓ ⟨0, by omega⟩).2 ∈ b1b_tail hk A 0 := by
  have he := (hP.2.2.2 ⟨0, by omega⟩).2
  have hr : finRotate (2 * k) ⟨0, by omega⟩ = ⟨0 + 1, by omega⟩ := by
    apply Fin.ext
    rw [b1b_rot]
    simp only
    split_ifs <;> omega
  rw [hr] at he
  exact he

theorem b1b_last (hP : b1b_PL L k hk cfg A ℓ R) :
    (ℓ ⟨2 * k - 1, by omega⟩).1 ∈ b1b_tail hk A (Fin.last _) := by
  have he := (hP.2.2.2 ⟨2 * k - 1, by omega⟩).1
  have : A ⟨2 * k - 1, by omega⟩ = b1b_tail hk A (Fin.last _) := by
    unfold b1b_tail
    congr 1
    exact Fin.ext (by simp; omega)
  rw [this] at he
  exact he

theorem b1b_last' (hP : b1b_PL L k hk cfg A ℓ R) :
    (ℓ ⟨2 * k - 1, by omega⟩).2 ∈ A ⟨0, by omega⟩ := by
  have he := (hP.2.2.2 ⟨2 * k - 1, by omega⟩).2
  have hr : finRotate (2 * k) ⟨2 * k - 1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [b1b_rot]
    simp only
    split_ifs <;> omega
  rw [hr] at he
  exact he

theorem b1b_chain (hP : b1b_PL L k hk cfg A ℓ R) : Chain cfg (b1b_tail hk A) (b1b_pOf R) := by
  have hP' := hP
  obtain ⟨⟨-, hinj⟩, hcl, hR, -⟩ := hP'
  refine ⟨?_, fun s => ?_, ?_⟩
  · rw [← b1b_closed_eq R]
    show Function.Injective (b1b_tail hk A) ∧
      ∀ j, ((b1b_tail hk A j : Finset Site) : Set Site) ∈ clusters (b1b_closed cfg R)
    exact ⟨b1b_tail_inj hinj, fun t => hcl _⟩
  · obtain ⟨h1, h2, h3⟩ := b1b_inner hP s
    exact ⟨_, h1, _, h2, h3⟩
  · intro e he
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp he
    exact (hR _).1

/-- Position zero is a cluster of the configuration, disjoint from the seed. -/
theorem b1b_zero_cluster (hP : b1b_PL L k hk cfg A ℓ R) :
    (A ⟨0, by omega⟩ : Set Site) ∈ clusters cfg ∧
      ∀ u ∈ A ⟨0, by omega⟩, u ∉ pathUnion (b1b_tail hk A) := by
  have hP' := hP
  obtain ⟨⟨h0, hinj⟩, hcl, -, -⟩ := hP
  have hdis : ∀ u ∈ A ⟨0, by omega⟩, u ∉ pathUnion (b1b_tail hk A) := by
    intro u hu hm
    obtain ⟨l, hl, hul⟩ := (b1b_tail_mem hk A).mp hm
    exact hl (congrArg Fin.val (b1b_same_of hinj hcl hul hu))
  refine ⟨?_, hdis⟩
  have hc := Auxiliary556.component (hcl ⟨0, by omega⟩) h0
  have hag : ∀ e : Bond, (∃ a ∈ (A ⟨0, by omega⟩ : Set Site), a ∈ e.val) →
      b1b_closed cfg R e = cfg e := by
    rintro e ⟨a, ha, hae⟩
    rw [b1b_closed_eq R]
    unfold Auxiliary107.setBonds
    have hn : e ∉ Finset.univ.image (b1b_pOf R) := by
      intro he
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h1, h2, h3⟩ := b1b_inner hP' s
      rw [h3] at hae
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · exact hdis _ ha (Auxiliary556.included _ _ h1)
      · exact hdis _ ha (Auxiliary556.included _ _ h2)
    rw [b1b_ite_neg hn]
  have heq := b1b_cluster_agree (ω := b1b_closed cfg R) (ω' := cfg) hc.symm.le hag
  exact ⟨0, heq.trans hc.symm⟩

end dec

end
end ClockClosureCutCycleIdentification
end Z6
