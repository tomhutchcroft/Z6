module

public import Mathlib

/-!
# Marked transform factorized equation: counting the unordered partitions
-/

public section

open Finset
open scoped ComplexConjugate

namespace Z6
namespace Auxiliary807

/-- The one-sided singleton partitions: the side consisting of the root label alone, or the complement of a point. -/
def sing (n : ℕ) (i : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  open Classical in if i = 0 then {0} else Finset.univ.erase i

theorem sing_zero (n : ℕ) : sing n 0 = {0} := by simp [sing]

theorem sing_ne (n : ℕ) {i : Fin (n + 2)} (hi : i ≠ 0) : sing n i = Finset.univ.erase i := by
  simp [sing, hi]

theorem sing_card (n : ℕ) (i : Fin (n + 2)) :
    (sing n i).card = if i = 0 then 1 else n + 1 := by
  classical
  by_cases hi : i = 0
  · simp [sing, hi]
  · simp [sing_ne n hi, hi, Finset.card_erase_of_mem]

theorem sing_compl_card (n : ℕ) (i : Fin (n + 2)) :
    (sing n i)ᶜ.card = if i = 0 then n + 1 else 1 := by
  classical
  rw [Finset.card_compl, sing_card]
  by_cases hi : i = 0 <;> simp [hi]

theorem zero_mem_sing (n : ℕ) (i : Fin (n + 2)) : (0 : Fin (n + 2)) ∈ sing n i := by
  classical
  by_cases hi : i = 0
  · simp [sing, hi]
  · simp [sing_ne n hi, Ne.symm hi]

theorem sing_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (sing n) := by
  classical
  intro i j hij
  have hc := congrArg Finset.card hij
  rw [sing_card, sing_card] at hc
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · rw [hi, hj]
  · simp [hi, hj] at hc; omega
  · simp [hi, hj] at hc; omega
  · rw [sing_ne n hi, sing_ne n hj] at hij
    by_contra hne
    have : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← hij] at this
    exact (Finset.notMem_erase i _) this

theorem card_parts_le (n : ℕ) (parts : Finset (Finset (Fin (n + 2)))) :
    parts.card ≤ 2 ^ (n + 2) := by
  classical
  calc parts.card ≤ (Finset.univ : Finset (Finset (Fin (n + 2)))).card :=
        Finset.card_le_univ _
    _ = 2 ^ (n + 2) := by simp

/-- Combinatorial core of the factorized equation. -/
theorem core_sum (n : ℕ) (hn : 1 ≤ n)
    (parts parts2 : Finset (Finset (Fin (n + 2))))
    (hparts : ∀ I, I ∈ parts ↔ 0 ∈ I ∧ Iᶜ.Nonempty)
    (hparts2 : ∀ I, I ∈ parts2 ↔ 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
    (T S : Finset (Fin (n + 2)) → ℂ) (P : Fin (n + 2) → ℝ) (Fv : ℂ) (δ : ℝ)
    (hA : ∀ I ∈ parts2, ‖T I - S I * S Iᶜ‖ < δ)
    (hB : ∀ i, ‖T (sing n i) - (P i : ℂ) * Fv‖ < δ) :
    ‖∑ I ∈ parts, T I - ((∑ i, P i : ℝ) • Fv + ∑ I ∈ parts2, S I * S Iᶜ)‖ <
      2 ^ (n + 2) * δ := by
  classical
  have hsub2 : parts2 ⊆ parts := by
    intro I hI
    obtain ⟨h0, h2, h3⟩ := (hparts2 I).mp hI
    exact (hparts I).mpr ⟨h0, Finset.card_pos.mp (by omega)⟩
  have hsing_mem : ∀ i, sing n i ∈ parts := by
    intro i
    rw [hparts]
    refine ⟨zero_mem_sing n i, Finset.card_pos.mp ?_⟩
    rw [sing_compl_card]
    split_ifs <;> omega
  have hdisj : Disjoint parts2 (Finset.univ.image (sing n)) := by
    rw [Finset.disjoint_left]
    intro I hI hI'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hI'
    obtain ⟨-, h2, h3⟩ := (hparts2 _).mp hI
    rw [sing_card] at h2
    rw [sing_compl_card] at h3
    by_cases hi : i = 0 <;> simp [hi] at h2 h3
  have hunion : parts = parts2 ∪ Finset.univ.image (sing n) := by
    ext I
    constructor
    · intro hI
      obtain ⟨h0, hne⟩ := (hparts I).mp hI
      by_cases h2 : 2 ≤ I.card
      · by_cases h3 : 2 ≤ Iᶜ.card
        · exact Finset.mem_union_left _ ((hparts2 I).mpr ⟨h0, h2, h3⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
          have h1 : Iᶜ.card = 1 := by
            have := Finset.card_pos.mpr hne
            omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          have hj0 : j ≠ 0 := by
            intro hj0
            have : (0 : Fin (n + 2)) ∈ Iᶜ := by rw [hj, hj0]; simp
            exact (Finset.mem_compl.mp this) h0
          refine ⟨j, Finset.mem_univ _, ?_⟩
          rw [sing_ne n hj0]
          have : I = (Iᶜ)ᶜ := (compl_compl I).symm
          rw [this, hj, Finset.compl_singleton]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩)
        have h1 : I.card = 1 := by
          have := Finset.card_pos.mpr ⟨0, h0⟩
          omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [sing_zero]
        rw [ha] at h0 ⊢
        simp at h0
        rw [h0]
    · intro hI
      rcases Finset.mem_union.mp hI with h | h
      · exact hsub2 h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
        exact hsing_mem i
  have hsum : ∑ I ∈ parts, T I = ∑ I ∈ parts2, T I + ∑ i, T (sing n i) := by
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h => sing_injective n hn h)]
  have hcard : parts2.card + (n + 2) ≤ 2 ^ (n + 2) := by
    have h1 := card_parts_le n parts
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (sing_injective n hn)] at h1
    simpa using h1
  have hsplit : ∑ I ∈ parts, T I - ((∑ i, P i : ℝ) • Fv + ∑ I ∈ parts2, S I * S Iᶜ) =
      ∑ I ∈ parts2, (T I - S I * S Iᶜ) + ∑ i, (T (sing n i) - (P i : ℂ) * Fv) := by
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.real_smul,
      Complex.ofReal_sum]
    ring
  rw [hsplit]
  have h1 : ‖∑ I ∈ parts2, (T I - S I * S Iᶜ)‖ ≤ parts2.card * δ :=
    (norm_sum_le _ _).trans (by
      calc ∑ I ∈ parts2, ‖T I - S I * S Iᶜ‖ ≤ ∑ _I ∈ parts2, δ :=
            Finset.sum_le_sum fun I hI => (hA I hI).le
        _ = parts2.card * δ := by simp)
  have h2 : ‖∑ i, (T (sing n i) - (P i : ℂ) * Fv)‖ < (n + 2) * δ :=
    (norm_sum_le _ _).trans_lt (by
      calc ∑ i, ‖T (sing n i) - (P i : ℂ) * Fv‖ < ∑ _i : Fin (n + 2), δ :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hB i
        _ = (n + 2) * δ := by simp)
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) (hB 0)
  calc _ ≤ ‖∑ I ∈ parts2, (T I - S I * S Iᶜ)‖ + ‖∑ i, (T (sing n i) - (P i : ℂ) * Fv)‖ :=
        norm_add_le _ _
    _ < parts2.card * δ + (n + 2) * δ := add_lt_add_of_le_of_lt h1 h2
    _ = (parts2.card + (n + 2) : ℕ) * δ := by push_cast; ring
    _ ≤ 2 ^ (n + 2) * δ := by
        gcongr
        exact_mod_cast hcard

end Auxiliary807
end Z6

end
