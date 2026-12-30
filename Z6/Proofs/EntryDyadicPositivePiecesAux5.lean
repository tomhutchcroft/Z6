module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.ClusterConditioning
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity

/-! # The dyadic grid of intensities and the two-point function at zero intensity -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- A grid of intensities at which a continuous monotone function takes the values `2^k`. -/
theorem exists_grid {χ : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hc : ContinuousOn χ (Icc 0 β))
    (hm : ∀ x ∈ Icc 0 β, ∀ y ∈ Icc 0 β, x ≤ y → χ x ≤ χ y) (h0 : χ 0 = 1) (N : ℕ)
    (hN1 : (2 : ℝ) ^ N ≤ χ β) (hN2 : χ β < 2 ^ (N + 1)) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (N + 1) = β ∧ (∀ k, t k ∈ Icc 0 β) ∧ (∀ k, t k ≤ t (k + 1)) ∧
      (∀ k ≤ N, (2 : ℝ) ^ k ≤ χ (t k)) ∧ (∀ k ≤ N, χ (t (k + 1)) ≤ 2 ^ (k + 1)) ∧
      (∀ k, N + 1 ≤ k → t k = β) := by
  have hex : ∀ k : ℕ, ∃ s : ℝ, 1 ≤ k ∧ k ≤ N → s ∈ Icc 0 β ∧ χ s = 2 ^ k := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ N
    · have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ k ≤ χ β := (pow_le_pow_right₀ (by norm_num) hk.2).trans hN1
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hβ hc ⟨by rw [h0]; exact h1, h2⟩
      exact ⟨s, fun _ => ⟨hs, hs'⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using hex
  let t : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ N then g k else β
  have hb0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ⟩
  have hbb : β ∈ Icc 0 β := ⟨hβ, le_rfl⟩
  have htm : ∀ k, t k ∈ Icc 0 β := by
    intro k
    simp only [t]
    split_ifs with h1 h2
    · exact hb0
    · exact (hg k ⟨by omega, h2⟩).1
    · exact hbb
  have htχ : ∀ k, 1 ≤ k → k ≤ N → χ (t k) = 2 ^ k := by
    intro k h1 h2
    have hk0 : k ≠ 0 := by omega
    have : t k = g k := by simp [t, hk0, h2]
    rw [this]
    exact (hg k ⟨h1, h2⟩).2
  have hge : ∀ k, N + 1 ≤ k → t k = β := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : ¬ k ≤ N := by omega
    simp [t, hk0, hk1]
  refine ⟨t, by simp [t], hge _ le_rfl, htm, ?_, ?_, ?_, hge⟩
  · intro k
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · by_cases hk0 : k = 0
      · subst hk0; simpa [t] using (htm 1).1
      · -- both in the grid or the right one is `β`
        by_cases hk1 : k + 1 ≤ N
        · by_contra hlt
          replace hlt := not_le.mp hlt
          have := hm _ (htm (k + 1)) _ (htm k) hlt.le
          rw [htχ (k + 1) (by omega) hk1, htχ k (by omega) (by omega)] at this
          have : (2 : ℝ) ^ k < 2 ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
          linarith
        · rw [hge (k + 1) (by omega)]; exact (htm k).2
    · rw [hge k hk, hge (k + 1) (by omega)]
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [t, h0]
    · rw [htχ k (by omega) hk]
  · intro k hk
    by_cases hk1 : k + 1 ≤ N
    · rw [htχ (k + 1) (by omega) hk1]
    · have : k = N := by omega
      subst this
      rw [hge (k + 1) le_rfl]; exact hN2.le

theorem twoPoint_zero (L : ℕ) : twoPoint L 0 = atm := by
  have hm : (∑' z, twoPoint L 0 z) = 1 := by
    rw [tsum_twoPoint, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have h0 : twoPoint L 0 0 = 1 := by
    simp [twoPoint, show {ω : Bond → Bool | (0 : Fin 6 → ℤ) ∈ cluster ω 0} = univ from
      Set.eq_univ_of_forall fun _ => Relation.ReflTransGen.refl]
  funext z
  by_cases hz : z = 0
  · simp [hz, h0, atm]
  · have h := sum_le_tsum (f := twoPoint L 0) ({0, z} : Finset (Fin 6 → ℤ))
    rw [Finset.sum_pair (Ne.symm hz), hm, h0] at h
    have h' := (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp
      (show 1 + twoPoint L 0 z ≤ 1 + 0 by simpa using h)
    simp [atm, hz, nonpos_iff_eq_zero.mp h']

theorem chiReal_zero (L : ℕ) : chiReal L 0 = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

theorem cp_atm (n : ℕ) : cp atm (n + 1) = atm := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cp_succ, ih]
    have : atm ⋆ᵣ₊ atm = atm := atm_conv atm
    exact this

end Auxiliary523

end Z6

end
