module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux3
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux4

/-!
# The rank-two seed integrand

The labelled weight of the uncut seed with the cut and vertex test, written as a sum over the
contact labels and the chosen cut subsets.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

/-- The cut and vertex sum of the seed at a fixed chosen subset. -/
@[expose] def b1b_W (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool)
    (F : Finset Site) (b c : Site) (S : Finset ℕ) : ℝ≥0∞ :=
  ∑ v : Fin i → F,
    Φ (fun p : Fin (2 * k) => if p.val = 0 then 0 else
        ((Finset.range (pivotalDist cfg b c)).filter fun e =>
          e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card)
      (fun s => ⟨((S.filter fun e => e <
        (pivotalBonds (fun e => decide (e ∈ (TreeWitnesses.toBonds F.sym2).filter
            fun e => cfg e = true)) b c ∩
          pivotalBonds (fun e => decide (e ∈ (TreeWitnesses.toBonds F.sym2).filter
            fun e => cfg e = true)) b (v s : Site)).ncard).card + 1) % (2 * k),
        Nat.mod_lt _ (by omega)⟩)

/-- The support condition of the seed integrand. -/
@[expose] def b1b_PR (k : ℕ) (cfg : Bond → Bool) (A : Fin (ContactGraph.cycle 1).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle 1).m → Site × Site) (S : Finset ℕ) : Prop :=
  (((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
      (0 : Site) ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩) ∧
    ((ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).1 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ ∧ (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩) ∧
    ((ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ ∧ (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).2 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩) ∧
    S ∈ (Finset.range (pivotalDist cfg (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)).powersetCard
      (2 * k - 2)

/-- The value of the seed integrand. -/
@[expose] def b1b_valR (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool)
    (A : Fin (ContactGraph.cycle 1).n → Finset Site) (ℓ : Fin (ContactGraph.cycle 1).m → Site × Site) (S : Finset ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (interaction L ((ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 - (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).1)) *
      ENNReal.ofReal (interaction L ((ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).2 - (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1))) *
    (((A ⟨0, show 0 < 2 * 1 by norm_num⟩).card : ℝ≥0∞) ^ 2 *
      b1b_W k hk i Φ cfg (A ⟨1, show 1 < 2 * 1 by norm_num⟩) (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1 S) /
      ((A ⟨0, show 0 < 2 * 1 by norm_num⟩).card : ℝ≥0∞)

theorem b1b_vsum {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Site) (X T : ℝ≥0∞) :
    (∑' v : (l : Fin n) → Fin (a l) → Site,
      X * (∏ l, ∏ s, if v l s ∈ A l then (1 : ℝ≥0∞) else 0) * T) =
      X * T * ∏ l, ((A l).card : ℝ≥0∞) ^ a l := by
  simp_rw [mul_right_comm X _ T]
  rw [ENNReal.tsum_mul_left, Auxiliary2976.AlternatingCycleLocalPathTestBound.count_marks]

theorem b1b_tsum_mem (s : Finset (Finset ℕ)) (f : Finset ℕ → ℝ≥0∞) :
    (∑' S, if S ∈ s then f S else 0) = ∑ S ∈ s, f S := by
  rw [sum_eq_tsum_indicator]
  refine tsum_congr fun S => ?_
  simp [Set.indicator_apply]

theorem b1b_rhs (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool) :
    (∑' A : Fin (ContactGraph.cycle 1).n → Finset Site,
        if ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
            (0 : Site) ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ then
          labelledWeight L (ContactGraph.cycle 1) (fun l => if l.val = 0 then 2 else 0)
            (fun η A ℓ _ => ∑ S ∈ (Finset.range (pivotalDist (η ⟨1, show 1 < 2 * 1 by norm_num⟩)
                (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)).powersetCard (2 * k - 2),
              b1b_W k hk i Φ (η ⟨1, show 1 < 2 * 1 by norm_num⟩) (A ⟨1, show 1 < 2 * 1 by norm_num⟩) (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
                (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1 S)
            (fun _ => cfg) A / ((A ⟨0, show 0 < 2 * 1 by norm_num⟩).card : ℝ≥0∞)
        else 0) =
      ∑' A : Fin (ContactGraph.cycle 1).n → Finset Site,
        ∑' ℓ : Fin (ContactGraph.cycle 1).m → Site × Site, ∑' S : Finset ℕ,
        if b1b_PR k cfg A ℓ S then b1b_valR L k hk i Φ cfg A ℓ S else 0 := by
  refine tsum_congr fun A => ?_
  by_cases hC : ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
      (0 : Site) ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩
  · rw [b1b_ite_pos hC]
    unfold labelledWeight
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    beta_reduce
    rw [b1b_vsum]
    have hprod : (∏ l : Fin (ContactGraph.cycle 1).n, ((A l).card : ℝ≥0∞) ^
        (if l.val = 0 then 2 else 0)) = ((A ⟨0, show 0 < 2 * 1 by norm_num⟩).card : ℝ≥0∞) ^ 2 := by
      rw [Finset.prod_eq_single ⟨0, show 0 < 2 * 1 by norm_num⟩ (fun l _ hl => by
        have : l.val ≠ 0 := fun h => hl (Fin.ext h)
        simp [this]) (by simp)]
      simp
    rw [hprod]
    have hr0 : ((ContactGraph.cycle 1).ends ⟨0, show 0 < 2 * 1 by norm_num⟩).2 =
        (⟨1, show 1 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) := by decide
    have hr1 : ((ContactGraph.cycle 1).ends ⟨1, show 1 < 2 * 1 by norm_num⟩).2 =
        (⟨0, show 0 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) := by decide
    have hr0' : ((ContactGraph.cycle 1).ends ⟨0, show 0 < 2 * 1 by norm_num⟩).1 =
        (⟨0, show 0 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) := rfl
    have hr1' : ((ContactGraph.cycle 1).ends ⟨1, show 1 < 2 * 1 by norm_num⟩).1 =
        (⟨1, show 1 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) := rfl
    rw [Finset.prod_eq_mul (⟨0, show 0 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).m)
      (⟨1, show 1 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).m)
      (by decide) (fun e _ h => absurd (Fin.ext (show e.val = 0 by
        have h2 : e.val < 2 := e.isLt
        have h3 : e.val ≠ 1 := fun h' => h.2 (Fin.ext h')
        omega)) h.1) (by simp) (by simp)]
    rw [hr0, hr1, hr0', hr1']
    by_cases hE : ((ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).1 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ ∧
        (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩) ∧
        ((ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ ∧
        (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).2 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩)
    · rw [b1b_ite_pos hE.1, b1b_ite_pos hE.2]
      have hR : ∀ S, (if b1b_PR k cfg A ℓ S then b1b_valR L k hk i Φ cfg A ℓ S else 0) =
          if S ∈ (Finset.range (pivotalDist cfg (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
            (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)).powersetCard (2 * k - 2) then
            b1b_valR L k hk i Φ cfg A ℓ S else 0 := by
        intro S
        by_cases hS : S ∈ (Finset.range (pivotalDist cfg (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
            (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)).powersetCard (2 * k - 2)
        · rw [b1b_ite_pos hS, b1b_ite_pos (show b1b_PR k cfg A ℓ S from ⟨hC, hE.1, hE.2, hS⟩)]
        · rw [b1b_ite_neg hS, b1b_ite_neg (fun h : b1b_PR k cfg A ℓ S => hS h.2.2.2)]
      rw [tsum_congr hR, b1b_tsum_mem]
      unfold b1b_valR
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    · have h0 : ((if (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).1 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ ∧
          (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ then
          ENNReal.ofReal (interaction L ((ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 -
            (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).1)) else 0) *
          (if (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ ∧
          (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).2 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ then
          ENNReal.ofReal (interaction L ((ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).2 -
            (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)) else 0) : ℝ≥0∞) = 0 := by
        rcases not_and_or.mp hE with h | h
        · rw [b1b_ite_neg h, zero_mul]
        · rw [b1b_ite_neg h, mul_zero]
      rw [h0]
      simp only [zero_mul]
      symm
      exact b1b_tsum_zero fun S =>
        b1b_ite_neg (fun h : b1b_PR k cfg A ℓ S => hE ⟨h.2.1, h.2.2.1⟩) _ _
  · rw [b1b_ite_neg hC]
    symm
    exact b1b_tsum_zero fun ℓ => b1b_tsum_zero fun S =>
      b1b_ite_neg (fun h : b1b_PR k cfg A ℓ S => hC h.1) _ _

end
end ClockClosureCutCycleIdentification
end Z6
