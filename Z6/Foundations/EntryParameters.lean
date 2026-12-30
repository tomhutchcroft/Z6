module

public import Z6.Statements.Interaction
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
import Z6.Bridge.Critical

/-!
# Entry-section parameters

The set-up of the section "Initialization of the flow": with `D_L = (2L+1)⁶ - 1`,

* `entryJ L = j = D_L⁻¹`, `entryR L = R = 1 + log(1/j)`, `entryS0 L = s₀ = R²`;
* `entryQJ L = q_J = ∑ₓ |x|² J(x)` (Euclidean `|x|`).

The paper's remark that the moment and cycle orders are chosen before `L` is a quantifier-order
convention for the statements of that section; it carries no object to define.
-/

@[expose] public section

open Filter

namespace Z6

/-- `D_L = (2L+1)⁶ - 1`, the number of sites `x` with `0 < ‖x‖_∞ ≤ L`. -/
def rangeCount (L : ℕ) : ℕ := (2 * L + 1) ^ 6 - 1

/-- `j = D_L⁻¹`. -/
noncomputable def entryJ (L : ℕ) : ℝ := ((rangeCount L : ℕ) : ℝ)⁻¹

/-- `R = 1 + log(1/j)`. -/
noncomputable def entryR (L : ℕ) : ℝ := 1 + Real.log (entryJ L)⁻¹

/-- `s₀ = R²`. -/
noncomputable def entryS0 (L : ℕ) : ℝ := entryR L ^ 2

/-- `q_J = ∑ₓ |x|² J(x)`, `|x|` Euclidean. -/
noncomputable def entryQJ (L : ℕ) : ℝ :=
  ∑' x : Fin 6 → ℤ, (∑ i, ((x i : ℤ) : ℝ) ^ 2) * interaction L x

/-- The interaction is `j` on the punctured box and `0` off it. -/
theorem interaction_eq_ite (L : ℕ) (x : Fin 6 → ℤ) :
    interaction L x = if x ≠ 0 ∧ ∀ i, |x i| ≤ (L : ℤ) then entryJ L else 0 :=
  rfl

theorem rangeCount_cast (L : ℕ) : (rangeCount L : ℝ) = (2 * L + 1 : ℝ) ^ 6 - 1 := by
  rw [rangeCount, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  ring

theorem two_mul_le_rangeCount (L : ℕ) : 2 * L ≤ rangeCount L := by
  unfold rangeCount
  have h : 2 * L + 1 ≤ (2 * L + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  omega

theorem rangeCount_pos {L : ℕ} (hL : 1 ≤ L) : 0 < rangeCount L := by
  have := two_mul_le_rangeCount L
  omega

theorem entryJ_pos {L : ℕ} (hL : 1 ≤ L) : 0 < entryJ L := by
  unfold entryJ
  have : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  positivity

/-- `R = 1 + log D_L`. -/
theorem entryR_eq (L : ℕ) : entryR L = 1 + Real.log (rangeCount L) := by
  rw [entryR, entryJ, inv_inv]

/-- `s₀ = (1 + log D_L)²`. -/
theorem entryS0_eq (L : ℕ) : entryS0 L = (1 + Real.log (rangeCount L)) ^ 2 := by
  rw [entryS0, entryR_eq]

theorem one_le_entryR {L : ℕ} (hL : 1 ≤ L) : 1 ≤ entryR L := by
  rw [entryR_eq]
  have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  linarith [Real.log_nonneg this]

theorem tendsto_log_rangeCount : Tendsto (fun L : ℕ => Real.log (rangeCount L)) atTop atTop := by
  refine Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
  exact tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
    (two_mul_le_rangeCount L)) tendsto_id

/-- `s₀ / log D_L → ∞` as `L → ∞`. -/
theorem tendsto_entryS0_div_log : Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L))
    atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_log_rangeCount
  filter_upwards [tendsto_log_rangeCount.eventually_gt_atTop 0] with L hL
  rw [entryS0_eq, le_div_iff₀ hL]
  nlinarith

/-! ### The closed form of `q_J` -/

namespace Foundations

/-- `∑_(k=-L)^(L) k² = L(L+1)(2L+1)/3`. -/
theorem sum_Icc_sq (L : ℕ) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) L, ((k : ℤ) : ℝ) ^ 2 = L * (L + 1) * (2 * L + 1) / 3 := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    push_cast
    ring

theorem sum_box_sq_coord (L : ℕ) (i : Fin 6) :
    ∑ x ∈ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)), ((x i : ℤ) : ℝ) ^ 2 =
      (2 * L + 1) ^ 5 * (L * (L + 1) * (2 * L + 1) / 3) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin 6 => Finset.Icc (-(L : ℤ)) L)
    (fun j (k : ℤ) => if j = i then ((k : ℤ) : ℝ) ^ 2 else 1)
  rw [Pi.Icc_eq]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  have hc : ((Finset.Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
    rw [Int.card_Icc]
    have : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    push_cast
    ring
  have hs := sum_Icc_sq L
  fin_cases i <;>
    simp only [Fin.prod_univ_six, Fin.reduceFinMk, Fin.isValue, Finset.sum_ite_irrel,
      Finset.sum_const, nsmul_eq_mul, mul_one, hc, hs, ite_true, ite_false, Fin.reduceEq] <;>
    ring

end Foundations

open Foundations in
/-- `q_J = 2L(L+1)(2L+1)⁶ / D_L`. -/
theorem entryQJ_eq (L : ℕ) :
    entryQJ L = 2 * L * (L + 1) * (2 * L + 1) ^ 6 * entryJ L := by
  classical
  set B := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
  have h1 : entryQJ L = ∑ x ∈ B, (∑ i, ((x i : ℤ) : ℝ) ^ 2) * interaction L x :=
    tsum_eq_sum fun x hx => by rw [Bridge.interaction_eq_zero_of_notMem L x hx, mul_zero]
  have h2 : ∀ x ∈ B, (∑ i, ((x i : ℤ) : ℝ) ^ 2) * interaction L x =
      (∑ i, ((x i : ℤ) : ℝ) ^ 2) * entryJ L := by
    intro x hx
    rw [interaction_eq_ite]
    by_cases h0 : x = 0
    · simp [h0]
    · rw [Finset.mem_Icc] at hx
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, fun i => abs_le.2 ⟨hx.1 i, hx.2 i⟩⟩)]
  rw [h1, Finset.sum_congr rfl h2, ← Finset.sum_mul, Finset.sum_comm]
  simp only [B, sum_box_sq_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Entry-section parameters.** `j = D_L⁻¹`, `R = 1 + log(1/j)`, `s₀ = R²` (the definitions), and
with absolute constants, for every `L ≥ 1`, `q_J ≍ L²` and `j q_J³ ≍ 1`. -/
theorem entry_parameters :
    (∀ L : ℕ, entryJ L = ((rangeCount L : ℕ) : ℝ)⁻¹ ∧ entryR L = 1 + Real.log (entryJ L)⁻¹ ∧
      entryS0 L = entryR L ^ 2) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      c * (L : ℝ) ^ 2 ≤ entryQJ L ∧ entryQJ L ≤ C * (L : ℝ) ^ 2 ∧
      c ≤ entryJ L * entryQJ L ^ 3 ∧ entryJ L * entryQJ L ^ 3 ≤ C := by
  refine ⟨fun L => ⟨rfl, rfl, rfl⟩, 8 / 729, 8, by norm_num, by norm_num, fun L hL => ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set N : ℝ := (2 * L + 1 : ℝ) ^ 6 with hN
  have hD : (rangeCount L : ℝ) = N - 1 := rangeCount_cast L
  have hDpos : (0 : ℝ) < N - 1 := by rw [← hD]; exact_mod_cast rangeCount_pos hL
  have hNlow : (2 * L : ℝ) ^ 6 + 1 ≤ N := by
    rw [hN]
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * L)
      (by linarith : (2 * L : ℝ) ≤ 2 * L + 1) 6, pow_pos (by positivity : (0 : ℝ) < 2 * L) 5,
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * L) (le_refl _) 5]
  have hNup : N ≤ (3 * L : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  have hq : entryQJ L = 2 * L * (L + 1) * (N / (N - 1)) := by
    rw [entryQJ_eq, entryJ, hD, hN]
    ring
  have hr1 : 1 ≤ N / (N - 1) := by rw [le_div_iff₀ hDpos]; linarith
  have hr2 : N / (N - 1) ≤ 2 := by
    rw [div_le_iff₀ hDpos]
    have : (1 : ℝ) ≤ (2 * L) ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hq1 : 2 * (L : ℝ) ^ 2 ≤ entryQJ L := by
    rw [hq]
    nlinarith
  have hq2 : entryQJ L ≤ 8 * (L : ℝ) ^ 2 := by
    rw [hq]
    nlinarith
  have hjq : entryJ L * entryQJ L ^ 3 = entryQJ L ^ 3 / (N - 1) := by
    rw [entryJ, hD, inv_mul_eq_div]
  have hq0 : 0 ≤ entryQJ L := le_trans (by positivity) hq1
  refine ⟨by nlinarith, by linarith, ?_, ?_⟩
  · rw [hjq, le_div_iff₀ hDpos]
    have h3 : (2 * (L : ℝ) ^ 2) ^ 3 ≤ entryQJ L ^ 3 := pow_le_pow_left₀ (by positivity) hq1 3
    nlinarith
  · rw [hjq, div_le_iff₀ hDpos]
    have h3 : entryQJ L ^ 3 ≤ (8 * (L : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hq0 hq2 3
    nlinarith

end Z6

end
