module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Exact intensity shift of the clock thinning

The shifted intensity `γ` defined by `p_γ = p_β (1 - z / n)` satisfies the exact logarithmic
relation `G χ (β - γ) = D G χ log (1 + z / (D G χ)) ≤ z`.
-/

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

public section

namespace Z6

/-- The bond-opening probability is evaluated on a bond of positive rate j. The exact relation also
allows γ = 0 at the algebraic endpoint z = n. -/
theorem clock_thinning_exact_intensity_shift {L : ℕ} (hL : 1 ≤ L)
    {β γ : ℝ≥0} (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β))
    (hγ : 1 - Real.exp (-((γ : ℝ) * entryJ L)) =
      (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - z / clockScale L β)) :
    let gx := flowG L β * chiReal L β
    let D := (rangeCount L : ℝ)
    0 < gx ∧ 0 < clockScale L β ∧ γ ≤ β ∧
    gx * ((β : ℝ) - (γ : ℝ)) = D * gx * Real.log (1 + z / (D * gx)) ∧
    gx * ((β : ℝ) - (γ : ℝ)) ≤ z := by
  intro gx D
  have hDge : (1 : ℝ) ≤ D := by
    have h1 : 1 ≤ rangeCount L := by
      unfold rangeCount
      have : 3 ^ 6 ≤ (2 * L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    show (1 : ℝ) ≤ ((rangeCount L : ℕ) : ℝ)
    exact_mod_cast h1
  have hDpos : 0 < D := by linarith
  have hj : entryJ L = D⁻¹ := rfl
  have hjpos : 0 < entryJ L := by rw [hj]; positivity
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hgx : 0 < gx := mul_pos hG hχ
  have hβpos : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hβj : 0 < (β : ℝ) * entryJ L := mul_pos hβpos hjpos
  set E := Real.exp ((β : ℝ) * entryJ L) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 hβj
  have hEpos : 0 < E := by linarith
  have hsw : switchingFactor L β = entryJ L / (E - 1) := rfl
  have hswpos : 0 < switchingFactor L β := by
    rw [hsw]; exact div_pos hjpos (by linarith)
  have hn : clockScale L β = gx / switchingFactor L β := rfl
  have hnpos : 0 < clockScale L β := by rw [hn]; exact div_pos hgx hswpos
  have hnegE : Real.exp (-((β : ℝ) * entryJ L)) = E⁻¹ := by
    rw [hE, Real.exp_neg]
  -- the key exponential identity
  have hkey : Real.exp (-((γ : ℝ) * entryJ L)) =
      E⁻¹ * (1 + z / (D * gx)) := by
    have h1 : z / clockScale L β = z * entryJ L / (gx * (E - 1)) := by
      rw [hn, hsw]; field_simp
    rw [hnegE, mul_sub, mul_one, h1] at hγ
    have hE1' : E - 1 ≠ 0 := by linarith
    have : z / (D * gx) = z * entryJ L / gx := by
      rw [hj]; field_simp
    rw [this]
    field_simp at hγ ⊢
    nlinarith [hγ]
  have hlogarg : 0 < 1 + z / (D * gx) := by
    have : 0 ≤ z / (D * gx) := div_nonneg hz.1 (by positivity)
    linarith
  have hlog : (β : ℝ) - γ = D * Real.log (1 + z / (D * gx)) := by
    have h2 := congrArg Real.log hkey
    rw [Real.log_exp, Real.log_mul (inv_pos.2 hEpos).ne' hlogarg.ne', Real.log_inv, hE,
      Real.log_exp] at h2
    have h3 : ((β : ℝ) - γ) * entryJ L = Real.log (1 + z / (D * gx)) := by linarith
    rw [hj] at h3
    field_simp at h3 ⊢
    linarith
  have hlognn : 0 ≤ Real.log (1 + z / (D * gx)) := by
    apply Real.log_nonneg
    have : 0 ≤ z / (D * gx) := div_nonneg hz.1 (by positivity)
    linarith
  refine ⟨hgx, hnpos, ?_, ?_, ?_⟩
  · have : (γ : ℝ) ≤ β := by rw [← sub_nonneg, hlog]; positivity
    exact_mod_cast this
  · rw [hlog]; ring
  · rw [hlog]
    have hle := Real.log_le_sub_one_of_pos hlogarg
    have : D * gx * (z / (D * gx)) = z := by field_simp
    calc gx * (D * Real.log (1 + z / (D * gx))) = D * gx * Real.log (1 + z / (D * gx)) := by ring
      _ ≤ D * gx * (z / (D * gx)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = z := this

end Z6
