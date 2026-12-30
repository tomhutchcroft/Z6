module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedReciprocalCoupling

/-!
# Fourier envelopes at exponent two: the lookback stays above half the entry time

The reciprocal coupling bounds `1/λ` by a linear function of the time, so a lookback of `k log
(1/λ)` never reaches below `s₀/2` once `L` is large.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2977
namespace FourierEnvelopesExponentTwo

theorem aux25_window_real {k d A Δ s : ℝ} (hk : 0 < k) (hd : 0 < d) (hA : 1 ≤ A) (hΔ : 0 ≤ Δ)
    (hdinv : d⁻¹ ≤ A + 11 * Δ) (hs : k * Real.log A + k * |Real.log (11 * k)| + 1 ≤ s / 2) :
    s / 2 ≤ s + Δ - k * Real.log (1 / d) := by
  have hA0 : 0 < A := by linarith
  have hy0 : 0 < 1 + 11 * Δ := by linarith
  have hdi : 0 < d⁻¹ := inv_pos.2 hd
  have h1 : Real.log (1 / d) ≤ Real.log A + Real.log (1 + 11 * Δ) := by
    rw [one_div, ← Real.log_mul hA0.ne' hy0.ne']
    exact Real.log_le_log hdi (by nlinarith)
  have h11k : 0 < 11 * k := by linarith
  have h2 : Real.log (1 + 11 * Δ) ≤ Real.log (11 * k) + (1 + 11 * Δ) / (11 * k) - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + 11 * Δ) / (11 * k) by positivity)
    rw [Real.log_div hy0.ne' h11k.ne'] at this
    linarith
  have h3 : k * Real.log (1 + 11 * Δ) ≤ k * Real.log (11 * k) + (1 + 11 * Δ) / 11 - k := by
    have := mul_le_mul_of_nonneg_left h2 hk.le
    have e : k * ((1 + 11 * Δ) / (11 * k)) = (1 + 11 * Δ) / 11 := by field_simp
    nlinarith [this, e]
  have h4 : k * Real.log (1 / d) ≤ k * Real.log A + k * Real.log (11 * k) + (1 + 11 * Δ) / 11 - k := by
    have := mul_le_mul_of_nonneg_left h1 hk.le
    nlinarith [this, h3]
  have h5 : k * Real.log (11 * k) ≤ k * |Real.log (11 * k)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hk.le
  nlinarith [h4, h5, hs]

theorem aux25_entry_large {k c₀ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      k * Real.log ((rangeCount L : ℝ) / c₀) + k * |Real.log (11 * k)| + 1 ≤ entryS0 L / 2 := by
  set Kc : ℝ := k * (-Real.log c₀) + k * |Real.log (11 * k)| + 1 with hKc
  set X : ℝ := max (2 * k) |Kc| with hX
  refine ⟨max 1 ⌈Real.exp X⌉₊, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : Real.exp X ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have h2L : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
  have hD : (0 : ℝ) < rangeCount L := by linarith
  have hx : X ≤ Real.log (rangeCount L : ℝ) := by
    rw [Real.le_log_iff_exp_le hD]
    linarith
  set x := Real.log (rangeCount L : ℝ) with hxdef
  have hS : entryS0 L = (1 + x) ^ 2 := by
    unfold entryS0 entryR entryJ
    rw [inv_inv]
  rw [hS, Real.log_div hD.ne' hc₀.ne']
  have h2k : 2 * k ≤ x := (le_max_left _ _).trans hx
  have hK : |Kc| ≤ x := (le_max_right _ _).trans hx
  have hKx : Kc ≤ x := (le_abs_self _).trans hK
  have hx0 : 0 ≤ x := by linarith [abs_nonneg Kc, hK]
  nlinarith [mul_le_mul_of_nonneg_right h2k hx0]

theorem aux25_window {δ M c₀ : ℝ} {K K' : ℕ → ℝ} (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    {k : ℝ} (hk : 0 < k) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → ∀ b : ℝ≥0,
          flowTime L β - k * Real.log (1 / flowLambda L β) ≤ flowTime L b →
          entryS0 L / 2 ≤ flowTime L b := by
  obtain ⟨L₁, hL₁⟩ := stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨L₂, hL₂1, hL₂⟩ := aux25_entry_large hk hc₀
  refine ⟨max L₁ L₂, fun L hL T H β hβ hs hT b hb => ?_⟩
  have hLa : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLb : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := hL₂1.trans hLb
  obtain ⟨b0, hb0h, hb0β, hb0t⟩ := Auxiliary269.exists_entry_time hL1 hβ hs
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hb0c : ENNReal.ofReal b0 < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb0β).trans_lt hβ'
  let β₀ : ℝ≥0 := ⟨b0, by linarith⟩
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    lt_of_eq_of_lt (ENNReal.ofReal_coe_nnreal (p := β₀)).symm hb0c
  have hst : flowTime L β₀ = entryS0 L := hb0t
  obtain ⟨hδ0, -, -, -⟩ := H.1
  have hent := H.2 β₀ hβ₀ (by rw [hst]; linarith [Auxiliary269.one_le_entryS0 hL1]) hst.le
  have hlam0 : c₀ * entryJ L ≤ flowLambda L β₀ := hent.2.1
  obtain ⟨hb1, -⟩ := Auxiliary269.lambda_le_of_stopped hL1 H hβ hs hT
  obtain ⟨-, hdpos, -, -⟩ := Auxiliary269.stopped_facts hL1 hβ hb1
  have hrec := (hL₁ L hLa T H β₀ hβ₀ hst β hβ hs hT).2
  have hjpos : 0 < entryJ L := by
    unfold entryJ
    have : (0 : ℝ) < rangeCount L := by
      have h2L : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      linarith
    positivity
  have hcj : 0 < c₀ * entryJ L := mul_pos hc₀ hjpos
  have hinv0 : (flowLambda L β₀)⁻¹ ≤ (rangeCount L : ℝ) / c₀ := by
    refine (inv_anti₀ hcj hlam0).trans (le_of_eq ?_)
    unfold entryJ
    rw [mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  have hD1 : (1 : ℝ) ≤ rangeCount L := by
    have h2L : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hA : (1 : ℝ) ≤ (rangeCount L : ℝ) / c₀ := by
    rw [le_div_iff₀ hc₀]; linarith
  have hΔ : 0 ≤ flowTime L β - entryS0 L := by linarith
  have hdinv : (flowLambda L β)⁻¹ ≤ (rangeCount L : ℝ) / c₀ + 11 * (flowTime L β - entryS0 L) := by
    have h1 : (21 / 2 + δ) * (flowTime L β - entryS0 L) ≤ 11 * (flowTime L β - entryS0 L) :=
      mul_le_mul_of_nonneg_right (by norm_num at hδ ⊢; linarith) hΔ
    linarith
  have hw := aux25_window_real hk hdpos hA hΔ hdinv (hL₂ L hLb)
  linarith

end FourierEnvelopesExponentTwo
end Auxiliary2977
end Z6

end
