module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-! # The correlation length dominates the interaction range on the coarse window -/

public section

namespace Z6

namespace Auxiliary607

private theorem norm_sq_latticeEuclid (x : Fin 6 → ℤ) :
    ‖latticeEuclid x‖ ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [latticeEuclid]

private theorem sq_le_entryQJ {L : ℕ} (hL : 1 ≤ L) : (L : ℝ) ^ 2 ≤ entryQJ L := by
  rw [entryQJ_eq]
  have hpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hj : (1 : ℝ) ≤ (2 * L + 1) ^ 6 * entryJ L := by
    unfold entryJ
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul, rangeCount_cast]
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc (L : ℝ) ^ 2 ≤ 2 * L * (L + 1) * 1 := by nlinarith
    _ ≤ 2 * L * (L + 1) * ((2 * L + 1) ^ 6 * entryJ L) := by gcongr
    _ = _ := by ring

private theorem norm_sq_le_of_pos {L : ℕ} {z : Fin 6 → ℤ} (hz : 0 < interaction L z) :
    ‖latticeEuclid z‖ ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
  have hb : ∀ i, |z i| ≤ (L : ℤ) := by
    unfold interaction at hz
    split_ifs at hz with h
    · exact h.2
    · exact absurd hz (lt_irrefl _)
  rw [norm_sq_latticeEuclid]
  calc ∑ i, ((z i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |((z i : ℤ) : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hb i
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    _ = 6 * (L : ℝ) ^ 2 := by simp

end Auxiliary607

theorem entry_correlation_length_dominates_interaction_range_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ z : Fin 6 → ℤ, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β := by
  obtain ⟨Cb, C, c, hCb, -, -, L₀, hL₀, -, hε, -, -⟩ := h_entry_coarse_early_regime
  obtain ⟨Lε, hLε, hεL⟩ := hε (1 / 2) (by norm_num)
  have ht : ∀ᶠ L : ℕ in atTop, Real.log 12 ≤ Cb * entryR L := by
    have h1 : Tendsto (fun L : ℕ => Cb * (1 + Real.log (rangeCount L))) atTop atTop :=
      Tendsto.const_mul_atTop hCb (tendsto_atTop_add_const_left _ _ tendsto_log_rangeCount)
    filter_upwards [h1.eventually_ge_atTop (Real.log 12)] with L hL
    rwa [entryR_eq]
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ht
  refine ⟨Cb, hCb, max Lε (max L₁ 1), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro L hL β hβ h1 h2 z hz
  have hLε' : Lε ≤ L := le_trans (le_max_left _ _) hL
  have hL1' : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hS := hεL L hLε' β hβ h1 h2
  have hq : (L : ℝ) ^ 2 ≤ entryQJ L := Auxiliary607.sq_le_entryQJ hL1
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hqpos : 0 < entryQJ L := lt_of_lt_of_le (by positivity) hq
  have hS2 : 1 / 2 ≤ flowS L β / entryQJ L := by
    have := abs_le.1 (le_trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))) hS)
    linarith [this.1]
  have hSq : entryQJ L / 2 ≤ flowS L β := by
    rw [le_div_iff₀ hqpos] at hS2
    linarith
  have hlog := hL₁ L hL1'
  have hchi0 : 0 ≤ chiReal L β := ENNReal.toReal_nonneg
  have hflow : Real.log 12 ≤ Real.log (chiReal L β) := by
    have : Real.log 12 ≤ flowTime L β := le_trans hlog h1
    exact this
  have hchipos : 0 < chiReal L β := by
    rcases hchi0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hflow
      have : (0 : ℝ) < Real.log 12 := Real.log_pos (by norm_num)
      linarith
  have hchi : (12 : ℝ) ≤ chiReal L β := (Real.log_le_log_iff (by norm_num) hchipos).1 hflow
  have hxi : xiSqReal L β = flowS L β * chiReal L β := by
    unfold flowS
    field_simp
  have hsq : ‖latticeEuclid z‖ ^ 2 ≤ xiSqReal L β := by
    refine (Auxiliary607.norm_sq_le_of_pos hz).trans ?_
    rw [hxi]
    have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    calc 6 * (L : ℝ) ^ 2 ≤ (entryQJ L / 2) * 12 := by nlinarith
      _ ≤ flowS L β * chiReal L β := by
        apply mul_le_mul hSq hchi (by norm_num) (by linarith)
  unfold corrLength
  exact Real.le_sqrt_of_sq_le hsq

end Z6
