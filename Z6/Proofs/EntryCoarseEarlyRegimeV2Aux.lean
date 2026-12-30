module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Assembly.ChiBijection
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.FlowGFlowVBounds
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryStoppedVolumeAndSpatialMomentsAux

/-!
# Coarse early regime, moment conversions

Every spatial and every volume moment order from the two exponential series of
entry_stopped_volume_and_spatial_moments, with constants that are explicit functions of the order.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary2482

/-- Every spatial order from the exponential series of the normalized two-point function,
at the scale qJ χ, which the stop bounds by 2 ξ². -/
theorem spatial_orders {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hS : 1 / 2 ≤ flowS L β / entryQJ L)
    (hexp : (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ /
      Real.sqrt (entryQJ L * chiReal L β)) * normalizedTwoPoint L β z)) ≤ ENNReal.ofReal C)
    (q : ℕ) :
    Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
      twoPointMoment L β (2 * q) ≤
        C * ((2 * q).factorial : ℝ) / c ^ (2 * q) * 2 ^ q * corrLength L β ^ (2 * q) := by
  have hq := Auxiliary521.entryQJ_pos hL
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  obtain ⟨s, hs_def⟩ : ∃ s, s = entryQJ L * chiReal L β := ⟨_, rfl⟩
  rw [← hs_def] at hexp
  have hs : 0 < s := hs_def ▸ mul_pos hq hχ
  have hscale : s ≤ 2 * corrLength L β ^ 2 := by
    have h := (le_div_iff₀ hq).mp hS
    rw [flowS] at h
    have hh := (le_div_iff₀ hχ).mp h
    rw [corrLength_sq, hs_def]
    linarith
  obtain ⟨f, hf_def⟩ : ∃ f : (Fin 6 → ℤ) → ℝ, f = fun z =>
      Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt s) * normalizedTwoPoint L β z := ⟨_, rfl⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hf_def]
    exact mul_nonneg (Real.exp_pos _).le (normalizedTwoPoint_nonneg L β z)
  have hexp' : (∑' z, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal C := by
    rw [hf_def]
    exact hexp
  have hne : (∑' z, ENNReal.ofReal (f z)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hexp'
  have hsum : Summable f := by
    simpa only [ENNReal.toReal_ofReal (hf0 _)] using ENNReal.summable_toReal hne
  have htsum : ∑' z, f z ≤ C := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hsum] at hexp'
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp hexp'
  have hfac : (0 : ℝ) < (2 * q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (2 * q).factorial * s ^ q / c ^ (2 * q) := ⟨_, rfl⟩
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ (2 * q) = s ^ q := by rw [pow_mul, Real.sq_sqrt hs.le]
  have hpt : ∀ z, ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z ≤ K0 * f z := by
    intro z
    have hy : 0 ≤ c * ‖latticeEuclid z‖ / Real.sqrt s := by positivity
    have he := Real.pow_div_factorial_le_exp _ hy (2 * q)
    rw [div_le_iff₀ hfac] at he
    have key : ‖latticeEuclid z‖ ^ (2 * q) =
        s ^ q / c ^ (2 * q) * (c * ‖latticeEuclid z‖ / Real.sqrt s) ^ (2 * q) := by
      rw [div_pow, mul_pow, hsq]
      field_simp
    have hnorm : ‖latticeEuclid z‖ ^ (2 * q) ≤
        K0 * Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt s) := by
      rw [key]
      calc s ^ q / c ^ (2 * q) * (c * ‖latticeEuclid z‖ / Real.sqrt s) ^ (2 * q)
          ≤ s ^ q / c ^ (2 * q) *
            (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt s) * (2 * q).factorial) :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = K0 * Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt s) := by rw [hK0]; ring
    rw [hf_def, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnorm (normalizedTwoPoint_nonneg L β z)
  have hsum' : Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (normalizedTwoPoint_nonneg L β z)) hpt (hsum.mul_left K0)
  refine ⟨hsum', ?_⟩
  have hK0nn : 0 ≤ K0 := by rw [hK0]; positivity
  calc twoPointMoment L β (2 * q)
      ≤ ∑' z, K0 * f z := hsum'.tsum_le_tsum hpt (hsum.mul_left K0)
    _ = K0 * ∑' z, f z := tsum_mul_left
    _ ≤ K0 * C := mul_le_mul_of_nonneg_left htsum hK0nn
    _ = C * ((2 * q).factorial : ℝ) / c ^ (2 * q) * s ^ q := by rw [hK0]; ring
    _ ≤ C * ((2 * q).factorial : ℝ) / c ^ (2 * q) * (2 * corrLength L β ^ 2) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hscale q) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- Every volume order from the volume-biased exponential series. -/
theorem volume_orders {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hζ : 0 < zetaReal L β)
    (hexp : volumeBiased L β
      (fun A => ENNReal.ofReal (Real.exp (c * normalizedVolume L β A))) ≤ ENNReal.ofReal C)
    (k : ℕ) (hk : 1 ≤ k) :
    volumeMoment L β k < ⊤ ∧
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤
        C * ((k - 1).factorial : ℝ) / c ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hχ' : 0 < (susceptibility L β).toReal := by simpa [chiReal] using hχ
  have hχ0 : susceptibility L β ≠ 0 := (ENNReal.toReal_pos_iff.mp hχ').1.ne'
  have hχT : susceptibility L β ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hχ').2.ne
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal hχT]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = zetaReal L β ^ n * n.factorial / c ^ n := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hM_def]; positivity
  have hreal : ∀ a : ℝ, 0 ≤ a → a ^ n ≤ M * Real.exp (c * (a / zetaReal L β)) := by
    intro a ha
    have hy : 0 ≤ c * (a / zetaReal L β) := by positivity
    have he := Real.pow_div_factorial_le_exp _ hy n
    have key : a ^ n = M * ((c * (a / zetaReal L β)) ^ n / n.factorial) := by
      rw [hM_def, mul_pow, div_pow]
      field_simp
    rw [key]
    exact mul_le_mul_of_nonneg_left he hM.le
  have hpt : ∀ e : ℝ≥0∞,
      e ^ (n + 1) ≤ e * ENNReal.ofReal (M * Real.exp (c * (e.toReal / zetaReal L β))) := by
    intro e
    rcases eq_or_ne e ⊤ with rfl | he
    · rw [ENNReal.top_pow (by omega), ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ e = ENNReal.ofReal a :=
        ⟨e.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal he).symm⟩
      rw [ENNReal.toReal_ofReal ha, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul ha]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (hreal a ha) ha
  have hX := (ENNReal.div_le_iff hχ0 hχT).mp hexp
  have hbound : volumeMoment L β (n + 1) ≤ ENNReal.ofReal (M * (C * chiReal L β)) := by
    calc volumeMoment L β (n + 1)
        ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal
            (M * Real.exp (c * normalizedVolume L β (cluster ω 0))) ∂percolationMeasure L β :=
          lintegral_mono fun ω => hpt _
      _ = ENNReal.ofReal M * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal
            (Real.exp (c * normalizedVolume L β (cluster ω 0))) ∂percolationMeasure L β := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_mul hM.le]
          ring
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * susceptibility L β) := mul_le_mul' le_rfl hX
      _ = ENNReal.ofReal (M * (C * chiReal L β)) := by
          rw [hsusc, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hM.le]
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc (volumeMoment L β (n + 1)).toReal ≤ M * (C * chiReal L β) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
    _ = C * (n.factorial : ℝ) / c ^ n * (chiReal L β * zetaReal L β ^ n) := by
        rw [hM_def]
        field_simp

end Z6.Auxiliary2482

end
