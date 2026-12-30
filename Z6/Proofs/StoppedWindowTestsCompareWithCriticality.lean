module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw

/-!
# Stopped window tests compare with criticality

The intensity-derivative bound on the size band is integrated over the window between `b n` and
the critical intensity by the mean value inequality.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

theorem stopped_window_tests_compare_with_criticality_of_inputs
    (h_cluster_size_band_intensity_derivative_bound :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ (s A : ℝ), 0 < s → s < A →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < βc ∧ ∃ C > (0 : ℝ), ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∀ β : ℝ≥0, (β : ℝ) ∈ Set.Icc ((βc : ℝ) - ρ) βc →
      ∀ F : Finset (Fin 6 → ℤ) → ℝ, (∀ S, |F S| ≤ 1) →
        let m := ⌊A * n⌋₊ + 1
        let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
        let test := fun ω : Bond → Bool =>
          finLift (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0)
            (cluster ω 0)
        let mean := fun b : ℝ => ∫ ω, test ω ∂percolationMeasure L b.toNNReal
        let tail := percolationMeasure L β {ω | ((⌈s * n⌉₊ : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}
        let rhs := (β : ℝ)⁻¹ * Real.sqrt (tail.toReal * ∫ ω, X ω ∂percolationMeasure L β)
        Integrable test (percolationMeasure L β) ∧ DifferentiableAt ℝ mean (β : ℝ) ∧
          |deriv mean (β : ℝ)| ≤ rhs ∧ rhs ≤ C * (Real.log n / 2) ^ (2 / 7 : ℝ)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV : ℝ, 0 < cG → 0 < cV →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ∀ s A : ℝ, 0 < s → s < A →
      ∃ C > (0 : ℝ), ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 ≤ w → (∀ n, b n ≤ βc) →
        Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
        ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
          ∀ F : Finset (Fin 6 → ℤ) → ℝ, (∀ S, |F S| ≤ 1) →
            let η := (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
            let Y := fun ω : Bond → Bool =>
              finLift (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0)
                (cluster ω 0)
            η⁻¹ * |(∫ ω, Y ω ∂percolationMeasure L (b n)) -
              ∫ ω, Y ω ∂percolationMeasure L βc| ≤ C * Real.sqrt w + ε := by
  obtain ⟨L₀, hL⟩ := h_cluster_size_band_intensity_derivative_bound
  refine ⟨L₀, ?_⟩
  intro L hL0 βc hβc hpos cG cV hG hV _ _ s A hs hsA
  obtain ⟨ρ, hρ, hρβ, C, hC, n₀, hn₀, hn⟩ := hL L hL0 βc hβc hpos s A hs hsA
  have hCp : 0 < C * (cV / cG) := by positivity
  refine ⟨C * (cV / cG), hCp, ?_⟩
  intro b w hw hb hT ε hε
  have hd0 : ∀ n, 0 ≤ (βc : ℝ) - b n := fun n => sub_nonneg.2 (by exact_mod_cast hb n)
  have hd2 : Tendsto (fun n : ℕ => ((βc : ℝ) - b n) ^ 2) atTop (𝓝 0) := by
    have h := ((hT.mul_const (cV / cG ^ 2)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  have hdlim : Tendsto (fun n : ℕ => (βc : ℝ) - b n) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hd2
    rw [Real.sqrt_zero] at h
    refine h.congr (fun n => ?_)
    simp only [Function.comp]
    exact Real.sqrt_sq (hd0 n)
  have hsq := (Real.continuous_sqrt.tendsto w).comp hT
  have h1 : ∀ᶠ n : ℕ in atTop, (βc : ℝ) - b n < ρ := hdlim.eventually (gt_mem_nhds hρ)
  have h2 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) <
        Real.sqrt w + ε / (C * (cV / cG)) :=
    hsq.eventually (gt_mem_nhds (by have : 0 < ε / (C * (cV / cG)) := by positivity
                                    linarith))
  filter_upwards [h1, h2, eventually_ge_atTop n₀] with n h1 h2 h3 F hF
  intro η Y
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans hn₀ h3
  set d : ℝ := (βc : ℝ) - b n with hd
  have hdn : 0 ≤ d := hd0 n
  have hβpos : 0 < (βc : ℝ) := by exact_mod_cast hpos
  set T : ℝ := (Real.log n / 2) ^ (2 / 7 : ℝ) with hTdef
  have hlogpos : 0 < Real.log n / 2 := by
    have : 0 < Real.log n := Real.log_pos (by linarith)
    positivity
  have hTpos : 0 < T := Real.rpow_pos_of_pos hlogpos _
  set g : ℝ → ℝ := fun x => ∫ ω, finLift
      (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0)
        (cluster ω 0) ∂percolationMeasure L x.toNNReal with hg
  have key : ∀ x ∈ Set.Icc ((βc : ℝ) - ρ) βc,
      DifferentiableAt ℝ g x ∧ ‖deriv g x‖ ≤ C * T := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have := hn n h3 x.toNNReal (by rw [Real.coe_toNNReal _ hx0]; exact hx) F hF
    dsimp only at this
    obtain ⟨_, hdiff, hder, hrhs⟩ := this
    rw [Real.coe_toNNReal _ hx0] at hdiff hder hrhs
    exact ⟨hdiff, by rw [Real.norm_eq_abs]; exact hder.trans hrhs⟩
  have hbmem : (b n : ℝ) ∈ Set.Icc ((βc : ℝ) - ρ) βc :=
    ⟨by linarith, by exact_mod_cast hb n⟩
  have hcmem : (βc : ℝ) ∈ Set.Icc ((βc : ℝ) - ρ) βc := ⟨by linarith, le_rfl⟩
  have hmv := (convex_Icc ((βc : ℝ) - ρ) βc).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (key x hx).1) (fun x hx => (key x hx).2) hbmem hcmem
  have e1 : (∫ ω, Y ω ∂percolationMeasure L (b n)) = g (b n) := by
    simp only [hg, Real.toNNReal_coe, Y]
  have e2 : (∫ ω, Y ω ∂percolationMeasure L βc) = g βc := by
    simp only [hg, Real.toNNReal_coe, Y]
  rw [e1, e2]
  have hΔ : |g βc - g (b n)| ≤ C * T * d := by
    have := hmv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdn] at this
    exact this
  have hΔ' : |g (b n) - g βc| ≤ C * T * d := by rwa [abs_sub_comm]
  have hsqn : 0 < Real.sqrt (cV * n) := Real.sqrt_pos.2 (by positivity)
  have hηinv : η⁻¹ = Real.sqrt (cV * n) / T := by
    rw [show η = T / Real.sqrt (cV * n) from rfl, inv_div]
  have hid : Real.sqrt (cV * n) * d =
      cV / cG * Real.sqrt ((n : ℝ) * d ^ 2 * cG ^ 2 / cV) := by
    have hA : Real.sqrt (cV * n) * d = Real.sqrt (cV * n * d ^ 2) := by
      rw [Real.sqrt_mul (show 0 ≤ cV * n by positivity) (d ^ 2), Real.sqrt_sq hdn]
    have hB : cV / cG * Real.sqrt ((n : ℝ) * d ^ 2 * cG ^ 2 / cV) =
        Real.sqrt ((cV / cG) ^ 2 * ((n : ℝ) * d ^ 2 * cG ^ 2 / cV)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hA, hB]
    congr 1
    field_simp
  have hstep : η⁻¹ * |g (b n) - g βc| ≤ C * (cV / cG) *
      Real.sqrt ((n : ℝ) * d ^ 2 * cG ^ 2 / cV) := by
    calc η⁻¹ * |g (b n) - g βc| ≤ Real.sqrt (cV * n) / T * (C * T * d) := by
          rw [hηinv]; gcongr
      _ = C * (Real.sqrt (cV * n) * d) := by field_simp
      _ = _ := by rw [hid]; ring
  have hfin : C * (cV / cG) * Real.sqrt ((n : ℝ) * d ^ 2 * cG ^ 2 / cV) ≤
      C * (cV / cG) * Real.sqrt w + ε := by
    have := mul_le_mul_of_nonneg_left h2.le hCp.le
    rw [mul_add, mul_div_cancel₀ _ hCp.ne'] at this
    exact this
  exact hstep.trans hfin
