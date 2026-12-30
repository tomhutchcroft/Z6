module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

/-!
# Two-constants bound on the inner disk of the clock

Conditional on the two-constants theorem on the half disk.
-/

open MeasureTheory
open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology

public section

namespace Z6

namespace Auxiliary713

lemma arg_le_quarter (ζ : ℂ) (h : ‖ζ‖ ≤ 1 / 4) (him : 0 ≤ ζ.im) :
    0 ≤ Complex.arg ((1 + ζ) / (1 - ζ)) ∧
      Complex.arg ((1 + ζ) / (1 - ζ)) ≤ Real.pi / 4 := by
  set w := (1 + ζ) / (1 - ζ) with hw
  have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 / 16 := by
    rw [← hn]; nlinarith [norm_nonneg ζ]
  have hb : ζ.im ≤ 1 / 4 := by nlinarith [sq_nonneg ζ.re]
  have hd : 0 < (1 - ζ.re) ^ 2 + ζ.im ^ 2 := by nlinarith [sq_nonneg ζ.re]
  have hre : w.re = (1 - ζ.re ^ 2 - ζ.im ^ 2) / ((1 - ζ.re) ^ 2 + ζ.im ^ 2) := by
    rw [hw, Complex.div_re, Complex.normSq_apply]
    simp
    field_simp
    ring
  have him' : w.im = 2 * ζ.im / ((1 - ζ.re) ^ 2 + ζ.im ^ 2) := by
    rw [hw, Complex.div_im, Complex.normSq_apply]
    simp
    field_simp
    ring
  have hwre : 0 < w.re := by
    rw [hre]; apply div_pos _ hd; nlinarith
  have hwim : 0 ≤ w.im := by
    rw [him']; positivity
  have hle : w.im ≤ w.re := by
    rw [hre, him']; apply div_le_div_of_nonneg_right _ hd.le; nlinarith
  refine ⟨Complex.arg_nonneg_iff.mpr hwim, ?_⟩
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre)
  have h1 := abs_lt.mp habs
  have ht : Real.tan (Complex.arg w) ≤ 1 := by
    rw [Complex.tan_arg, div_le_one hwre]; exact hle
  have := Real.arctan_tan h1.1 h1.2
  rw [← this]
  calc Real.arctan (Real.tan (Complex.arg w)) ≤ Real.arctan 1 :=
        Real.arctan_strictMono.monotone ht
    _ = Real.pi / 4 := Real.arctan_one

lemma rpow_step (M ε t : ℝ) (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M) (_h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2) : M ^ t * ε ^ (1 - t) ≤ Real.sqrt (M * ε) := by
  have e1 : ε ^ (1 - t) ≤ ε ^ (1 / 2 : ℝ) * M ^ (1 / 2 - t) := by
    have : ε ^ (1 - t) = ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 - t) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hεM (by linarith))
      (Real.rpow_nonneg hε.le _)
  have e2 : M ^ t * M ^ (1 / 2 - t) = M ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  calc M ^ t * ε ^ (1 - t) ≤ M ^ t * (ε ^ (1 / 2 : ℝ) * M ^ (1 / 2 - t)) :=
        mul_le_mul_of_nonneg_left e1 (Real.rpow_nonneg hM.le _)
    _ = M ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by rw [← e2]; ring
    _ = Real.sqrt (M * ε) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow hM.le hε.le]

lemma core
    (h_two_constants_half_disk : ∀ (E : ℂ → ℂ) (U : Set ℂ) (_ : IsOpen U)
      (_ : {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im} ⊆ U) (_ : DifferentiableOn ℂ E U) (M ε : ℝ)
      (_ : 0 < M) (_ : 0 < ε) (_ : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → ‖E ζ‖ ≤ M)
      (_ : ∀ x : ℝ, |x| ≤ 1 → ‖E x‖ ≤ ε),
      ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im →
        ‖E ζ‖ ≤ M ^ (2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))) *
          ε ^ (1 - 2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))))
    (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hsub : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ U)
    (hF : DifferentiableOn ℂ F U) (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M)
    (harc : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → ‖F ζ‖ ≤ M)
    (hdiam : ∀ x : ℝ, |x| ≤ 1 → ‖F x‖ ≤ ε) :
    ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → 0 ≤ ζ.im → ‖F ζ‖ ≤ Real.sqrt (M * ε) := by
  intro ζ hζ him
  rcases him.eq_or_lt with h0 | hpos
  · have hz : ζ = ((ζ.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [← h0]
    have hre : |ζ.re| ≤ 1 := by
      exact (Complex.abs_re_le_norm ζ).trans (by linarith)
    rw [hz]
    refine (hdiam _ hre).trans ?_
    calc ε = Real.sqrt (ε * ε) := (Real.sqrt_mul_self hε.le).symm
      _ ≤ Real.sqrt (M * ε) := Real.sqrt_le_sqrt (by nlinarith)
  · have := h_two_constants_half_disk F U hU (fun ζ hζ => hsub ζ hζ.1) hF M ε hM hε
      harc hdiam ζ (by linarith) hpos
    refine this.trans ?_
    obtain ⟨a0, a1⟩ := arg_le_quarter ζ hζ him
    have hpi := Real.pi_pos
    apply rpow_step M ε _ hM hε hεM
    · positivity
    · rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; nlinarith

lemma main
    (h : ∀ (E : ℂ → ℂ) (U : Set ℂ) (_ : IsOpen U)
      (_ : {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im} ⊆ U) (_ : DifferentiableOn ℂ E U) (M ε : ℝ)
      (_ : 0 < M) (_ : 0 < ε) (_ : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → ‖E ζ‖ ≤ M)
      (_ : ∀ x : ℝ, |x| ≤ 1 → ‖E x‖ ≤ ε),
      ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im →
        ‖E ζ‖ ≤ M ^ (2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))) *
          ε ^ (1 - 2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))))
    (E : ℂ → ℂ) (M ε : ℝ) (hM0 : 0 < M) (hε0 : 0 < ε)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
    (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) :
    ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 32), ‖E z‖ ≤ Real.sqrt (M * ε) := by
  set ε' := min ε M with hε'
  have hε'0 : 0 < ε' := lt_min hε0 hM0
  have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (1 / 4 : ℂ) + ζ / 8 ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) := by
    intro ζ hζ
    rw [mem_closedBall_iff_norm]
    have : (1 / 4 : ℂ) + ζ / 8 - 1 / 4 = ζ / 8 := by ring
    rw [this, norm_div]; simp; linarith
  have hreal : ∀ x : ℝ, |x| ≤ 1 → ‖E (((1 / 4 : ℂ) + ((x : ℂ)) / 8))‖ ≤ ε' := by
    intro x hx
    have hx' := abs_le.mp hx
    have hm := hmem (x : ℂ) (by simpa using hx)
    refine le_min ?_ (hM _ hm)
    have := hε (1 / 4 + x / 8) ⟨by linarith, by linarith⟩
    convert this using 3
    push_cast; ring
  have step : ∀ σ : ℝ, |σ| = 1 → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → 0 ≤ ζ.im →
      ‖E (1 / 4 + (σ : ℂ) * ζ / 8)‖ ≤ Real.sqrt (M * ε') := by
    intro σ hσ
    let U : Set ℂ := {ζ | AnalyticAt ℂ E (1 / 4 + (σ : ℂ) * ζ / 8)}
    have hco : Continuous (fun ζ : ℂ => (1 / 4 : ℂ) + (σ : ℂ) * ζ / 8) := by fun_prop
    have hU : IsOpen U := (isOpen_analyticAt ℂ E).preimage hco
    have hnorm : ∀ ζ : ℂ, ‖(σ : ℂ) * ζ‖ = ‖ζ‖ := by
      intro ζ; rw [norm_mul]; simp [hσ]
    have hmem' : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (1 / 4 : ℂ) + (σ : ℂ) * ζ / 8 ∈
        Metric.closedBall (1 / 4 : ℂ) (1 / 8) := by
      intro ζ hζ
      have := hmem ((σ : ℂ) * ζ) (by rw [hnorm]; exact hζ)
      convert this using 2
    have hsub : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ U := fun ζ hζ => hE _ (hmem' ζ hζ)
    have hdiff : DifferentiableOn ℂ (fun ζ : ℂ => E (1 / 4 + (σ : ℂ) * ζ / 8)) U := by
      intro ζ hζ
      have h1 : DifferentiableAt ℂ E (1 / 4 + (σ : ℂ) * ζ / 8) := hζ.differentiableAt
      have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (1 / 4 : ℂ) + (σ : ℂ) * ζ / 8) ζ := by
        fun_prop
      exact (h1.comp ζ h2).differentiableWithinAt
    refine core h (fun ζ => E (1 / 4 + (σ : ℂ) * ζ / 8)) U hU hsub hdiff M ε' hM0 hε'0
      (min_le_right _ _) ?_ ?_
    · intro ζ hζ _
      exact hM _ (hmem' ζ hζ.le)
    · intro x hx
      have := hreal (σ * x) (by rw [abs_mul, hσ, one_mul]; exact hx)
      convert this using 3
      push_cast; ring
  intro z hz
  rw [mem_closedBall_iff_norm] at hz
  set ζ0 : ℂ := 8 * (z - 1 / 4) with hζ0
  have hn0 : ‖ζ0‖ ≤ 1 / 4 := by
    rw [hζ0, norm_mul]; simp; linarith
  have hzE : ∀ σ : ℝ, σ * σ = 1 → (1 / 4 : ℂ) + (σ : ℂ) * ((σ : ℂ) * ζ0) / 8 = z := by
    intro σ hσ
    have : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ
    rw [hζ0]; linear_combination (z - 1 / 4) * this
  have hfin : ‖E z‖ ≤ Real.sqrt (M * ε') := by
    rcases le_or_gt 0 ζ0.im with h0 | h0
    · have := step 1 (by simp) ζ0 hn0 h0
      rw [← hzE 1 (by norm_num)]
      simpa using this
    · have := step (-1) (by simp) (-ζ0) (by rwa [norm_neg]) (by simp; linarith)
      rw [← hzE (-1) (by norm_num)]
      simpa using this
  refine hfin.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hM0.le

end Auxiliary713

theorem clock_two_constants_inner_disk_bound_of_inputs
    (h_two_constants_half_disk : ∀ (E : ℂ → ℂ) (U : Set ℂ) (_ : IsOpen U)
      (_ : {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im} ⊆ U) (_ : DifferentiableOn ℂ E U) (M ε : ℝ)
      (_ : 0 < M) (_ : 0 < ε) (_ : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → ‖E ζ‖ ≤ M)
      (_ : ∀ x : ℝ, |x| ≤ 1 → ‖E x‖ ≤ ε),
      ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im →
        ‖E ζ‖ ≤ M ^ (2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))) *
          ε ^ (1 - 2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))))
    (E : ℂ → ℂ) (M ε : ℝ)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
    (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) :
    ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 32), ‖E z‖ ≤ Real.sqrt (M * ε) := by
  intro z hz
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM (1 / 4) (Metric.mem_closedBall_self (by norm_num)))
  have hεn : 0 ≤ ε := by
    refine (norm_nonneg _).trans (hε (1 / 4) ⟨by norm_num, by norm_num⟩)
  have hb : ∀ δ : ℝ, 0 < δ → ‖E z‖ ≤ Real.sqrt ((M + δ) * (ε + δ)) := by
    intro δ hδ
    exact Auxiliary713.main h_two_constants_half_disk E (M + δ) (ε + δ) (by linarith) (by linarith) hE
      (fun w hw => (hM w hw).trans (by linarith)) (fun x hx => (hε x hx).trans (by linarith))
      z hz
  have hlim : Filter.Tendsto (fun δ : ℝ => Real.sqrt ((M + δ) * (ε + δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (M * ε))) := by
    have hc : Continuous (fun δ : ℝ => Real.sqrt ((M + δ) * (ε + δ))) := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using hb δ hδ

end Z6
