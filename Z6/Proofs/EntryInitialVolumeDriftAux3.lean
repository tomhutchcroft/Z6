module

public import Mathlib
public import Z6.Foundations.EntryParameters

/-!
# Entry initial volume drift: a one-sided Gronwall bound

If `(log V)' ≥ -λ (1 + c/V) t'` along `[0, b]` then `(V + c) e^(λ t)` is nondecreasing.
-/

public section

open Set Filter
open scoped Topology

namespace Z6
namespace Auxiliary520

theorem ode_lower (lv t : ℝ → ℝ) (b lam c : ℝ) (hb : 0 ≤ b)
    (hdv : ∀ x ∈ Icc 0 b, DifferentiableWithinAt ℝ lv (Ici 0) x)
    (hdt : ∀ x ∈ Icc 0 b, DifferentiableWithinAt ℝ t (Ici 0) x)
    (hkey : ∀ x ∈ Ioo 0 b, -(lam * (Real.exp (lv x) + c)) * derivWithin t (Ici 0) x ≤
      Real.exp (lv x) * derivWithin lv (Ici 0) x) :
    (Real.exp (lv 0) + c) * Real.exp (lam * t 0) ≤
      (Real.exp (lv b) + c) * Real.exp (lam * t b) := by
  set ψ : ℝ → ℝ := fun x => (Real.exp (lv x) + c) * Real.exp (lam * t x) with hψ
  have hcont : ContinuousOn ψ (Icc 0 b) := by
    intro x hx
    have h1 := (hdv x hx).continuousWithinAt
    have h2 := (hdt x hx).continuousWithinAt
    have h3 : ContinuousWithinAt ψ (Ici 0) x :=
      ((Real.continuous_exp.continuousAt.comp_continuousWithinAt h1).add_const c).mul
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt (h2.const_smul lam))
    exact h3.mono Icc_subset_Ici_self
  have hmono : MonotoneOn ψ (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hn : Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx.1
      have h1 := ((hdv x ⟨hx.1.le, hx.2.le⟩).differentiableAt hn)
      have h2 := ((hdt x ⟨hx.1.le, hx.2.le⟩).differentiableAt hn)
      exact (((Real.differentiable_exp.differentiableAt.comp x h1).add_const c).mul
        (Real.differentiable_exp.differentiableAt.comp x (h2.const_mul lam))).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hn : Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx.1
      have h1 := ((hdv x ⟨hx.1.le, hx.2.le⟩).differentiableAt hn)
      have h2 := ((hdt x ⟨hx.1.le, hx.2.le⟩).differentiableAt hn)
      have hk := hkey x hx
      rw [derivWithin_of_mem_nhds hn, derivWithin_of_mem_nhds hn] at hk
      have hd1 : HasDerivAt (fun y => Real.exp (lv y) + c) (Real.exp (lv x) * deriv lv x) x :=
        (h1.hasDerivAt.exp).add_const c
      have hd2 : HasDerivAt (fun y => Real.exp (lam * t y)) (Real.exp (lam * t x) * (lam * deriv t x)) x :=
        (h2.hasDerivAt.const_mul lam).exp
      have e : deriv ψ x = _ := (hd1.mul hd2).deriv
      rw [e]
      have hpos := Real.exp_pos (lam * t x)
      have : 0 ≤ (Real.exp (lv x) * deriv lv x + lam * deriv t x * (Real.exp (lv x) + c)) *
          Real.exp (lam * t x) := mul_nonneg (by nlinarith) hpos.le
      nlinarith
  exact hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

/-- The drift is bounded by a constant times `k₃ + k₄/χ`. -/
theorem abs_v_le {G V χ k3 k4 w v : ℝ} (hG : 0 < G) (hV : 0 < V) (hχ : 0 < χ)
    (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) (h1G : 0 ≤ 1 - G) (h1k : 1 - G ≤ k3) (hw0 : 0 ≤ w)
    (hw : w ≤ 2 * k3 + 2 * k4 / (χ * V)) (hv : v = 3 * ((1 - G) - w) / G) :
    |v| ≤ 3 / G * (3 + 2 / V) * (k3 + k4 / χ) := by
  have hk4χ : 0 ≤ k4 / χ := div_nonneg hk4 hχ.le
  have hsplit : 2 * k4 / (χ * V) = 2 / V * (k4 / χ) := by
    field_simp
  have hsum : (1 - G) + w ≤ (3 + 2 / V) * (k3 + k4 / χ) := by
    have : 0 ≤ 2 / V := by positivity
    nlinarith [mul_nonneg this hk3]
  have habs : |((1 - G) - w)| ≤ (1 - G) + w := by
    rw [abs_le]
    constructor <;> linarith
  rw [hv, abs_div, abs_of_pos hG, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc 3 * |(1 - G) - w| / G ≤ 3 * ((3 + 2 / V) * (k3 + k4 / χ)) / G := by
        gcongr
        exact habs.trans hsum
    _ = _ := by ring

/-- The key one-sided inequality `V v ≥ -12 (ε₃ V + ε₄)` along the entry range. -/
theorem key_ineq {G V χ k3 k4 w v e3 e4 : ℝ} (hV : 0 < V) (hχ : 0 < χ)
    (h1G : 0 ≤ 1 - G) (h1k : 1 - G ≤ k3) (hk3e : k3 ≤ e3)
    (he3 : e3 ≤ 1 / 2) (hk4e : k4 ≤ e4 * χ) (hw0 : 0 ≤ w)
    (hw : w ≤ 2 * k3 + 2 * k4 / (χ * V)) (hv : v = 3 * ((1 - G) - w) / G) :
    -(12 * (e3 * V + e4)) ≤ V * v := by
  have hG : 1 / 2 ≤ G := by linarith
  have hGpos : 0 < G := by linarith
  have hk4V : 2 * k4 / (χ * V) * V ≤ 2 * e4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hχ hV]
  have hwV : w * V ≤ 2 * e3 * V + 2 * e4 := by
    have h1 : w * V ≤ (2 * k3 + 2 * k4 / (χ * V)) * V := mul_le_mul_of_nonneg_right hw hV.le
    nlinarith [mul_le_mul_of_nonneg_right hk3e hV.le]
  have hvG : v * G = 3 * ((1 - G) - w) := by
    rw [hv]
    field_simp
  have hv2 : -(6 * w) ≤ v := by
    by_contra hcon
    have hcon := not_le.1 hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv2 hV.le]

/-- From the Gronwall inequality: `V(b) ≥ 1/2`. -/
theorem V_ge_half {V0 Vb c lam t0 tb : ℝ} (hV0 : 1 ≤ V0) (ht0 : t0 = 0) (htb : 0 ≤ tb)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hlam : 0 ≤ lam) (hs : lam * tb ≤ 1 / 4)
    (h : (V0 + c) * Real.exp (lam * t0) ≤ (Vb + c) * Real.exp (lam * tb)) : 1 / 2 ≤ Vb := by
  rw [ht0, mul_zero, Real.exp_zero, mul_one] at h
  set s := lam * tb with hsdef
  have hs0 : 0 ≤ s := mul_nonneg hlam htb
  have he : 1 - s ≤ Real.exp (-s) := by
    have := Real.add_one_le_exp (-s)
    linarith
  have h2 : (1 + c) * Real.exp (-s) ≤ Vb + c := by
    have h3 : (1 + c) ≤ (Vb + c) * Real.exp s := by linarith
    have h4 : (Vb + c) * Real.exp s * Real.exp (-s) = Vb + c := by
      rw [mul_assoc, ← Real.exp_add]; simp
    calc (1 + c) * Real.exp (-s) ≤ (Vb + c) * Real.exp s * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Vb + c := h4
  nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 + c)]

theorem tendsto_entryJ : Tendsto entryJ atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun L : ℕ => ((rangeCount L : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono two_mul_le_rangeCount
          (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
    exact tendsto_inv_atTop_zero.comp h
  · filter_upwards [eventually_ge_atTop 1] with L hL using entryJ_pos hL

theorem entryJ_lt_one {L : ℕ} (hL : 1 ≤ L) : entryJ L < 1 := by
  have h := two_mul_le_rangeCount L
  have h2 : (2 : ℝ) ≤ rangeCount L := by exact_mod_cast (by omega : 2 ≤ rangeCount L)
  unfold entryJ
  rw [inv_lt_one₀ (by linarith)]
  linarith

theorem tendsto_j_log :
    Tendsto (fun L => entryJ L * (1 + Real.log (entryJ L)⁻¹)) atTop (𝓝 0) ∧
    Tendsto (fun L => entryJ L * (1 + Real.log (entryJ L)⁻¹) ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hj := tendsto_entryJ
  have hr : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      this.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun L => entryJ L ^ (1 / 2 : ℝ) * (1 + Real.log (entryJ L)⁻¹))
      atTop (𝓝 0) := by
    have h1 := (hr.comp hj).mul_const 1
    have h2 := (hlog.comp hj).neg
    have := (h1.add h2)
    simp only [zero_mul, neg_zero, add_zero] at this
    refine this.congr fun L => ?_
    simp only [Function.comp, Real.log_inv]
    ring
  have hjr : Tendsto (fun L => entryJ L ^ (1 / 2 : ℝ)) atTop (𝓝 0) := hr.comp hj
  have hsq : ∀ L : ℕ, 1 ≤ L → entryJ L = entryJ L ^ (1 / 2 : ℝ) * entryJ L ^ (1 / 2 : ℝ) := by
    intro L hL
    rw [← Real.rpow_add (entryJ_pos hL)]
    norm_num
  constructor
  · have := hjr.mul hw
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [← mul_assoc, ← hsq L hL]
  · have := hw.pow 2
    rw [zero_pow (by norm_num)] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [mul_pow, sq (entryJ L ^ (1 / 2 : ℝ)), ← hsq L hL]

end Auxiliary520
end Z6
