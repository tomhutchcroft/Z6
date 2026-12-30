module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import all Z6.Common.FlowRatesContinuous

/-! The proof bounds `(log f)'` by `C₀ j` times the derivative of the time `t = log χ`, and integrates
by monotonicity of `log f ± C₀ j t`. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2673

private theorem core {h T : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hh : ∀ x ∈ Icc u v, DifferentiableAt ℝ h x) (hT : ∀ x ∈ Icc u v, DifferentiableAt ℝ T x)
    (hb : ∀ x ∈ Icc u v, |deriv h x| ≤ c * deriv T x) :
    |h v - h u| ≤ c * (T v - T u) := by
  have hcont : ∀ k : ℝ → ℝ, (∀ x ∈ Icc u v, DifferentiableAt ℝ k x) → ContinuousOn k (Icc u v) :=
    fun k hk x hx => (hk x hx).continuousAt.continuousWithinAt
  have hk1 : MonotoneOn (fun x => c * T x - h x) (Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (hcont _ fun x hx => ((hT x hx).const_mul c).sub (hh x hx))
      (fun x hx => (((hT x (interior_subset hx)).const_mul c).sub
        (hh x (interior_subset hx))).differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have := hb x hx'
    have hd : deriv (fun x => c * T x - h x) x = c * deriv T x - deriv h x := by
      exact (((hT x hx').hasDerivAt.const_mul c).sub (hh x hx').hasDerivAt).deriv
    rw [hd]
    linarith [le_abs_self (deriv h x)]
  have hk2 : MonotoneOn (fun x => c * T x + h x) (Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (hcont _ fun x hx => ((hT x hx).const_mul c).add (hh x hx))
      (fun x hx => (((hT x (interior_subset hx)).const_mul c).add
        (hh x (interior_subset hx))).differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have := hb x hx'
    have hd : deriv (fun x => c * T x + h x) x = c * deriv T x + deriv h x := by
      exact (((hT x hx').hasDerivAt.const_mul c).add (hh x hx').hasDerivAt).deriv
    rw [hd]
    linarith [neg_abs_le (deriv h x)]
  have e1 := hk1 (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) huv
  have e2 := hk2 (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) huv
  simp only at e1 e2
  rw [abs_le]
  constructor <;> linarith

private theorem flowTime_mono {L : ℕ} {x y : ℝ} (hxy : x ≤ y)
    (hy : ENNReal.ofReal y < criticalIntensity L) : flowTime L x ≤ flowTime L y := by
  have hx' : ENNReal.ofReal x < criticalIntensity L := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hy
  unfold flowTime
  refine Real.log_le_log (chiReal_pos hx') ?_
  exact ENNReal.toReal_mono (susceptibility_lt_top hy).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy))

private theorem point_bound {L : ℕ} (hL : 1 ≤ L) {c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Auxiliary929.subcriticalWindow L)
    (hr : |timeDeriv L (fun b => Real.log (f b)) x| ≤ c) :
    |deriv (fun b => Real.log (f b)) x| ≤ c * deriv (flowTime L) x := by
  have hGc : 0 < flowG L x * chiReal L x := mul_pos (Auxiliary929.flowG_pos_real hL hx) (chiReal_pos hx.2)
  have hT : deriv (flowTime L) x = flowG L x * chiReal L x := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx.1), derivWithin_flowTime hx.1.le hx.2]
  have hd : deriv (fun b => Real.log (f b)) x =
      timeDeriv L (fun b => Real.log (f b)) x * (flowG L x * chiReal L x) := by
    rw [timeDeriv_eq _ hx.1.le hx.2, derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)]
    exact (div_mul_cancel₀ _ hGc.ne').symm
  rw [hT, hd, abs_mul, abs_of_pos hGc]
  exact mul_le_mul_of_nonneg_right hr hGc.le

private theorem seg {L : ℕ} (hL : 1 ≤ L) {a b c : ℝ} {f : ℝ → ℝ}
    (hfpos : ∀ x ∈ Auxiliary929.subcriticalWindow L, 0 < f x)
    (hfd : ∀ x ∈ Auxiliary929.subcriticalWindow L, DifferentiableAt ℝ f x)
    (hS : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Set.Icc a b →
      0 < (x : ℝ) ∧ |timeDeriv L (fun b => Real.log (f b)) x| ≤ c)
    {u v : ℝ≥0} (hu : (u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L u ∈ Set.Icc a b)
    (hv : (v : ℝ≥0∞) < criticalIntensity L ∧ flowTime L v ∈ Set.Icc a b) (huv : u ≤ v) :
    |Real.log (f v) - Real.log (f u)| ≤ c * (flowTime L v - flowTime L u) := by
  have huv' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 huv
  have hu0 := (hS u hu).1
  have hmem : ∀ x ∈ Icc (u : ℝ) v, x ∈ Auxiliary929.subcriticalWindow L ∧
      ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L (x.toNNReal : ℝ) ∈ Set.Icc a b := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hu0 hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) ?_
      simpa using hv.1
    refine ⟨⟨hx0, hxc⟩, hxc, ?_⟩
    rw [Real.coe_toNNReal x hx0.le]
    have h1 : flowTime L u ≤ flowTime L x := flowTime_mono hx.1 hxc
    have h2 : flowTime L x ≤ flowTime L v := flowTime_mono hx.2 (by simpa using hv.1)
    exact ⟨hu.2.1.trans h1, h2.trans hv.2.2⟩
  have hW : ∀ x ∈ Icc (u : ℝ) v, x ∈ Auxiliary929.subcriticalWindow L := fun x hx => (hmem x hx).1
  have key := core (h := fun b => Real.log (f b)) (T := flowTime L) (c := c) huv'
    (fun x hx => (hfd x (hW x hx)).log (hfpos x (hW x hx)).ne')
    (fun x hx => by
      have := hW x hx
      unfold flowTime
      exact (Auxiliary929.analytic_chi L x this).differentiableAt.log (chiReal_pos this.2).ne')
    (fun x hx => by
      obtain ⟨hw, hc, ht⟩ := hmem x hx
      refine point_bound hL hw ?_
      have := (hS x.toNNReal ⟨hc, ht⟩).2
      rwa [Real.coe_toNNReal x hw.1.le] at this)
  exact key

theorem sub3_drift (L : ℕ) (hL : 1 ≤ L) (a b j C₀ K₁ C : ℝ) (hj : 0 < j) (hj1 : j < 1)
    (hK₁ : 0 < K₁) (hC₀C : C₀ ≤ C)
    (hrate : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b →
      1 / 2 ≤ (β : ℝ) ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / flowLambda L β| ≤ C₀ * j)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b) :
    let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
    let maxDrift := C * K₁ * j * Real.log (1 / j)
    (∀ β' : ℝ≥0, S β' → flowTime L β' ≤ flowTime L β →
      flowTime L β - flowTime L β' ≤ K₁ * Real.log (1 / j) →
      ∀ f ∈ ({flowG L, flowV L, flowS L, flowLambda L} : Set (ℝ → ℝ)),
        Real.exp (-maxDrift) ≤ f β / f β' ∧ f β / f β' ≤ Real.exp maxDrift) := by
  intro S maxDrift β' hβ' hT hd f hf
  have hlog : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj]; linarith)
  have hc0 : 0 ≤ C₀ * j := by
    have := (hrate β hβ).2
    linarith [abs_nonneg (gRate L β), abs_nonneg (vRate L β), abs_nonneg (uRate L β),
      abs_nonneg (timeDeriv L (flowLambda L) β / flowLambda L β)]
  have hW : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Set.Icc a b →
      ENNReal.ofReal (x : ℝ) < criticalIntensity L := fun x hx => by simpa using hx.1
  have hlam : ∀ x : ℝ, x ∈ Auxiliary929.subcriticalWindow L →
      timeDeriv L (fun b => Real.log (flowLambda L b)) x =
        timeDeriv L (flowLambda L) x / flowLambda L x := by
    intro x hx
    have hpos := flowLambda_pos hL hx.1 hx.2
    have hdl := Auxiliary929.analytic_flowLambda hL x hx |>.differentiableAt
    unfold timeDeriv
    simp only [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)]
    rw [deriv.log hdl hpos.ne']
    ring
  -- the generic estimate
  have gen : ∀ g : ℝ → ℝ, (∀ x ∈ Auxiliary929.subcriticalWindow L, 0 < g x) →
      (∀ x ∈ Auxiliary929.subcriticalWindow L, DifferentiableAt ℝ g x) →
      (∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Set.Icc a b →
        |timeDeriv L (fun b => Real.log (g b)) x| ≤ C₀ * j) →
      Real.exp (-maxDrift) ≤ g β / g β' ∧ g β / g β' ≤ Real.exp maxDrift := by
    intro g hpos hdiff hbd
    have hS : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Set.Icc a b →
        0 < (x : ℝ) ∧ |timeDeriv L (fun b => Real.log (g b)) x| ≤ C₀ * j := fun x hx =>
      ⟨by linarith [(hrate x hx).1], hbd x hx⟩
    have hwβ : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L :=
      ⟨(hS β hβ).1, hW β hβ⟩
    have hwβ' : (β' : ℝ) ∈ Auxiliary929.subcriticalWindow L :=
      ⟨(hS β' hβ').1, hW β' hβ'⟩
    have hb : |Real.log (g β) - Real.log (g β')| ≤ maxDrift := by
      have hmax : C₀ * j * (flowTime L β - flowTime L β') ≤ maxDrift := by
        calc C₀ * j * (flowTime L β - flowTime L β') ≤ C₀ * j * (K₁ * Real.log (1 / j)) :=
              mul_le_mul_of_nonneg_left hd hc0
          _ = C₀ * (K₁ * j * Real.log (1 / j)) := by ring
          _ ≤ C * (K₁ * j * Real.log (1 / j)) :=
              mul_le_mul_of_nonneg_right hC₀C (by positivity)
          _ = maxDrift := by simp only [maxDrift]; ring
      rcases le_total β' β with h | h
      · have := seg hL hpos hdiff hS hβ' hβ h
        rw [abs_le] at this ⊢
        have hge : 0 ≤ flowTime L β - flowTime L β' := sub_nonneg.2 hT
        constructor <;> nlinarith [hmax]
      · have := seg hL hpos hdiff hS hβ hβ' h
        have h0 : flowTime L β' - flowTime L β = 0 := by
          have := flowTime_mono (L := L) (NNReal.coe_le_coe.2 h)
            (hW β' hβ')
          linarith
        rw [h0, mul_zero] at this
        rw [abs_sub_comm]
        refine this.trans ?_
        have : 0 ≤ maxDrift := le_trans (mul_nonneg hc0 (by linarith)) hmax
        exact this
    have hgβ := hpos _ hwβ
    have hgβ' := hpos _ hwβ'
    have hr : g β / g β' = Real.exp (Real.log (g β) - Real.log (g β')) := by
      rw [Real.exp_sub, Real.exp_log hgβ, Real.exp_log hgβ']
    rw [hr]
    rw [abs_le] at hb
    exact ⟨Real.exp_le_exp.2 hb.1, Real.exp_le_exp.2 hb.2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact gen _ (fun x hx => by
        have := Auxiliary929.flowG_pos_real hL hx; exact this)
      (fun x hx => (Auxiliary929.analytic_flowG L x hx).differentiableAt)
      (fun x hx => by
        have := (hrate x hx).2
        change |gRate L x| ≤ C₀ * j
        linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x),
          abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)])
  · exact gen _ (fun x hx => flowV_pos hx.2)
      (fun x hx => (Auxiliary929.analytic_flowV L x hx).differentiableAt)
      (fun x hx => by
        have := (hrate x hx).2
        change |vRate L x| ≤ C₀ * j
        linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x),
          abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)])
  · exact gen _ (fun x hx => flowS_pos hL hx.1 hx.2)
      (fun x hx => (Auxiliary929.analytic_flowS L x hx).differentiableAt)
      (fun x hx => by
        have := (hrate x hx).2
        change |uRate L x| ≤ C₀ * j
        linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x),
          abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)])
  · exact gen _ (fun x hx => flowLambda_pos hL hx.1 hx.2)
      (fun x hx => (Auxiliary929.analytic_flowLambda hL x hx).differentiableAt)
      (fun x hx => by
        have h1 := (hrate x hx).2
        have hw : (x : ℝ) ∈ Auxiliary929.subcriticalWindow L :=
          ⟨(by linarith [(hrate x hx).1]), hW x hx⟩
        rw [hlam _ hw]
        linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x)])

end Auxiliary2673
end Z6

end
