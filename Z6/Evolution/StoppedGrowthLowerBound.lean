module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness

/-!
# Stopped growth lower bound

The provisional slopes make `log G - θ₀ log λ` nondecreasing over the stopped interval.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

private theorem hasDerivAt_of_timeDeriv_ne_zero {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hxsub : ENNReal.ofReal x < criticalIntensity L) (f : ℝ → ℝ)
    (hf : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  rw [timeDeriv_eq _ hx.le hxsub, derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at hf ⊢
  have hderiv : deriv f x ≠ 0 := fun hz => hf (by simp [hz])
  have hspeed : flowG L x * chiReal L x ≠ 0 := fun hz => hf (by simp [hz])
  rw [div_mul_cancel₀ _ hspeed]
  exact (differentiableAt_of_deriv_ne_zero hderiv).hasDerivAt

private theorem stopped_growth_derivatives {L : ℕ} {δ x : ℝ} (hx : 0 < x)
    (hxsub : ENNReal.ofReal x < criticalIntensity L) (hδ : δ ≤ 1e-5)
    (hlambda : 0 < flowLambda L x) (hg : |gRate L x / flowLambda L x + 3| ≤ δ)
    (hlambda' : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    let speed := flowG L x * chiReal L x
    0 < flowG L x ∧ 0 < speed ∧ timeDeriv L (flowLambda L) x < 0 ∧
      HasDerivAt (flowTime L) speed x ∧
      HasDerivAt (fun b => Real.log (flowG L b)) (gRate L x * speed) x ∧
      HasDerivAt (flowLambda L) (timeDeriv L (flowLambda L) x * speed) x := by
  dsimp only
  have hgneg : gRate L x < 0 := by
    have hratio : gRate L x / flowLambda L x < 0 := by
      linarith only [(abs_le.mp hg).2, hδ]
    simpa only [zero_mul] using (div_lt_iff₀ hlambda).mp hratio
  have hlambdaneg : timeDeriv L (flowLambda L) x < 0 := by
    have hratio : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 < 0 := by
      linarith only [(abs_le.mp hlambda').2, hδ]
    simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos hlambda)).mp hratio
  have hG : 0 < flowG L x := (flowG_nonneg hxsub).lt_of_ne' (by
    intro hz
    exact hgneg.ne (by simp [gRate, timeDeriv_eq _ hx.le hxsub, hz]))
  have hspeed := mul_pos hG (chiReal_pos hxsub)
  have htime := derivWithin_flowTime hx.le hxsub
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at htime
  refine ⟨hG, hspeed, hlambdaneg, ?_, hasDerivAt_of_timeDeriv_ne_zero hx hxsub _ hgneg.ne,
    hasDerivAt_of_timeDeriv_ne_zero hx hxsub _ hlambdaneg.ne⟩
  rw [← htime]
  exact (differentiableAt_of_deriv_ne_zero (htime.trans_ne hspeed.ne')).hasDerivAt

private theorem entry_coupling_upper (c₀ : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, c₀⁻¹ * entryJ L ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge c₀⁻¹
  refine ⟨max 1 n, le_max_left _ _, fun L hL => ?_⟩
  have hL₁ := (le_max_left 1 n).trans hL
  have hcount : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hnL : n ≤ rangeCount L :=
    ((le_max_right 1 n).trans hL).trans ((by omega : L ≤ 2 * L).trans (two_mul_le_rangeCount L))
  rw [entryJ, ← div_eq_mul_inv, div_le_one hcount]
  exact hn.trans (by exact_mod_cast hnL)

-- The entry predicate supplies the entry bounds directly.
set_option linter.unusedVariables false in
theorem stopped_growth_lower_bound
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt := by
  obtain ⟨L₀, hL₀, hentry⟩ := entry_coupling_upper c₀
  refine ⟨1 / 2, by norm_num, L₀, ?_⟩
  intro L hL T history β₀ hβ₀ hstart βt hβt hstop hT
  let θ₀ : ℝ := (3 + δ) / (21 / 2 - δ)
  obtain ⟨hδpos, hδ, _, hpb⟩ := history.1
  have hden : 0 < 21 / 2 - δ := by linarith
  have hθpos : 0 ≤ θ₀ := div_nonneg (by linarith) hden.le
  have hθ : θ₀ < 0.287 := (div_lt_iff₀ hden).mpr (by linarith)
  have hθden : θ₀ * (21 / 2 - δ) = 3 + δ := div_mul_cancel₀ _ hden.ne'
  have hs₀pos : 0 < entryS0 L :=
    sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR (hL₀.trans hL)))
  have hhalf : entryS0 L / 2 ≤ entryS0 L := by linarith
  have hentry₀ := history.2 β₀ hβ₀ (hhalf.trans_eq hstart.symm) hstart.le
  have hlambda₀le : flowLambda L β₀ ≤ 1 := hentry₀.2.2.1.trans (hentry L hL)
  -- The unordered interval lets strict monotonicity of the flow time order the endpoints.
  let I := uIcc (β₀ : ℝ) (βt : ℝ)
  have hleft : (β₀ : ℝ) ∈ I := left_mem_uIcc
  have hright : (βt : ℝ) ∈ I := right_mem_uIcc
  have hnonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ x :=
    (le_min β₀.coe_nonneg βt.coe_nonneg).trans hx.1
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L := by
    apply (ENNReal.ofReal_le_ofReal hx.2).trans_lt
    rcases le_total (β₀ : ℝ) βt with h | h
    · simpa only [max_eq_right h, ENNReal.ofReal_coe_nnreal] using hβt
    · simpa only [max_eq_left h, ENNReal.ofReal_coe_nnreal] using hβ₀
  have htime_mono : MonotoneOn (flowTime L) I := by
    intro x hx y hy hxy
    exact Real.log_le_log (chiReal_pos (hsub x hx))
      (ENNReal.toReal_mono (susceptibility_lt_top (hsub y hy)).ne
        (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy)))
  have htime (x : ℝ) (hx : x ∈ I) : flowTime L x ∈ Icc (entryS0 L) (flowTime L βt) := by
    have ht := htime_mono.mapsTo_uIcc hx
    rwa [hstart, uIcc_of_le hstop] at ht
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < x := by
    refine (hnonneg x hx).lt_of_ne' ?_
    intro hz
    have ht := (htime x hx).1
    rw [hz] at ht
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero] at ht
    exact hs₀pos.not_ge ht
  have hlambda (x : ℝ) (hx : x ∈ I) : 0 < flowLambda L x :=
    flowLambda_pos (hL₀.trans hL) (hpos x hx) (hsub x hx)
  have hb (x : ℝ) (hx : x ∈ I) :=
    hpb x (hnonneg x hx) (hsub x hx) (hhalf.trans (htime x hx).1) ((htime x hx).2.trans hT)
  have hloc (x : ℝ) (hx : x ∈ I) :=
    stopped_growth_derivatives (hpos x hx) (hsub x hx) hδ (hlambda x hx) (hb x hx).1 (hb x hx).2.2.1
  have hstrict : StrictMonoOn (flowTime L) I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (hloc x hx).2.2.2.1.continuousAt.continuousWithinAt
    · intro x hx
      have hd := hloc x (interior_subset hx)
      rw [hd.2.2.2.1.deriv]
      exact hd.2.1
  have horder : (β₀ : ℝ) ≤ βt := by
    by_contra! hrev
    exact (hstrict hright hleft hrev).not_ge (hstart.le.trans hstop)
  have hlambdaanti : AntitoneOn (flowLambda L) I := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hloc x hx).2.2.2.2.2.continuousAt.continuousWithinAt
    · intro x hx
      exact (hloc x (interior_subset hx)).2.2.2.2.2.differentiableAt.differentiableWithinAt
    · intro x hx
      have hd := hloc x (interior_subset hx)
      rw [hd.2.2.2.2.2.deriv]
      exact (mul_neg_of_neg_of_pos hd.2.2.1 hd.2.1).le
  let F (x : ℝ) := Real.log (flowG L x) - θ₀ * Real.log (flowLambda L x)
  have hF (x : ℝ) (hx : x ∈ I) : HasDerivAt F
      ((gRate L x - θ₀ * (timeDeriv L (flowLambda L) x / flowLambda L x)) *
        (flowG L x * chiReal L x)) x := by
    obtain ⟨_, _, _, _, hlogG, hdLambda⟩ := hloc x hx
    convert hlogG.sub ((hdLambda.log (hlambda x hx).ne').const_mul θ₀) using 1
    rw [mul_div_right_comm]
    ring
  have hFmono : MonotoneOn F I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      rw [(hF x hxI).deriv]
      have hg : -(3 + δ) * flowLambda L x ≤ gRate L x :=
        (le_div_iff₀ (hlambda x hxI)).mp (by linarith only [(abs_le.mp (hb x hxI).1).1])
      have hr : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ -(21 / 2 - δ) := by
        linarith only [(abs_le.mp (hb x hxI).2.2.1).2]
      have hlogLambda : timeDeriv L (flowLambda L) x / flowLambda L x ≤
          -(21 / 2 - δ) * flowLambda L x := by
        calc
          _ = (timeDeriv L (flowLambda L) x / flowLambda L x ^ 2) * flowLambda L x := by
            field_simp [(hlambda x hxI).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hr (hlambda x hxI).le
      have hcompare : θ₀ * (timeDeriv L (flowLambda L) x / flowLambda L x) ≤ gRate L x := by
        calc
          _ ≤ θ₀ * (-(21 / 2 - δ) * flowLambda L x) := mul_le_mul_of_nonneg_left hlogLambda hθpos
          _ = -(3 + δ) * flowLambda L x := by rw [← mul_assoc, mul_neg, hθden]
          _ ≤ _ := hg
      exact mul_nonneg (sub_nonneg.mpr hcompare) (hloc x hxI).2.1.le
  have hG₀ := (hloc _ hleft).1
  have hGt := (hloc _ hright).1
  have hlambda₀ := hlambda _ hleft
  have hlambdat := hlambda _ hright
  have hratio := div_pos hlambdat hlambda₀
  have hlower : flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt := by
    apply (Real.log_le_log_iff (mul_pos hG₀ (Real.rpow_pos_of_pos hratio _)) hGt).mp
    rw [Real.log_mul hG₀.ne' (Real.rpow_pos_of_pos hratio _).ne', Real.log_rpow hratio,
      Real.log_div hlambdat.ne' hlambda₀.ne']
    have := hFmono hleft hright horder
    dsimp only [F] at this
    linarith
  have hlambdatle := (hlambdaanti hleft hright horder).trans hlambda₀le
  have hbase : flowLambda L βt ≤ flowLambda L βt / flowLambda L β₀ :=
    (le_div_iff₀ hlambda₀).mpr (mul_le_of_le_one_right hlambdat.le hlambda₀le)
  refine ⟨hθ, hlower, ?_⟩
  calc
    (1 / 2 : ℝ) * flowLambda L βt ^ (0.287 : ℝ) ≤ (1 / 2 : ℝ) * flowLambda L βt ^ θ₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlambdat hlambdatle hθ.le) (by norm_num)
    _ ≤ flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ :=
      mul_le_mul hentry₀.1 (Real.rpow_le_rpow hlambdat.le hbase hθpos)
        (Real.rpow_nonneg hlambdat.le _) hG₀.le
    _ ≤ flowG L βt := hlower

end Z6

end
