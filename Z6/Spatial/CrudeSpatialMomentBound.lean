module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Bridge.Sharpness
import Z6.Foundations.FlowVariables

/-! # Preliminary spatial moment bound -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem crudeSpatial_intensity_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (ht : entryS0 L ≤ flowTime L β) : 0 < β := by
  by_contra! h
  have hz : β = 0 := le_antisymm h zero_le
  have htzero : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hentry : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hentry.not_ge (by simpa only [hz, NNReal.coe_zero, htzero] using ht)

-- The provisional bounds for the V and λ slopes imply the sign of the S slope.
private theorem crudeSpatial_uRate_nonpos {L : ℕ} {β δ : ℝ} (hL : 1 ≤ L)
    (hβ0 : 0 < β) (hβ : ENNReal.ofReal β < criticalIntensity L) (hδ : δ ≤ 1e-5)
    (hV : |vRate L β / flowLambda L β + 6| ≤ δ)
    (hΛ : |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| ≤ δ) :
    uRate L β ≤ 0 := by
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL hβ0 hβ
  obtain ⟨_, hvUpper⟩ := abs_le.mp hV
  obtain ⟨hSlopeLower, hSlopeUpper⟩ := abs_le.mp hΛ
  have hvNeg : vRate L β < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hd).mp
      (show vRate L β / d < 0 by linarith)
  have hSlopeNeg : timeDeriv L (flowLambda L) β < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos hd)).mp
      (show timeDeriv L (flowLambda L) β / d ^ 2 < 0 by linarith)
  have hIci := Ici_mem_nhds hβ0
  have diff (f : ℝ → ℝ) (hf : timeDeriv L f β ≠ 0) : DifferentiableAt ℝ f β := by
    apply differentiableAt_of_deriv_ne_zero
    intro h
    exact hf (by rw [timeDeriv, derivWithin_of_mem_nhds hIci, h, zero_div])
  have hLogEq : (fun x : ℝ => Real.log (flowS L x)) =ᶠ[𝓝 β]
      (fun x => (Real.log continuumC4 + 2 * Real.log (flowV L x) -
        Real.log (flowLambda L x)) / 3) := by
    filter_upwards [lt_mem_nhds hβ0,
      (ENNReal.continuous_ofReal.tendsto β).eventually (gt_mem_nhds hβ)] with x hx0 hx
    have hC : continuumC4 ≠ 0 := by unfold continuumC4; positivity
    have hVx := (flowV_pos hx).ne'
    have hSx := (flowS_pos hL hx0 hx).ne'
    rw [flowLambda, Real.log_mul hC (div_ne_zero (pow_ne_zero _ hVx) (pow_ne_zero _ hSx)),
      Real.log_div (pow_ne_zero _ hVx) (pow_ne_zero _ hSx), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hVD := (diff _ hvNeg.ne).hasDerivAt
  have hΛD := (diff _ hSlopeNeg.ne).hasDerivAt.log hd.ne'
  have hD := (((hVD.const_mul 2).const_add (Real.log continuumC4)).sub hΛD).div_const 3
  have hSD := hD.congr_of_eventuallyEq hLogEq
  have hRate : uRate L β = (2 * vRate L β - timeDeriv L (flowLambda L) β / d) / 3 := by
    simp only [uRate, vRate, timeDeriv, derivWithin_of_mem_nhds hIci, hSD.deriv]
    ring
  have hRatio : uRate L β / d =
      (2 * (vRate L β / d) - timeDeriv L (flowLambda L) β / d ^ 2) / 3 := by
    rw [hRate]
    field_simp [hd.ne']
  simpa only [zero_mul] using (div_le_iff₀ hd).mp (show uRate L β / d ≤ 0 by
    linarith only [hRatio, hvUpper, hSlopeLower, hδ])

set_option linter.unusedVariables false in
/-- The spatial moment flow gives the order-two bound, and delayed Gronwall closes the induction using
one common range threshold for the lower orders. -/
theorem crude_spatial_moment_bound_of_inputs
    (h_crude_spatial_gronwall_closure : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        flowG L βt ^ (n - 1) * twoPointMoment L βt (2 * n) / corrLength L βt ^ (2 * n) ≤ C ∧
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1))
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst n
      refine ⟨3, 1, ?_⟩
      intro L hL T history βt hβt ht₀ htT
      have hβt0 := crudeSpatial_intensity_pos hL ht₀
      have hβreal : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hβt
      have hhalf : entryS0 L / 2 ≤ entryS0 L := by
        linarith only [show 0 ≤ entryS0 L from sq_nonneg _]
      obtain ⟨_, hδ, _, hPB⟩ := history.1
      obtain ⟨_, hV, hΛ, _⟩ :=
        hPB βt βt.coe_nonneg hβreal (hhalf.trans ht₀) htT
      have hu := crudeSpatial_uRate_nonpos hL (NNReal.coe_pos.mpr hβt0) hβreal hδ hV hΛ
      obtain ⟨_, _, _, _, hM, hσ, _⟩ := h_spatial_moment_flow L hL βt hβt0 hβt 2
      simp only [mul_one, Nat.sub_self, pow_zero, div_one]
      rw [hM, hσ, ← corrLength_sq]
      calc
        _ = (3 + uRate L βt) * corrLength L βt ^ 2 := by ring
        _ ≤ 3 * corrLength L βt ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · let orders := (Finset.range n).filter (fun m => 1 ≤ m)
      have lower (m : orders) : 1 ≤ (m : ℕ) ∧ (m : ℕ) < n :=
        ⟨(Finset.mem_filter.mp m.property).2,
          Finset.mem_range.mp (Finset.mem_filter.mp m.property).1⟩
      choose c l bounds using fun m : orders => ih m (lower m).2 (lower m).1
      let C' (m : ℕ) := if hm : m ∈ orders then c ⟨m, hm⟩ else 0
      obtain ⟨C, L₀, close⟩ := h_crude_spatial_gronwall_closure n hn δ M c₀ K K' hc₀ hc₀1 C'
      refine ⟨C, max L₀ (orders.attach.sup l), ?_⟩
      intro L hL T history βt hβt ht₀ htT
      refine (close L ((le_max_left _ _).trans hL) T history ?_ βt hβt ht₀ htT).2
      intro m hm hmn β hβ hs hT
      have hmo : m ∈ orders := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hm⟩
      let i : orders := ⟨m, hmo⟩
      have hl : l i ≤ L :=
        (Finset.le_sup (f := l) (Finset.mem_attach orders i)).trans
          ((le_max_right _ _).trans hL)
      simpa only [C', dite_eq_left hmo] using bounds i L hl T history β hβ hs hT

end Z6
