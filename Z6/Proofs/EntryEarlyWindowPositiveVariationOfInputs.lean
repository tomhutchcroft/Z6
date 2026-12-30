module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.DeletedTwoPointPositiveVariationAux
import Z6.Proofs.SmoothedEndpointWeakFeedbackAux
import Z6.Proofs.ChiBijection
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Early-window positive variation of constants -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2545

/-- `log(1/j)` exceeds any given constant for large `L`. -/
theorem log_inv_entryJ_large (M : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → M ≤ Real.log (1 / entryJ L) := by
  refine ⟨⌈Real.exp M⌉₊ + 1, by omega, fun L hL => ?_⟩
  have hL' : Real.exp M ≤ (L : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp M)
    have h2 : ((⌈Real.exp M⌉₊ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp M⌉₊ ≤ L)
    linarith
  have hLpos : (0 : ℝ) < L := (Real.exp_pos M).trans_le hL'
  have hrc : (L : ℝ) ≤ (rangeCount L : ℝ) := by
    have := two_mul_le_rangeCount L
    have h : ((2 * L : ℕ) : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast this
    push_cast at h
    linarith
  rw [entryJ, one_div, inv_inv]
  calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
    _ ≤ Real.log (rangeCount L : ℝ) := Real.log_le_log (Real.exp_pos M) (hL'.trans hrc)

/-- The inverse chart of `χ` on `[x₀, χ(β)]` for `1 < x₀ ≤ χ(β)`. -/
theorem chart {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {x₀ : ℝ}
    (h1 : 1 < x₀) (hx : x₀ ≤ chiReal L β) :
    ∃ B : ℝ → ℝ≥0, B (chiReal L β) = β ∧ ContinuousOn B (Icc x₀ (chiReal L β)) ∧
      ∀ y ∈ Icc x₀ (chiReal L β), 0 < B y ∧ B y ≤ β ∧ chiReal L (B y) = y := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs : ∀ z ∈ Icc (0 : ℝ) β, ENNReal.ofReal z < criticalIntensity L := fun _ hz =>
    (ENNReal.ofReal_le_ofReal hz.2).trans_lt hβ'
  have hcont : ContinuousOn (chiReal L) (Icc 0 (β : ℝ)) := fun z hz =>
    (Auxiliary774.chi_hasDerivWithin hL hz.1 (hs z hz)).continuousWithinAt.mono Icc_subset_Ici_self
  have hmem : x₀ ∈ Icc (chiReal L 0) (chiReal L β) := by
    rw [Auxiliary815.chiReal_zero']
    exact ⟨h1.le, hx⟩
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc β.2 hcont hmem
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h, Auxiliary815.chiReal_zero'] at hce
      linarith
    · exact h
  let a : ℝ≥0 := c.toNNReal
  have hac : (a : ℝ) = c := Real.coe_toNNReal _ hc.1
  have ha : 0 < a := by
    rw [← NNReal.coe_pos, hac]
    exact hc0
  have hab : a ≤ β := by
    rw [← NNReal.coe_le_coe, hac]
    exact hc.2
  have hχa : chiReal L a = x₀ := by rw [hac, hce]
  obtain ⟨B, -, hBb, hB⟩ := Auxiliary1212.parametrization hL ha hab hβ
  rw [hχa] at hB
  refine ⟨B, hBb, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨-, -, hd⟩ := hB y hy
    have h : ContinuousAt (fun z => ((B z : ℝ)).toNNReal) y :=
      continuous_real_toNNReal.continuousAt.comp hd.continuousAt
    simp only [Real.toNNReal_coe] at h
    exact h.continuousWithinAt
  · obtain ⟨⟨hl, hu⟩, he, -⟩ := hB y hy
    exact ⟨ha.trans_le hl, hu, he⟩

end Auxiliary2545

set_option linter.unusedVariables false in
/-- The chart uses the flow variables (`Z6.flow_variables`; χ continuous, strictly increasing, χ(0)
= 1) and sec:entry#parameters (`s₀ = (1 + log(1/j))²`, `log(1/j) → ∞`). -/
theorem entry_early_window_positive_variation_of_inputs
    (h_deleted_two_point_intensity_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ),
        HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal)
          (sigmaOff L β U u v * (flowG L β * chiReal L β ^ 2)) (β : ℝ) ∧
        ContinuousAt (fun b : ℝ => sigmaOff L b U u v) (β : ℝ))
    (h_sigmaOff_eq_pivotal_weight : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
          (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
        let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
        e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal)
    (W Klook : ℝ) (hW : 0 < W) (hKlook : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨L₀, hL₀1, hLarge⟩ :=
    Auxiliary2545.log_inv_entryJ_large (max (W / Real.log 2) (32 * (Klook + W)) + 1)
  refine ⟨L₀, hL₀1, ?_⟩
  intro L hL β hβ hlow hup x v₀ x₀
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hH := hLarge L hL
  set Hc := Real.log (1 / entryJ L) with hHc
  have hH1 : W / Real.log 2 ≤ Hc := by linarith [le_max_left (W / Real.log 2) (32 * (Klook + W))]
  have hH2 : 32 * (Klook + W) ≤ Hc := by
    linarith [le_max_right (W / Real.log 2) (32 * (Klook + W))]
  have hHpos : 0 < Hc := lt_of_lt_of_le (div_pos hW hl2) hH1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < x := chiReal_pos hβ'
  have hj : 0 < entryJ L := entryJ_pos hL1
  have hlogj : Real.log (entryJ L) = -Hc := by
    rw [hHc, one_div, Real.log_inv, neg_neg]
  have hv : 0 < v₀ := Real.rpow_pos_of_pos hj W
  have hlogx₀ : Real.log x₀ = flowTime L β - W * Hc := by
    show Real.log (entryJ L ^ W * chiReal L β) = Real.log (chiReal L β) - W * Hc
    rw [Real.log_mul hv.ne' hx.ne', Real.log_rpow hj, hlogj]
    ring
  have hS0 : entryS0 L = (1 + Hc) ^ 2 := by
    rw [entryS0, entryR, hHc, one_div]
  have hpos_log : 0 < Real.log x₀ := by
    rw [hlogx₀]
    rw [hS0] at hlow
    nlinarith
  have hx₀pos : 0 < x₀ := mul_pos hv hx
  have hx₀1 : 1 < x₀ := (Real.log_pos_iff hx₀pos.le).mp hpos_log
  have hxx : x₀ ≤ x := by
    have : Real.log x₀ ≤ Real.log x := by
      rw [hlogx₀]
      show flowTime L β - W * Hc ≤ Real.log (chiReal L β)
      have : 0 ≤ W * Hc := mul_nonneg hW.le hHpos.le
      show Real.log (chiReal L β) - W * Hc ≤ Real.log (chiReal L β)
      linarith
    exact (Real.log_le_log_iff hx₀pos hx).mp this
  obtain ⟨B, hxB, hcB, hiB⟩ := Auxiliary2545.chart hL1 hβ hx₀1 hxx
  have hsub (y) (hy : y ∈ Set.Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hiB y hy).2.1).trans_lt hβ
  have hpos (y) (hy : y ∈ Set.Icc x₀ x) : 0 < B y := (hiB y hy).1
  have hσ (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (y) (hy : y ∈ Set.Icc x₀ x) :
      0 ≤ sigmaOff L (B y) U u v := by
    have h := h_sigmaOff_eq_pivotal_weight L hL1 (B y) (hpos y hy) (hsub y hy) U u v
    dsimp only at h
    rw [h.2]
    have hG : 0 < flowG L (B y) := Auxiliary243.flowG_pos hL1 (hsub y hy)
    have hsy : ENNReal.ofReal (B y : ℝ) < criticalIntensity L := by simpa using hsub y hy
    refine mul_nonneg (div_nonneg (div_nonneg (Real.sqrt_nonneg _) hG.le) ?_)
      ENNReal.toReal_nonneg
    exact mul_nonneg (B y).2 (chiReal_pos hsy).le
  have hlog : Real.log (x / x₀) = W * Hc := by
    rw [Real.log_div hx.ne' hx₀pos.ne', hlogx₀]
    show Real.log (chiReal L β) - (Real.log (chiReal L β) - W * Hc) = W * Hc
    ring
  have hkl : (Hc ^ 2)⁻¹ * Real.log (x / x₀) ≤ Real.log 2 := by
    rw [hlog]
    have h : (Hc ^ 2)⁻¹ * (W * Hc) = W / Hc := by field_simp
    rw [h, div_le_iff₀ hHpos]
    have := (div_le_iff₀ hl2).mp hH1
    linarith
  refine ⟨B, hxB, hcB, fun y hy => ⟨(hiB y hy).2.1, (hiB y hy).2.2⟩, ?_⟩
  intro τ σ H a b E
  have key (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) := Auxiliary2433.duhamel hx₀pos hxx
    (g := fun y => (twoPointOff L (B y) U u v).toReal)
    (s := fun y => sigmaOff L (B y) U u v)
    (h := fun _ => Hc) (k := (Hc ^ 2)⁻¹)
    (Auxiliary2433.comp_continuousOn (fun γ h0 hl U u v =>
      (h_deleted_two_point_intensity_derivative L hL1 γ h0 hl U u v).1) hcB hpos hsub U u v)
    (fun y hy => Auxiliary2433.comp_hasDerivAt hL1 (fun γ h0 hl U u v =>
      (h_deleted_two_point_intensity_derivative L hL1 γ h0 hl U u v).1)
      (Icc_mem_nhds hy.1 hy.2) hcB
      (fun z hz => (hiB z hz).2.2) (hpos y (Set.Ioo_subset_Icc_self hy))
      (hsub y (Set.Ioo_subset_Icc_self hy)) U u v)
    (fun y hy => hσ U u v y hy)
    (fun y _ => ENNReal.toReal_nonneg)
    aemeasurable_const (fun _ _ => le_rfl)
  refine ⟨fun U u v => ⟨(key U u v).1, (key U u v).2.1, (key U u v).2.2.1⟩, ?_⟩
  intro U u v y hy
  obtain ⟨h1, h2⟩ := (key U u v).2.2.2 y hy
  refine ⟨h1, h2.trans ?_⟩
  calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hkl
    _ = 2 := Real.exp_log two_pos

end Z6
