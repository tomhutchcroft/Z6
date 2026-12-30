module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux

/-!
# The coupling time integral as an interval integral

Near the critical intensity the time integral `ell` of the paper is the interval integral of `λ G χ`
from the intensity `β₀` at which the time equals `s₀`, and it is differentiable with derivative `λ G
χ`.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary743

theorem time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha')
  exact ENNReal.toReal_mono (susceptibility_lt_top (β := b.toNNReal) hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

theorem time_hasDerivAt {L : ℕ} {x : ℝ} (h0 : 0 < x) (h : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hχ := chiReal_pos h
  have := (diffAt_chi h0 h).hasDerivAt.log hχ.ne'
  rw [flowG_eq_deriv L h0]
  have e : deriv (chiReal L) x / chiReal L x ^ 2 * chiReal L x = deriv (chiReal L) x / chiReal L x := by
    field_simp
  rw [e]
  exact this

theorem contAt_time {L : ℕ} {x : ℝ} (h0 : 0 < x) (h : ENNReal.ofReal x < criticalIntensity L) :
    ContinuousAt (flowTime L) x :=
  (time_hasDerivAt h0 h).continuousAt

theorem carrier_of_lt {L : ℕ} {βc : ℝ≥0} (hcrit : criticalIntensity L = βc) (hc : 0 < βc) {x : ℝ}
    (hx : x < βc) : ENNReal.ofReal x < criticalIntensity L := by
  rw [hcrit, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.2 hc)).2 hx

theorem lt_of_carrier {L : ℕ} {βc : ℝ≥0} (hcrit : criticalIntensity L = βc) {x : ℝ}
    (hx : ENNReal.ofReal x < criticalIntensity L) : x < βc := by
  rw [hcrit, ← ENNReal.ofReal_coe_nnreal] at hx
  exact ((ENNReal.ofReal_lt_ofReal_iff'.1 hx).1)

/-- Strict monotonicity of the time on a range where `G` is positive. -/
theorem time_strict {L : ℕ} {βc : ℝ≥0} (hcrit : criticalIntensity L = βc) (hc : 0 < βc) {β1 : ℝ}
    (hβ1 : 0 < β1) (hG : ∀ x : ℝ, β1 ≤ x → x < βc → 0 < flowG L x) {a b : ℝ} (ha : β1 ≤ a)
    (hab : a < b) (hb : b < βc) : flowTime L a < flowTime L b := by
  have hcar : ∀ x : ℝ, x < βc → ENNReal.ofReal x < criticalIntensity L :=
    fun x hx => carrier_of_lt hcrit hc hx
  have hcont : ContinuousOn (flowTime L) (Icc a b) := fun x hx =>
    (contAt_time (hβ1.trans_le (ha.trans hx.1)) (hcar _ (hx.2.trans_lt hb))).continuousWithinAt
  have hmono : StrictMonoOn (flowTime L) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hβ1.trans_le (ha.trans hx.1.le)
    have hxc : x < βc := hx.2.trans hb
    rw [(time_hasDerivAt hx0 (hcar x hxc)).deriv]
    exact mul_pos (hG x (ha.trans hx.1.le) hxc) (chiReal_pos (hcar x hxc))
  exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- Near the critical intensity the time integral is an interval integral of `λ G χ`. -/
theorem ell_eq_integral {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0} (hcrit : criticalIntensity L = βc)
    (hc : 0 < βc)
    (hint : ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ))
    {β1 : ℝ} (hβ1 : 0 < β1) (hβ1c : β1 < βc)
    (hG : ∀ x : ℝ, β1 ≤ x → x < βc → 0 < flowG L x) (hs : entryS0 L < flowTime L β1) :
    ∃ β0 : ℝ, 0 ≤ β0 ∧ β0 < β1 ∧ ∀ b : ℝ, β1 ≤ b → b < βc →
      F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1) =
        ∫ x in β0..b, flowLambda L x * (flowG L x * chiReal L x) ∧
      IntervalIntegrable (fun x : ℝ => flowLambda L x * (flowG L x * chiReal L x)) volume β0 b := by
  have hcar : ∀ x : ℝ, x < βc → ENNReal.ofReal x < criticalIntensity L :=
    fun x hx => carrier_of_lt hcrit hc hx
  have hcont : ContinuousOn (flowTime L) (Icc 0 β1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
      exact (contWithinAt_flowTime_zero hL).mono (fun y hy => hy.1)
    · exact (contAt_time h (hcar _ (hx.2.trans_lt hβ1c))).continuousWithinAt
  have hs0 : 0 ≤ entryS0 L := by
    unfold entryS0
    exact sq_nonneg _
  obtain ⟨c, hcI, hcs⟩ := intermediate_value_Icc hβ1.le hcont
    (show entryS0 L ∈ Icc (flowTime L 0) (flowTime L β1) from
      ⟨by rw [flowTime_zero]; exact hs0, hs.le⟩)
  have hS : IsClosed (Icc 0 β1 ∩ flowTime L ⁻¹' {entryS0 L}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSc : IsCompact (Icc 0 β1 ∩ flowTime L ⁻¹' {entryS0 L}) :=
    IsCompact.of_isClosed_subset isCompact_Icc hS inter_subset_left
  obtain ⟨β0, hβ0S, hβ0max⟩ := hSc.exists_isGreatest ⟨c, hcI, hcs⟩
  have hβ0t : flowTime L β0 = entryS0 L := hβ0S.2
  have hβ0I : β0 ∈ Icc 0 β1 := hβ0S.1
  have hβ0lt : β0 < β1 := by
    refine lt_of_le_of_ne hβ0I.2 fun h => ?_
    rw [h] at hβ0t
    linarith
  have hgt : ∀ v : ℝ, 0 ≤ v → v < βc → (entryS0 L < flowTime L v ↔ β0 < v) := by
    intro v hv0 hvc
    constructor
    · intro hv
      by_contra hcon
      have := time_mono (not_lt.1 hcon) (hcar β0 (hβ0lt.trans hβ1c))
      linarith
    · intro hv
      by_cases h1 : v ≤ β1
      · have hge : entryS0 L ≤ flowTime L v := hβ0t ▸ time_mono hv.le (hcar v hvc)
        refine lt_of_le_of_ne hge fun h => ?_
        have : v ≤ β0 := hβ0max ⟨⟨hv0, h1⟩, h.symm⟩
        linarith
      · exact hs.trans_le (time_mono (not_le.1 h1).le (hcar v hvc))
  refine ⟨β0, hβ0I.1, hβ0lt, fun b hb1 hbc => ⟨?_, ?_⟩⟩
  · have hbt : entryS0 L < flowTime L b := hs.trans_le (time_mono hb1 (hcar b hbc))
    have hS1 : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
        flowTime L v ∈ Ioc (entryS0 L) (flowTime L b)} = Ioc β0 b := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨hv0, hvc, hv1, hv2⟩
        have hvlt : v < βc := lt_of_carrier hcrit hvc
        refine ⟨(hgt v hv0 hvlt).1 hv1, ?_⟩
        by_contra hcon
        have := time_strict hcrit hc hβ1 hG hb1 (not_le.1 hcon) hvlt
        linarith
      · rintro ⟨hb0v, hvb⟩
        have hv0 : 0 ≤ v := hβ0I.1.trans hb0v.le
        have hvlt : v < βc := hvb.trans_lt hbc
        exact ⟨hv0, hcar v hvlt, (hgt v hv0 hvlt).2 hb0v, time_mono hvb (hcar b hbc)⟩
    have hS2 : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
        flowTime L v ∈ Ioc (flowTime L b) (entryS0 L)} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h1, h2⟩
      linarith
    unfold F18.weightedTimeIntegral
    simp only [hS1, hS2, Measure.restrict_empty, integral_zero_measure, sub_zero]
    rw [intervalIntegral.integral_of_le (hβ0lt.le.trans hb1)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
    simp only [mul_one]
  · have h1 := hint β0.toNNReal b.toNNReal
      (by exact_mod_cast (Real.toNNReal_le_toNNReal (hβ0lt.le.trans hb1)))
      (by exact_mod_cast hcar b hbc)
      (by rw [Real.coe_toNNReal _ hβ0I.1]; exact hβ0t)
    rwa [Real.coe_toNNReal _ hβ0I.1, Real.coe_toNNReal _ (hβ1.le.trans hb1)] at h1

/-- The time integral is differentiable near the critical intensity, with derivative `λ G χ`. -/
theorem ell_hasDerivAt {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0} (hcrit : criticalIntensity L = βc)
    (hc : 0 < βc)
    (hint : ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ))
    {β1 : ℝ} (hβ1 : 0 < β1) (hβ1c : β1 < βc)
    (hG : ∀ x : ℝ, β1 ≤ x → x < βc → 0 < flowG L x) (hs : entryS0 L < flowTime L β1)
    {b : ℝ} (hb1 : β1 < b) (hbc : b < βc) :
    HasDerivAt (fun y : ℝ => F18.weightedTimeIntegral L (entryS0 L) (flowTime L y) (fun _ => 1))
      (flowLambda L b * (flowG L b * chiReal L b)) b := by
  have hcar : ∀ x : ℝ, x < βc → ENNReal.ofReal x < criticalIntensity L :=
    fun x hx => carrier_of_lt hcrit hc hx
  obtain ⟨β0, -, -, hβ0⟩ := ell_eq_integral hL hcrit hc hint hβ1 hβ1c hG hs
  have hcontOn : ContinuousOn (fun x : ℝ => flowLambda L x * (flowG L x * chiReal L x))
      (Ioo 0 (βc : ℝ)) := fun x hx =>
    (contAt_integrand hL hx.1 (hcar x hx.2)).continuousWithinAt
  have hmeas := hcontOn.stronglyMeasurableAtFilter isOpen_Ioo
    (μ := volume) b ⟨hβ1.trans hb1, hbc⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hβ0 b hb1.le hbc).2 hmeas
    (contAt_integrand hL (hβ1.trans hb1) (hcar b hbc))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hb1 hbc] with y hy
  exact (hβ0 y hy.1.le hy.2).1

end Auxiliary743

end Z6

end
