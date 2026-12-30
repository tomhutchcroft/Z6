module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-!
# Integrated scalar transport

After subtraction of each normalized solution, positive damping gives comparison with a line
through zero. Right slopes control the ordinary derivative at zero.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6
namespace Auxiliary2991.ClockIntegratedScalarTransport

private theorem positive_start {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hs : entryS0 L ≤ flowTime L β) : 0 < β := by
  by_contra h
  have hz : β = 0 := by simpa using h
  have ht : flowTime L (0 : ℝ≥0) = 0 := Auxiliary755.flowTime_zero L
  have hp : 0 < entryS0 L := pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) 2
  rw [hz, ht] at hs
  exact hp.not_ge hs

private theorem kernel_one_diff_zero :
    DifferentiableAt ℝ
      (fun z : ℝ => 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r) 0 := by
  let f (z r : ℝ) := (1 - r) * (1 + z * r)⁻¹
  have h : ContDiffOn ℝ 1 (Function.uncurry f)
      (Set.Ioi (-1 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (1 - p.2) * (1 + p.1 * p.2)⁻¹) _
    refine ContDiffOn.mul (by fun_prop) (ContDiffOn.inv (by fun_prop) ?_)
    rintro ⟨z, r⟩ ⟨hz, hr⟩
    change -1 < z at hz
    change r ∈ Set.uIcc (0 : ℝ) 1 at hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    change 1 + z * r ≠ 0
    rcases hr.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact ne_of_gt (by nlinarith [hr.2, mul_lt_mul_of_pos_right hz h0])
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := f) (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)) h
  simpa [f, clockRadialKernel] using hd.differentiableAt.const_mul 2

/-- At a positive maximum of the excess over the line of slope E,
the left slopes force the derivative to be at least E. -/
private theorem upper {d d' : ℝ → ℝ} {E a : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a)
    (h0 : d 0 = 0) (hc : ContinuousWithinAt d (Set.Ici 0) 0)
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), HasDerivAt d (d' x) x)
    (he : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), (1 + x) * d' x + (a + 2 / x) * d x ≤ E)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) : d z ≤ E * z := by
  let g (x : ℝ) := d x - E * x
  have hdc : ContinuousOn d (Set.Icc 0 z) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hp
    · exact hc.mono Set.Icc_subset_Ici_self
    · exact (hd x ⟨hp, hx.2.trans hz.2⟩).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Set.Icc 0 z) :=
    hdc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hz.1) hgc
  by_contra! h
  have hpos : 0 < g x := (sub_pos.mpr h).trans_le (hmax (Set.right_mem_Icc.mpr hz.1))
  have hp : 0 < x := hx.1.lt_of_ne (by rintro rfl; simp [g, h0] at hpos)
  have hx' : x ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp, hx.2.trans hz.2⟩
  have hg : HasDerivAt g (d' x - E) x := by
    exact ((hd x hx').sub ((hasDerivAt_id' x).const_mul E)).congr_deriv (by rw [mul_one])
  have hdx : E ≤ d' x := by
    apply sub_nonneg.mp
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hg).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
      with y (hy : y < x) (hy0 : 0 < y)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hy0.le, hy.le.trans hx.2⟩))
      (sub_nonpos.mpr hy.le)
  have hdp : 0 < d x := (mul_nonneg hE hp.le).trans_lt (sub_pos.mp hpos)
  have h1 : E ≤ (1 + x) * d' x := le_mul_of_one_le_left (hE.trans hdx)
    (by linarith) |>.trans' hdx
  have h2 : 0 < (a + 2 / x) * d x := by positivity
  exact (he x hx').not_gt (h1.trans_lt (lt_add_of_pos_right _ h2))

private theorem derivative_bound {a x E u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hx : 0 < x) (hx' : x ≤ 1 / 2) (hE : 0 ≤ E) (hu : |u| ≤ E * x)
    (he : |(1 + x) * v + (a + 2 / x) * u| ≤ E) : |v| ≤ 4 * E := by
  have hb : |(a + 2 / x) * u| ≤ 3 * E := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a + 2 / x by positivity)]
    calc
      _ ≤ (a + 2 / x) * (E * x) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (a * x + 2) * E := by field_simp
      _ ≤ 3 * E := mul_le_mul_of_nonneg_right (by nlinarith) hE
  calc
    |v| ≤ |(1 + x) * v| := by
      rw [abs_mul, abs_of_pos (show 0 < 1 + x by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ = |(1 + x) * v + (a + 2 / x) * u - (a + 2 / x) * u| := by rw [add_sub_cancel_right]
    _ ≤ E + 3 * E := (abs_sub _ _).trans (add_le_add he hb)
    _ = 4 * E := by ring

private theorem compare {a E : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hE : 0 ≤ E)
    {d d' : ℝ → ℝ} (h0 : d 0 = 0) (hc : ContinuousWithinAt d (Set.Ici 0) 0)
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), HasDerivAt d (d' x) x)
    (he : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), |(1 + x) * d' x + (a + 2 / x) * d x| ≤ E)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |d z| ≤ E * z ∧ (HasDerivAt d (d' z) z → |d' z| ≤ 4 * E) := by
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), |d x| ≤ E * x := by
    intro x hx
    refine abs_le.mpr ⟨neg_le.mp ?_, upper hE ha h0 hc hd
      (fun t ht => (abs_le.mp (he t ht)).2) x hx⟩
    apply upper (d := -d) (d' := -d') hE ha (by simp [h0]) hc.neg
      (fun t ht => (hd t ht).neg) _ x hx
    intro t ht
    simp only [Pi.neg_apply, mul_neg, ← neg_add]
    exact neg_le.mpr (abs_le.mp (he t ht)).1
  refine ⟨hbound z hz, fun hdz => ?_⟩
  rcases hz.1.eq_or_lt with rfl | hp
  · have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hdz).2.abs
    refine le_trans (le_of_tendsto hl ?_) (show E ≤ 4 * E by linarith)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with x (hx : 0 < x) (hx' : x < 1 / 2)
    rw [slope_def_field, h0, sub_zero, sub_zero, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    exact hbound x ⟨hx.le, hx'.le⟩
  · exact derivative_bound ha ha' hp hz.2 hE (hbound z hz) (he z ⟨hp, hz.2⟩)

/-- Subtract a homogeneous solution with the same initial value. Only the
derivative conclusion needs two-sided differentiability of the kernel at zero. -/
private theorem transport {J K : ℝ → ℝ} {a E : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hK : K 0 = 1 ∧ ContinuousWithinAt K (Set.Ici 0) 0 ∧
      ∀ x > 0, HasDerivAt K ((2 * (K 0 - K x) / x - a * K x) / (1 + x)) x)
    (hJ : DifferentiableAt ℝ J 0)
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), DifferentiableAt ℝ J x)
    (he : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |(1 + x) * deriv J x + (a + 2 / x) * J x - 2 * J 0 / x| ≤ E)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |J z - K z * J 0| ≤ 4 * E * z ∧
    (DifferentiableAt ℝ K 0 → DifferentiableAt ℝ J z ∧ DifferentiableAt ℝ K z ∧
      |deriv J z - deriv K z * J 0| ≤ 4 * E) := by
  let d (x : ℝ) := J x - K x * J 0
  let d' (x : ℝ) := deriv J x - deriv K x * J 0
  have hE : 0 ≤ E :=
    (abs_nonneg _).trans (he (1 / 2) ⟨by norm_num, le_rfl⟩)
  have h0 : d 0 = 0 := by simp [d, hK.1]
  have hc : ContinuousWithinAt d (Set.Ici 0) 0 :=
    hJ.continuousAt.continuousWithinAt.sub (hK.2.1.mul continuousWithinAt_const)
  have hdr (x : ℝ) (h1 : DifferentiableAt ℝ J x) (h2 : DifferentiableAt ℝ K x) :
      HasDerivAt d (d' x) x :=
    h1.hasDerivAt.sub (h2.hasDerivAt.mul_const (J 0))
  have hdp (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) : HasDerivAt d (d' x) x :=
    hdr x (hd x hx) (hK.2.2 x hx.1).differentiableAt
  have hep (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
      |(1 + x) * d' x + (a + 2 / x) * d x| ≤ E := by
    refine le_of_eq_of_le (congrArg abs ?_) (he x hx)
    have hp := hx.1
    have hs : 0 < 1 + x := by positivity
    dsimp only [d, d']
    rw [(hK.2.2 x hp).deriv, hK.1]
    field_simp
    ring
  obtain ⟨hv, hder⟩ := compare ha ha' hE h0 hc hdp hep z hz
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hE]) hz.1), ?_⟩
  intro hK0
  have hdif : DifferentiableAt ℝ J z ∧ DifferentiableAt ℝ K z := by
    rcases hz.1.eq_or_lt with rfl | hp
    · exact ⟨hJ, hK0⟩
    · exact ⟨hd z ⟨hp, hz.2⟩, (hK.2.2 z hp).differentiableAt⟩
  exact ⟨hdif.1, hdif.2, hder (hdr z hdif.1 hdif.2)⟩

end Auxiliary2991.ClockIntegratedScalarTransport

set_option linter.unusedVariables false in
/-- Conditional on the integrated ODE, regularity at zero and the two boundary kernel statements. -/
theorem clock_integrated_scalar_transport_of_inputs_v2
    (h_clock_integrated_transport_ode_error :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ JM z ∧
          |(1 + z) * deriv JH z + (1 + 2 / z) * JH z - 2 * JH 0 / z| ≤
            C * flowLambda L βs ^ c ∧
          |(1 + z) * deriv JM z + (2 + 2 / z) * JM z - 2 * JM 0 / z| ≤
            C * flowLambda L βs ^ c)
    (h_clock_transport_integrals_contDiff_near_zero :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hs : 0 < βs) (hst : βs ≤ βt)
    (ht : (βt : ℝ≥0∞) < criticalIntensity L),
    let s := flowTime L βs
    let t := flowTime L βt
    let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
    let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
    let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
    let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
    let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    ∃ ε > (0 : ℝ),
      let I := Set.Ioo (-ε) ε
      (∀ b ∈ Set.Icc βs βt, ContDiffOn ℝ 1 (clockHTransform L b) I ∧
        ContDiffOn ℝ 1 (clockMTransform L b) I ∧
        ∀ z ∈ I, Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
          Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ =>
        (clockHTransform L p.1 p.2, deriv (clockHTransform L p.1) p.2))
        (Set.Icc βs βt ×ˢ I) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ =>
        (clockMTransform L p.1 p.2, deriv (clockMTransform L p.1) p.2))
        (Set.Icc βs βt ×ˢ I) ∧
      (∀ z ∈ I,
        IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ)) ∧
      ContDiffOn ℝ 1 JH I ∧ ContDiffOn ℝ 1 JM I)
    (h_clock_stationary_solutions_and_boundary_kernels :
      (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z) ∧
    (let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0))))
    (h_clock_normalized_homogeneous_boundary_kernels :
      let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0)))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c := by
  obtain ⟨τe₀, hτe₀, hτ⟩ := h_clock_integrated_transport_ode_error Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce Cboundary rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτle earlyCut earlyErr Cfixed
  obtain ⟨c, hc, hlate⟩ := hτ τe hτe hτle earlyCut earlyErr Cfixed
  refine ⟨c, hc, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofileOrder
  obtain ⟨C, hC, L₀, hode⟩ := hlate Klook rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    profileOrder hprofileOrder
  refine ⟨4 * C, by positivity, max L₀ 1, ?_⟩
  intro L hL T hstand hstop hvar hloss hrank βs βt hst ht hs hend
    s t h m JH JM weight K₁ K₂ z hz
  obtain ⟨hL₀, hL₁⟩ := max_le_iff.mp hL
  have ho := hode L hL₀ T hstand hstop hvar hloss hrank βs βt hst ht hs hend
  obtain ⟨ε, hε, -, -, -, hi, hregH, hregM⟩ :=
    h_clock_transport_integrals_contDiff_near_zero L hL₁ βs βt
      (Auxiliary2991.ClockIntegratedScalarTransport.positive_start hL₁ hs) hst ht
  have hmem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hH : DifferentiableAt ℝ JH 0 :=
    (hregH.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt one_ne_zero
  have hM : DifferentiableAt ℝ JM 0 :=
    (hregM.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt one_ne_zero
  have hvH := Auxiliary2991.ClockIntegratedScalarTransport.transport (J := JH) (K := K₁) (a := 1) (E := C * flowLambda L βs ^ c)
    zero_le_one (by norm_num) h_clock_stationary_solutions_and_boundary_kernels.2.1 hH
    (fun x hx => (ho x hx).2.2.1) (fun x hx => (ho x hx).2.2.2.2.1) z hz
  have hvM := Auxiliary2991.ClockIntegratedScalarTransport.transport (J := JM) (K := K₂) (a := 2) (E := C * flowLambda L βs ^ c)
    (by norm_num) le_rfl h_clock_normalized_homogeneous_boundary_kernels.2.1 hM
    (fun x hx => (ho x hx).2.2.2.1) (fun x hx => (ho x hx).2.2.2.2.2) z hz
  obtain ⟨hdH, hdK, hdv⟩ := hvH.2 Auxiliary2991.ClockIntegratedScalarTransport.kernel_one_diff_zero
  have hint :
      IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) := by
    rcases hz.1.eq_or_lt with rfl | hp
    · exact hi 0 hmem
    · have hp' := ho z ⟨hp, hz.2⟩
      exact ⟨hp'.1, hp'.2.1⟩
  rw [mul_right_comm (4 * C) z, mul_assoc 4 C]
  exact ⟨hint.1, hint.2, hdH, hdK, hvH.1, hvM.1, hdv⟩

end Z6
