module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.ClockJointVolumeAndClockDerivativeAux

/-! # Analytic clock error transfer, helper lemmas -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology Pointwise ComplexConjugate

namespace Z6

namespace ClockAnalyticErrorTransferV2

open Set Auxiliary671

noncomputable section

-- The measure regularity argument from Z6.Proofs.ClockTransportIntegralsContDiffNearZero
-- gives integrability on an open complex disk as well.
private def seedWeight (L : ℕ) (b : ℝ≥0) (k : ℕ+) (d : ℕ)
    (F : Finset Site) (a c : Site) : ℝ≥0∞ :=
  (F.card : ℝ≥0∞) ^ d * ENNReal.ofReal (clockDeficit L b F 1 k a c)

private theorem lintegral_muH {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≠ ⊤) :
    (∫⁻ N, φ N ∂clockMuH L b) =
      ∫⁻ η, finLift (fun F => seedValue (seedWeight L b 1 0) φ η F) (cluster η 0)
        ∂percolationMeasure L b := by
  unfold clockMuH clockSeedH
  rw [lintegral_map (measurable_of_countable φ) measurable_snd]
  have he : seedWeight L b 1 0 = fun F a c => ENNReal.ofReal (clockDeficit L b F 1 1 a c) := by
    funext F a c
    simp [seedWeight]
  rw [he]
  exact seed_lintegral hb (fun F N => (F, N)) _ (fun p => φ p.2) (fun p => hφ p.2)

private theorem lintegral_muZH {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≠ ⊤) :
    (∫⁻ N, φ N ∂clockMuZH L b) =
      ∫⁻ η, finLift (fun F => seedValue (seedWeight L b 1 1) φ η F) (cluster η 0)
        ∂percolationMeasure L b := by
  unfold clockMuZH
  rw [lintegral_map (measurable_of_countable φ) measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) (measurable_of_countable _)]
  unfold clockSeedH
  simp only [Pi.mul_apply]
  have hh := seed_lintegral hb (fun F N => (F, N))
    (fun F a c => ENNReal.ofReal (clockDeficit L b F 1 1 a c))
    (fun p : Finset Site × ℕ => (p.1.card : ℝ≥0∞) * φ p.2)
    (fun p => ENNReal.mul_ne_top (by simp) (hφ p.2))
  rw [hh]
  apply lintegral_congr
  intro η
  congr 1
  funext F
  simp [seedValue, seedWeight, mul_left_comm, mul_comm]

private theorem lintegral_muK {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≠ ⊤) :
    (∫⁻ N, φ N ∂clockMuK L b) =
      ∫⁻ η, finLift (fun F => seedValue (seedWeight L b 2 0) φ η F) (cluster η 0)
        ∂percolationMeasure L b := by
  have he : seedWeight L b 2 0 = fun F a c => ENNReal.ofReal (clockDeficit L b F 1 2 a c) := by
    funext F a c
    simp [seedWeight]
  rw [he]
  exact seed_lintegral hb (fun _ N => N) _ φ hφ

private theorem seedWeight_regular {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {v : X → ℝ≥0} {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {r : ℝ} (hr : 0 ≤ r)
    (hExp : (∫⁻ η, ENNReal.ofReal
      (((cluster η 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster η 0).ncard))
      ∂percolationMeasure L t) ≠ ⊤)
    (hv : ContinuousOn v S) (hvt : ∀ x ∈ S, v x ≤ t)
    (k : ℕ+) {d : ℕ} (hd : d ≤ 1) (φ : X → ℕ → ℝ≥0∞)
    (hφ : ∀ N, ContinuousOn (fun x => φ x N) S) {D : ℝ} (hD : 0 ≤ D)
    (hφB : ∀ x ∈ S, ∀ N, φ x N ≤ ENNReal.ofReal (D * Real.exp (r * N))) :
    let J := fun x => ∫⁻ η,
      finLift (fun F => seedValue (seedWeight L (v x) k d) (φ x) η F) (cluster η 0)
        ∂percolationMeasure L (v x)
    ContinuousOn J S ∧ ∀ x ∈ S, J x ≠ ⊤ := by
  have he (x : X) (F : Finset Site) (a c : Site) :
      seedWeight L (v x) k d F a c =
        ENNReal.ofReal ((F.card : ℝ) ^ d * clockDeficit L (v x) F 1 k a c) := by
    simp only [seedWeight, ENNReal.ofReal_mul (by positivity : 0 ≤ (F.card : ℝ) ^ d),
      ENNReal.ofReal_pow (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
  refine seed_expectation_regular ht hr hExp hv hvt _ φ ?_ hφ
    (C := (volumeMoment L t 1).toReal * (volumeMoment L t k).toReal)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hD ?_ hφB
  · intro F a c
    simp_rw [he]
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((deficit_continuous ht F 1 k a c).comp hv hvt).const_mul _)
  · intro x hx F hF a c
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hF
    calc
      _ ≤ (F.card : ℝ) ^ d * ((volumeMoment L t 1).toReal * (volumeMoment L t k).toReal) :=
        mul_le_mul_of_nonneg_left (deficit_bound hL (hvt x hx) ht F 1 k a c) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        simpa using pow_le_pow_right₀ hcard hd

private theorem scale_regular {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ContinuousOn (clockScale L) (Icc s t) ∧
      (∀ b ∈ Icc s t, 0 < clockScale L b) ∧
      ContinuousOn (fun b : ℝ≥0 => (cycleUnitU L b 2)⁻¹) (Icc s t) ∧
      ContinuousOn (fun b : ℝ≥0 => (cycleUnitU L b 2 * zetaReal L b)⁻¹) (Icc s t) := by
  have hβ (b : ℝ≥0) (hb : b ∈ Icc s t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
  have hpos (b : ℝ≥0) (hb : b ∈ Icc s t) : 0 < (b : ℝ) := NNReal.coe_pos.mpr (hs.trans_le hb.1)
  have hcrit (b : ℝ≥0) (hb : b ∈ Icc s t) : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    simpa using hβ b hb
  have hG : ContinuousOn (fun b : ℝ≥0 => flowG L b) (Icc s t) := fun b hb =>
    ((Auxiliary743.contAt_flowG (hpos b hb) (hcrit b hb)).comp NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hχ : ContinuousOn (fun b : ℝ≥0 => chiReal L b) (Icc s t) := fun b hb =>
    ((Auxiliary743.contAt_chi (hpos b hb) (hcrit b hb)).comp NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hΛ : ContinuousOn (fun b : ℝ≥0 => flowLambda L b) (Icc s t) := fun b hb =>
    ((Auxiliary743.contAt_flowLambda hL (hpos b hb) (hcrit b hb)).comp
      NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hV : ContinuousOn (fun b : ℝ≥0 => flowV L b) (Icc s t) := fun b hb =>
    (((Auxiliary645.differentiableAt_flowV (hpos b hb) (hcrit b hb)).continuousAt).comp
      NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hζ : ContinuousOn (fun b : ℝ≥0 => zetaReal L b) (Icc s t) := by
    refine (hV.mul (hχ.pow 2)).congr fun b hb => ?_
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 (chiReal_pos (hcrit b hb)).ne')).symm
  have hζpos (b : ℝ≥0) (hb : b ∈ Icc s t) : 0 < zetaReal L b :=
    zero_lt_one.trans_le (one_le_zetaReal (hcrit b hb))
  have hden (b : ℝ≥0) (hb : b ∈ Icc s t) : 0 < Real.exp ((b : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (hpos b hb) (entryJ_pos hL)))
  have hsw : ContinuousOn (switchingFactor L) (Icc s t) := by
    unfold switchingFactor
    exact continuousOn_const.div (by fun_prop) fun b hb => (hden b hb).ne'
  have hswpos (b : ℝ≥0) (hb : b ∈ Icc s t) : 0 < switchingFactor L b :=
    div_pos (entryJ_pos hL) (hden b hb)
  have hU : ContinuousOn (fun b => cycleUnitU L b 2) (Icc s t) := by
    simp_rw [cycleUnitU_two]
    exact ((hG.pow 2).mul (hχ.pow 3)).mul hΛ
  have hUpos (b : ℝ≥0) (hb : b ∈ Icc s t) : 0 < cycleUnitU L b 2 := by
    rw [cycleUnitU_two]
    exact mul_pos (mul_pos (sq_pos_of_pos (Auxiliary243.flowG_pos hL (hβ b hb)))
      (pow_pos (chiReal_pos (hcrit b hb)) _))
      (flowLambda_pos hL (hpos b hb) (hcrit b hb))
  exact ⟨(hG.mul hχ).div hsw fun b hb => (hswpos b hb).ne',
    fun b hb => div_pos (mul_pos (Auxiliary243.flowG_pos hL (hβ b hb)) (chiReal_pos (hcrit b hb))) (hswpos b hb),
    hU.inv₀ fun b hb => (hUpos b hb).ne',
    (hU.mul hζ).inv₀ fun b hb => (mul_pos (hUpos b hb) (hζpos b hb)).ne'⟩

private theorem clock_lintegrals_regular {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {v : X → ℝ≥0} {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {r : ℝ} (hr : 0 ≤ r)
    (hExp : (∫⁻ η, ENNReal.ofReal
      (((cluster η 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster η 0).ncard))
      ∂percolationMeasure L t) ≠ ⊤)
    (hv : ContinuousOn v S) (hvt : MapsTo v S (Icc s t))
    (φ : X → ℕ → ℝ≥0∞) (hφ : ∀ N, ContinuousOn (fun x => φ x N) S) {D : ℝ} (hD : 0 ≤ D)
    (hφB : ∀ x ∈ S, ∀ N, φ x N ≤ ENNReal.ofReal (D * Real.exp (r * N))) :
    let JH := fun x => ∫⁻ N, φ x N ∂clockH L (v x)
    let JM := fun x => ∫⁻ N, φ x N ∂clockM L (v x)
    (ContinuousOn JH S ∧ ∀ x ∈ S, JH x ≠ ⊤) ∧ (ContinuousOn JM S ∧ ∀ x ∈ S, JM x ≠ ⊤) := by
  intro JH JM
  have hb (x : X) (hx : x ∈ S) : (v x : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hvt hx).2).trans_lt ht
  have hf (x : X) (hx : x ∈ S) (N : ℕ) : φ x N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hφB x hx N)
  have heH (x : X) (hx : x ∈ S) := lintegral_muH (hb x hx) (φ x) (hf x hx)
  have heZ (x : X) (hx : x ∈ S) := lintegral_muZH (hb x hx) (φ x) (hf x hx)
  have heK (x : X) (hx : x ∈ S) := lintegral_muK (hb x hx) (φ x) (hf x hx)
  have h1 := seedWeight_regular hL ht hr hExp hv (fun _ hx => (hvt hx).2)
    1 (d := 0) zero_le_one φ hφ hD hφB
  have h2 := seedWeight_regular hL ht hr hExp hv (fun _ hx => (hvt hx).2)
    1 (d := 1) le_rfl φ hφ hD hφB
  have h3 := seedWeight_regular hL ht hr hExp hv (fun _ hx => (hvt hx).2)
    2 (d := 0) zero_le_one φ hφ hD hφB
  have hHc := h1.1.congr (fun x hx => heH x hx)
  have hZc := h2.1.congr (fun x hx => heZ x hx)
  have hKc := h3.1.congr (fun x hx => heK x hx)
  have hHf (x : X) (hx : x ∈ S) := ne_top_of_le_ne_top (h1.2 x hx) (heH x hx).le
  have hZf (x : X) (hx : x ∈ S) := ne_top_of_le_ne_top (h2.2 x hx) (heZ x hx).le
  have hKf (x : X) (hx : x ∈ S) := ne_top_of_le_ne_top (h3.2 x hx) (heK x hx).le
  have hcu := scale_regular hL hs ht
  have hU := ENNReal.continuous_ofReal.comp_continuousOn (hcu.2.2.1.comp hv hvt)
  have hUZ := ENNReal.continuous_ofReal.comp_continuousOn (hcu.2.2.2.comp hv hvt)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [JH, clockH, lintegral_smul_measure, smul_eq_mul] using
      hU.ennreal_mul hHc (fun x hx => Or.inr (hHf x hx)) (fun _ _ => Or.inr ENNReal.ofReal_ne_top)
  · intro x hx
    simpa [JH, clockH, lintegral_smul_measure, smul_eq_mul] using
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHf x hx)
  · simpa [JM, clockM, clockK, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, Pi.add_def] using
      (hUZ.ennreal_mul hZc (fun x hx => Or.inr (hZf x hx)) (fun _ _ => Or.inr ENNReal.ofReal_ne_top)).add
        (hUZ.ennreal_mul hKc (fun x hx => Or.inr (hKf x hx)) (fun _ _ => Or.inr ENNReal.ofReal_ne_top))
  · intro x hx
    simpa [JM, clockM, clockK, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, Pi.add_def] using
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hZf x hx),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hKf x hx)⟩

private theorem clock_test_norm {n : ℝ} (hn : 1 / 4 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (1 / 4 : ℂ) (3 / 16)) (N : ℕ) :
    ‖clockTest n z N‖ ≤ 1 := by
  have hn₀ : 0 < n := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hn
  have hcenter : 0 ≤ 1 - (1 / 4 : ℝ) / n := sub_nonneg.mpr ((div_le_one hn₀).mpr hn)
  have hbase : ‖1 - z / (n : ℂ)‖ ≤ 1 := by
    rw [show 1 - z / (n : ℂ) = ((1 - (1 / 4 : ℝ) / n : ℝ) : ℂ) - (z - 1 / 4) / n by
      push_cast
      ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hcenter, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hn₀.le]
    have hz' : ‖z - 1 / 4‖ ≤ 1 / 4 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact hz.le.trans (by norm_num)
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right hz' hn₀.le)).trans_eq
      (sub_add_cancel _ _)
  simp only [clockTest, RCLike.ofReal_eq_complex_ofReal, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hbase

private theorem continuous_test_integral {B : Set ℝ≥0} {μ : ℝ≥0 → Measure ℕ}
    {f : ℝ≥0 → ℕ → ℂ} (hf : ∀ N, ContinuousOn (fun b => f b N) B)
    (hb : ∀ b ∈ B, ∀ N, ‖f b N‖ ≤ 1)
    (hreg : ∀ (φ : ℝ≥0 → ℕ → ℝ≥0∞),
      (∀ N, ContinuousOn (fun b => φ b N) B) →
      (∀ b ∈ B, ∀ N, φ b N ≤ 1) →
      ContinuousOn (fun b => ∫⁻ N, φ b N ∂μ b) B ∧
        ∀ b ∈ B, (∫⁻ N, φ b N ∂μ b) ≠ ⊤) :
    ContinuousOn (fun b => ∫ N, f b N ∂μ b) B := by
  have hi (b : ℝ≥0) (hb' : b ∈ B) : Integrable (f b) (μ b) := by
    have hfin := (hreg (fun _ _ => 1) (fun _ => continuousOn_const) (fun _ _ _ => le_rfl)).2 b hb'
    let _ : IsFiniteMeasure (μ b) := ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
    exact (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ (hb b hb'))
  have part (p : ℂ →L[ℝ] ℝ) (hp : ∀ w, |p w| ≤ ‖w‖) :
      ContinuousOn (fun b => p (∫ N, f b N ∂μ b)) B := by
    have pos (q : ℂ → ℝ) (hq : Continuous q) (hq' : ∀ w, q w ≤ ‖w‖) :=
      hreg (fun b N => ENNReal.ofReal (q (f b N)))
        (fun N => ENNReal.continuous_ofReal.comp_continuousOn (hq.comp_continuousOn (hf N)))
        (fun b hb' N => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((hq' _).trans (hb b hb' N)))
    obtain ⟨hpC, hpF⟩ := pos p p.continuous (fun w => (le_abs_self _).trans (hp w))
    obtain ⟨hnC, hnF⟩ := pos (fun w => -p w) p.continuous.neg
      (fun w => (neg_le_abs _).trans (hp w))
    refine ((ENNReal.continuousOn_toReal.comp hpC hpF).sub
      (ENNReal.continuousOn_toReal.comp hnC hnF)).congr ?_
    intro b hb'
    dsimp only [Function.comp_apply, Pi.sub_apply]
    rw [← p.integral_comp_comm (hi b hb')]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (p.integrable_comp (hi b hb'))
  have hRe := part Complex.reCLM Complex.abs_re_le_norm
  have hIm := part Complex.imCLM Complex.abs_im_le_norm
  exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hRe.prodMk hIm)).congr
    (fun _ _ => Complex.ext rfl rfl)

theorem transport_intervalIntegrable {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    {z : ℂ} (hz : z ∈ Metric.ball (1 / 4 : ℂ) (3 / 16)) :
    let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    IntervalIntegrable (fun b => (weight b : ℂ) *
      (clockHTransform L b.toNNReal z - clockHProfile z)) volume (s : ℝ) (t : ℝ) ∧
    IntervalIntegrable (fun b => (weight b : ℂ) *
      (clockMCirc L b.toNNReal z - clockMCircProfile z)) volume (s : ℝ) (t : ℝ) := by
  intro weight
  have hs₀ : 1 ≤ entryS0 L := by
    unfold entryS0
    nlinarith [one_le_entryR hL]
  have hs_pos : 0 < s := by
    by_contra! hs'
    rw [nonpos_iff_eq_zero.mp hs', NNReal.coe_zero, Auxiliary774.flowTime_zero] at hs
    linarith
  have hcrit (b : ℝ≥0) (hb : b ∈ Icc s t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
  -- A clock scale of at least one quarter already bounds the geometric test on this disk.
  have hn (b : ℝ≥0) (hb : b ∈ Icc s t) : 1 / 4 ≤ clockScale L b := by
    have hc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hcrit b hb
    have htime := (hs₀.trans hs).trans
      (Auxiliary774.flowTime_le_of_le hL s.coe_nonneg (NNReal.coe_le_coe.mpr hb.1) hc)
    have hχ := chiReal_pos hc
    have hχ₂ : 2 ≤ chiReal L b := by
      have he := Real.exp_le_exp.mpr htime
      rw [flowTime, Real.exp_log hχ] at he
      exact Real.exp_one_gt_two.le.trans he
    have h := Auxiliary704.scale_lower hL (hs_pos.trans_le hb.1) (hcrit b hb)
    have hmul : (1 / 2 : ℝ) * chiReal L b ≤ (2 * clockScale L b) * chiReal L b := by
      linarith
    linarith [(mul_le_mul_iff_left₀ hχ).mp hmul]
  let f (b : ℝ≥0) (N : ℕ) := clockTest (clockScale L b) z N
  have hf (N : ℕ) : ContinuousOn (fun b => f b N) (Icc s t) := by
    have hc := Complex.continuous_ofReal.comp_continuousOn (scale_regular hL hs_pos ht).1
    have hne (b : ℝ≥0) (hb : b ∈ Icc s t) : (clockScale L b : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hn b hb)).ne'
    exact (continuousOn_const.sub (continuousOn_const.div hc hne)).pow N
  have hb (b : ℝ≥0) (hb : b ∈ Icc s t) : ∀ N, ‖f b N‖ ≤ 1 := clock_test_norm (hn b hb) hz
  obtain ⟨r, hr, hExp⟩ := exp_volume hL ht
  have hreg (φ : ℝ≥0 → ℕ → ℝ≥0∞) (hφ : ∀ N, ContinuousOn (fun b => φ b N) (Icc s t))
      (hφB : ∀ b ∈ Icc s t, ∀ N, φ b N ≤ 1) :=
    clock_lintegrals_regular hL hs_pos ht hr.le (hExp 3) continuousOn_id
      (mapsTo_id (Icc s t)) φ hφ (D := 1) zero_le_one (fun b hb N =>
        (hφB b hb N).trans (by
          rw [one_mul, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))))
  have hH : ContinuousOn (fun b => clockHTransform L b z) (Icc s t) :=
    continuous_test_integral hf hb (fun φ hφ hφB => (hreg φ hφ hφB).1)
  have hM : ContinuousOn (fun b => clockMTransform L b z) (Icc s t) :=
    continuous_test_integral hf hb (fun φ hφ hφB => (hreg φ hφ hφB).2)
  have hmap : MapsTo Real.toNNReal (Icc (s : ℝ) (t : ℝ)) (Icc s t) := by
    intro b hb
    exact ⟨by simpa using Real.toNNReal_le_toNNReal hb.1,
      by simpa using Real.toNNReal_le_toNNReal hb.2⟩
  have hw : ContinuousOn weight (Icc (s : ℝ) (t : ℝ)) := by
    intro b hb
    exact (Auxiliary743.contAt_integrand hL ((NNReal.coe_pos.mpr hs_pos).trans_le hb.1)
      ((ENNReal.ofReal_le_ofReal hb.2).trans_lt (by simpa using ht))).continuousWithinAt
  have hHw := (hH.sub (continuousOn_const (c := clockHProfile z))).comp
    continuous_real_toNNReal.continuousOn hmap
  have hMw := ((hM.sub hH).sub (continuousOn_const (c := clockMCircProfile z))).comp
    continuous_real_toNNReal.continuousOn hmap
  exact ⟨((Complex.continuous_ofReal.comp_continuousOn hw).mul hHw).intervalIntegrable_of_Icc
      (NNReal.coe_le_coe.mpr hst),
    ((Complex.continuous_ofReal.comp_continuousOn hw).mul hMw).intervalIntegrable_of_Icc
      (NNReal.coe_le_coe.mpr hst)⟩

theorem weighted_time_integral_complex {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (f : ℝ≥0 → ℂ)
    (hf : IntervalIntegrable (fun b => (↑(flowLambda L b * (flowG L b * chiReal L b)) : ℂ) *
      f b.toNNReal) volume (s : ℝ) (t : ℝ)) :
    Complex.mk (F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun b => (f b).re))
        (F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun b => (f b).im)) =
      ∫ b in (s : ℝ)..(t : ℝ), (↑(flowLambda L b * (flowG L b * chiReal L b)) : ℂ) * f b.toNNReal := by
  have hab := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  apply Complex.ext
  · change F18.weightedTimeIntegral L _ _ (fun b => (f b).re) = _
    rw [Auxiliary774.wti_eq_integral hL _ s.coe_nonneg hab ht']
    rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hf]
    exact intervalIntegral.integral_congr fun b _ => by
      simp [mul_right_comm]
  · change F18.weightedTimeIntegral L _ _ (fun b => (f b).im) = _
    rw [Auxiliary774.wti_eq_integral hL _ s.coe_nonneg hab ht']
    rw [← RCLike.im_eq_complex_im, ← intervalIntegral.intervalIntegral_im hf]
    exact intervalIntegral.integral_congr fun b _ => by
      simp [mul_right_comm]

end

end ClockAnalyticErrorTransferV2

end Z6
