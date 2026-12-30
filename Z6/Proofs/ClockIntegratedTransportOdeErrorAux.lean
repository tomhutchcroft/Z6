module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-! # Regularity and integration for scalar clock transport -/

public section

open MeasureTheory Filter Set UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate ContDiff Interval

namespace Z6

namespace Auxiliary669

noncomputable section

open Auxiliary671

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

private def clockSlope (n z : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / n * (1 - z / n) ^ (N - 1)

private theorem clockTest_hasDerivAt (n z : ℝ) (N : ℕ) :
    HasDerivAt (fun x : ℝ => clockTest n x N) (-clockSlope n z N) z := by
  convert ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).div_const n)).pow N using 1
  · rfl
  · simp [clockSlope]
    ring

private theorem clockTest_bounds {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Ico (0 : ℝ) 1)
    (N : ℕ) : 0 ≤ clockTest n z N ∧ clockTest n z N ≤ (1 : ℝ) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have h0 : 0 ≤ 1 - z / n := sub_nonneg.mpr ((div_le_one hn').2 (hz.2.le.trans hn))
  have h1 : 1 - z / n ≤ 1 := sub_le_self _ (div_nonneg hz.1 hn'.le)
  change 0 ≤ (1 - z / n) ^ N ∧ (1 - z / n) ^ N ≤ 1
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

private theorem clockSlope_bounds {n z r : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (hz : z ∈ Ico (0 : ℝ) 1) (N : ℕ) :
    0 ≤ clockSlope n z N ∧ clockSlope n z N ≤ (1 / r) * Real.exp (r * N) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have h0 : 0 ≤ 1 - z / n := sub_nonneg.mpr ((div_le_one hn').2 (hz.2.le.trans hn))
  have h1 : 1 - z / n ≤ 1 := sub_le_self _ (div_nonneg hz.1 hn'.le)
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg (div_nonneg hN hn'.le) (pow_nonneg h0 _), ?_⟩
  calc
    clockSlope n z N ≤ (N : ℝ) / n * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (div_nonneg hN hn'.le)
    _ ≤ (N : ℝ) := by rw [mul_one]; exact div_le_self hN hn
    _ ≤ _ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hr]
      linarith [Real.add_one_le_exp (r * N)]

private theorem transform_regular {B : Set ℝ≥0} {n : ℝ≥0 → ℝ} {μ : ℝ≥0 → Measure ℕ}
    {r : ℝ} (hr : 0 < r) (hn : ∀ b ∈ B, 1 ≤ n b)
    (hExp : ∀ b ∈ B, (∫⁻ N : ℕ, ENNReal.ofReal (Real.exp (r * N)) ∂μ b) ≠ ⊤)
    (hval : ContinuousOn (fun p : ℝ≥0 × ℝ => ∫⁻ N,
      ENNReal.ofReal (clockTest (n p.1) p.2 N) ∂μ p.1) (B ×ˢ Ico 0 1))
    (hder : ContinuousOn (fun p : ℝ≥0 × ℝ => ∫⁻ N,
      ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1) (B ×ˢ Ico 0 1))
    (htfin : ∀ p ∈ B ×ˢ Ico (0 : ℝ) 1,
      (∫⁻ N, ENNReal.ofReal (clockTest (n p.1) p.2 N) ∂μ p.1) ≠ ⊤)
    (hdfin : ∀ p ∈ B ×ˢ Ico (0 : ℝ) 1,
      (∫⁻ N, ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1) ≠ ⊤) :
    let F := fun b z => ∫ N, clockTest (n b) z N ∂μ b
    ContinuousOn (fun p : ℝ≥0 × ℝ => F p.1 p.2) (B ×ˢ Ico 0 1) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ => deriv (F p.1) p.2) (B ×ˢ Ioo 0 1) ∧
      ∀ b ∈ B, ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (F b) z := by
  intro F
  have hD (b : ℝ≥0) (hb : b ∈ B) (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (F b) (∫ N, -clockSlope (n b) z N ∂μ b) z := by
    have hbound : Integrable (fun N : ℕ => Real.exp (r * N)) (μ b) := by
      simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        integrable_toReal_of_lintegral_ne_top
          (measurable_of_countable (fun N : ℕ => ENNReal.ofReal (Real.exp (r * N)))).aemeasurable
          (hExp b hb)
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y => clockTest (n b) y)
      (F' := fun y N => -clockSlope (n b) y N) (bound := fun N : ℕ => (1 / r) * Real.exp (r * N))
      (isOpen_Ioo.mem_nhds hz) ?_ ?_ ?_ ?_ (hbound.const_mul _) ?_).2
    · exact Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable
    · refine hbound.mono' (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ fun N => ?_)
      have h := clockTest_bounds (hn b hb) (Ioo_subset_Ico_self hz) N
      exact (Real.norm_of_nonneg h.1 ▸ h.2).trans (Real.one_le_exp (by positivity))
    · exact (measurable_of_countable _).aestronglyMeasurable
    · exact ae_of_all _ fun N y hy => by
        have h := clockSlope_bounds (hn b hb) hr (Ioo_subset_Ico_self hy) N
        simpa only [norm_neg, Real.norm_of_nonneg h.1] using h.2
    · exact ae_of_all _ fun N y _ => clockTest_hasDerivAt (n b) y N
  refine ⟨(ENNReal.continuousOn_toReal.comp hval htfin).congr ?_, ?_,
    fun b hb z hz => (hD b hb z hz).differentiableAt⟩
  · intro p hp
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun N => (clockTest_bounds (hn p.1 hp.1) hp.2 N).1)
      (measurable_of_countable _).aestronglyMeasurable
  · refine ((ENNReal.continuousOn_toReal.comp hder hdfin).neg.mono
      (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)).congr ?_
    intro p hp
    change deriv (F p.1) p.2 = -(∫⁻ N, ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1).toReal
    rw [(hD p.1 hp.1 p.2 hp.2).deriv, integral_neg, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun N => (clockSlope_bounds (hn p.1 hp.1) hr (Ioo_subset_Ico_self hp.2) N).1)
      (measurable_of_countable _).aestronglyMeasurable]

/-- Joint regularity on a compact positive-intensity interval, for clock scale at least one. -/
theorem transforms_regular {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hn : ∀ b ∈ Icc s t, 1 ≤ clockScale L b) :
    let B := Icc s t
    let regular (F : ℝ≥0 → ℝ → ℝ) :=
      ContinuousOn (fun p : ℝ≥0 × ℝ => F p.1 p.2) (B ×ˢ Ico 0 1) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ => deriv (F p.1) p.2) (B ×ˢ Ioo 0 1) ∧
      ∀ b ∈ B, ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (F b) z
    regular (clockHTransform L) ∧ regular (clockMTransform L) := by
  let B := Icc s t
  let S := B ×ˢ Ico (0 : ℝ) 1
  obtain ⟨r, hr, hExp⟩ := exp_volume hL ht
  have hc := (scale_regular hL hs ht).1
  have hDen : ContinuousOn (fun p : ℝ≥0 × ℝ => clockScale L p.1) S :=
    hc.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hnz (p : ℝ≥0 × ℝ) (hp : p ∈ S) : clockScale L p.1 ≠ 0 := (zero_lt_one.trans_le (hn p.1 hp.1)).ne'
  have hbase : ContinuousOn (fun p : ℝ≥0 × ℝ => 1 - p.2 / clockScale L p.1) S :=
    continuousOn_const.sub (continuous_snd.continuousOn.div hDen hnz)
  have htest (N : ℕ) : ContinuousOn (fun p : ℝ≥0 × ℝ =>
      ENNReal.ofReal (clockTest (clockScale L p.1) p.2 N)) S :=
    ENNReal.continuous_ofReal.comp_continuousOn (hbase.pow N)
  have hslope (N : ℕ) : ContinuousOn (fun p : ℝ≥0 × ℝ =>
      ENNReal.ofReal (clockSlope (clockScale L p.1) p.2 N)) S :=
    ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_const.div hDen hnz).mul (hbase.pow _))
  have hX := clock_lintegrals_regular (v := id) (S := B) hL hs ht hr.le (hExp 3)
    continuous_id.continuousOn (fun _ hb => hb)
    (fun _ N => ENNReal.ofReal (Real.exp (r * N))) (fun _ => continuousOn_const)
    (D := 1) zero_le_one (fun _ _ _ => by rw [one_mul])
  have hT := clock_lintegrals_regular hL hs ht hr.le (hExp 3) continuous_fst.continuousOn
    (fun _ (hp : _ ∈ S) => hp.1) _ htest (D := 1) zero_le_one (fun p hp N =>
      ENNReal.ofReal_le_ofReal (by
        rw [one_mul]
        exact (clockTest_bounds (hn p.1 hp.1) hp.2 N).2.trans (Real.one_le_exp (by positivity))))
  have hD := clock_lintegrals_regular hL hs ht hr.le (hExp 3) continuous_fst.continuousOn
    (fun _ (hp : _ ∈ S) => hp.1) _ hslope (D := 1 / r) (by positivity)
    (fun p hp N => ENNReal.ofReal_le_ofReal (clockSlope_bounds (hn p.1 hp.1) hr hp.2 N).2)
  exact ⟨transform_regular hr hn hX.1.2 hT.1.1 hD.1.1 hT.1.2 hD.1.2,
    transform_regular hr hn hX.2.2 hT.2.1 hD.2.1 hT.2.2 hD.2.2⟩

/-- A positive clock test is bounded by the constant test of the same law. -/
theorem clock_transform_mass {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Ico (0 : ℝ) 1) {μ : Measure ℕ}
    (hμ : μ univ < ⊤) :
    0 ≤ (∫ N, clockTest n z N ∂μ) ∧
      (∫ N, clockTest n z N ∂μ) ≤ ∫ _ : ℕ, (1 : ℝ) ∂μ := by
  let : IsFiniteMeasure μ := ⟨hμ⟩
  have hi : Integrable (fun _ : ℕ => (1 : ℝ)) μ := integrable_const 1
  have hb := clockTest_bounds hn hz
  exact ⟨integral_nonneg fun N => (hb N).1,
    integral_mono (hi.mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun N => by rw [Real.norm_of_nonneg (hb N).1]; exact (hb N).2))
      hi (fun N => (hb N).2)⟩

private theorem integral_hasDeriv {a b z : ℝ} (hab : a ≤ b) {I : Set ℝ}
    (hI : IsOpen I) (hz : z ∈ I) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (I ×ˢ Icc a b))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ I, HasDerivAt (fun v => f v x) (g y x) y) :
    HasDerivAt (fun y => ∫ x in a..b, f y x) (∫ x in a..b, g z x) z := by
  let D := fun x : ℝ × ℝ => fderiv ℝ (fun y => f y x.2) x.1
  let E : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  have hc : ContinuousOn D (I ×ˢ Icc a b) := (E.continuous.comp_continuousOn hg).congr
    (fun p hp => (hd p.2 hp.2 p.1 hp.1).hasFDerivAt.fderiv)
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (𝕜 := ℝ) (f := f) (a := a) (b := b)
    (hI.mem_nhds hz) (by rw [uIcc_of_le hab]; exact hf)
    (fun x hx y hy => ((hd x (by simpa only [uIcc_of_le hab] using hx) y hy).differentiableAt).differentiableWithinAt) (by simpa only [D, uIcc_of_le hab] using hc)
  have hDi : IntervalIntegrable (fun x => D (z, x)) volume a b :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hz, hx⟩)).intervalIntegrable_of_Icc hab
  have he : (∫ x in a..b, D (z, x)) 1 = ∫ x in a..b, g z x := by
    rw [ContinuousLinearMap.intervalIntegral_apply hDi]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab] using hx
    exact fderiv_apply_one_eq_deriv.trans (hd x hx' z hz).deriv
  simpa only [D, ← he] using h.hasDerivAt

/-- Differentiate a weighted discrepancy integral, including its stationary profile term. -/
theorem integral_discrepancy {a b z : ℝ} (hab : a ≤ b) (hz : z ∈ Ioo (0 : ℝ) 1)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) {F : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1) (Ico (0 : ℝ) 1 ×ˢ Icc a b))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => deriv (F p.2) p.1) (Ioo (0 : ℝ) 1 ×ˢ Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (F x) y)
    (hP : DifferentiableAt ℝ P z) :
    let f := fun y x => w x * (F x y - P y)
    let g := fun x => w x * (deriv (F x) z - deriv P z)
    (∀ y ∈ Ico (0 : ℝ) 1, IntervalIntegrable (f y) volume a b) ∧
      IntervalIntegrable g volume a b ∧
      HasDerivAt (fun y => ∫ x in a..b, f y x) (∫ x in a..b, g x) z := by
  intro f g
  have hint (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
      IntervalIntegrable (fun x => w x * F x y) volume a b :=
    (hw.mul (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hy, hx⟩))).intervalIntegrable_of_Icc hab
  have hdi : IntervalIntegrable (fun x => w x * deriv (F x) z) volume a b :=
    (hw.mul (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hz, hx⟩))).intervalIntegrable_of_Icc hab
  have hwi : IntervalIntegrable w volume a b := hw.intervalIntegrable_of_Icc hab
  have hc := hw.comp continuous_snd.continuousOn
    (fun _ (hp : _ ∈ Ioo (0 : ℝ) 1 ×ˢ Icc a b) => hp.2)
  have h := integral_hasDeriv hab isOpen_Ioo hz
    (f := fun y x => w x * F x y) (g := fun y x => w x * deriv (F x) y)
    (hc.mul (hF.mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl))) (hc.mul hF')
    (fun x hx y hy => ((hd x hx y hy).hasDerivAt).const_mul (w x))
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · simpa only [f, mul_sub] using (hint y hy).sub (hwi.mul_const (P y))
  · simpa only [g, mul_sub] using hdi.sub (hwi.mul_const (deriv P z))
  · have he (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
        (∫ x in a..b, f y x) = (∫ x in a..b, w x * F x y) - (∫ x in a..b, w x) * P y := by
      simp only [f, mul_sub, intervalIntegral.integral_sub (hint y hy) (hwi.mul_const (P y)),
        intervalIntegral.integral_mul_const]
    have h' := h.sub (hP.hasDerivAt.const_mul (∫ x in a..b, w x))
    rw [show (∫ x in a..b, g x) = (∫ x in a..b, w x * deriv (F x) z) -
        (∫ x in a..b, w x) * deriv P z by
      simp only [g, mul_sub, intervalIntegral.integral_sub hdi (hwi.mul_const (deriv P z)),
        intervalIntegral.integral_mul_const] ]
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact he y (Ioo_subset_Ico_self hy)

/-- Two-sided integral comparison for the differentiated boundary term. -/
theorem abs_integral_le {a b : ℝ} (hab : a ≤ b) {u u' D R : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hD : IntervalIntegrable D volume a b) (hR : IntervalIntegrable R volume a b)
    (h : ∀ x ∈ Ioo a b, |u' x + D x| ≤ R x) :
    |∫ x in a..b, D x| ≤ |u b| + |u a| + ∫ x in a..b, R x := by
  have h₁ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hu
    (fun x hx => (hd x hx).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hR.sub hD))
    (fun x hx => by have := (abs_le.mp (h x hx)).2; change u' x ≤ R x - D x; linarith)
  have h₂ := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hu
    (fun x hx => (hd x hx).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hD.add hR).neg)
    (fun x hx => by have := (abs_le.mp (h x hx)).1; change -(D x + R x) ≤ u' x; linarith)
  change u b - u a ≤ ∫ x in a..b, R x - D x at h₁
  change (∫ x in a..b, -(D x + R x)) ≤ u b - u a at h₂
  rw [intervalIntegral.integral_sub hR hD] at h₁
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hD hR] at h₂
  exact abs_le.mpr ⟨by linarith [le_abs_self (u b), neg_le_abs (u a)],
    by linarith [neg_le_abs (u b), le_abs_self (u a)]⟩

/-- Convert a time derivative to the intensity derivative on the positive subcritical carrier. -/
theorem deriv_eq_timeDeriv_mul {L : ℕ} (hL : 1 ≤ L) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x)
    (hxc : ENNReal.ofReal x < criticalIntensity L) :
    deriv f x = timeDeriv L f x * (flowG L x * chiReal L x) := by
  rw [timeDeriv_eq f hx.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact (div_mul_cancel₀ _ (mul_pos (Auxiliary774.flowG_pos' hL hx.le hxc) (chiReal_pos hxc)).ne').symm

/-- Integration by parts and the power integral bound the residual of a scalar transport equation. -/
theorem estimate_scalar {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {z c : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hc₁ : c ≤ 1) {B A E damping : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {F : ℝ≥0 → ℝ → ℝ} {P : ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ => F p.1 p.2) (Icc s t ×ˢ Ico 0 1))
    (hF' : ContinuousOn (fun p : ℝ≥0 × ℝ => deriv (F p.1) p.2) (Icc s t ×ˢ Ioo 0 1))
    (hd : ∀ x ∈ Icc s t, ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (F x) y)
    (hP : DifferentiableAt ℝ P z)
    (hlam : ∀ x ∈ Icc (s : ℝ) t, DifferentiableAt ℝ (flowLambda L) x ∧
      0 < flowLambda L x ∧ flowLambda L x ≤ 1 ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x ∧
      -timeDeriv L (flowLambda L) x ≤ A * flowLambda L x ^ 2)
    (hPow : IntervalIntegrable (fun x => flowLambda L x ^ (1 + c) * (flowG L x * chiReal L x))
      volume (s : ℝ) t)
    (hPowBd : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
      (fun x => flowLambda L x ^ c) ≤ flowLambda L s ^ c / (10 * c)) :
    let d := fun (x y : ℝ) => F x.toNNReal y - P y
    let w := fun x => flowLambda L x * (flowG L x * chiReal L x)
    let J := fun y => F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun x => F x y - P y)
    (∀ x ∈ Icc (s : ℝ) t, |d x z| ≤ B) →
    (∀ x ∈ Icc (s : ℝ) t, DifferentiableAt ℝ (fun y => d y z) x ∧
      |timeDeriv L (fun y => d y z) x + (1 + z) * (deriv (F x.toNNReal) z - deriv P z) +
        (damping + 2 / z) * d x z - 2 * d x 0 / z| ≤ E * flowLambda L x ^ c) →
    IntervalIntegrable (fun x => w x * d x z) volume (s : ℝ) t ∧ DifferentiableAt ℝ J z ∧
      |(1 + z) * deriv J z + (damping + 2 / z) * J z - 2 * J 0 / z| ≤
        (2 * B + (B * A + E) / (10 * c)) * flowLambda L s ^ c := by
  intro d w J hmass htransport
  let a : ℝ := s
  let b : ℝ := t
  let lam := flowLambda L
  let j := fun x => flowG L x * chiReal L x
  have ht' : ENNReal.ofReal b < criticalIntensity L := by simpa [b] using ht
  have hab : a ≤ b := NNReal.coe_le_coe.mpr hst
  have ha : 0 < a := NNReal.coe_pos.mpr hs
  have hcrit (x : ℝ) (hx : x ∈ Icc a b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
  have hj (x : ℝ) (hx : x ∈ Icc a b) : 0 < j x :=
    mul_pos (Auxiliary774.flowG_pos' hL (ha.le.trans hx.1) (hcrit x hx)) (chiReal_pos (hcrit x hx))
  have hw : ContinuousOn w (Icc a b) := fun x hx =>
    (Auxiliary743.contAt_integrand hL (ha.trans_le hx.1) (hcrit x hx)).continuousWithinAt
  have hmap (x : ℝ) (hx : x ∈ Icc a b) : x.toNNReal ∈ Icc s t := by
    have he := Real.coe_toNNReal x (ha.le.trans hx.1)
    exact ⟨NNReal.coe_le_coe.mp (by rw [he]; exact hx.1),
      NNReal.coe_le_coe.mp (by rw [he]; exact hx.2)⟩
  let swap := fun p : ℝ × ℝ => (p.2.toNNReal, p.1)
  have hswap : Continuous swap := by dsimp [swap]; fun_prop
  obtain ⟨hi, hdi, hDJ⟩ := integral_discrepancy hab hz hw (F := fun x => F x.toNNReal)
    (hF.comp hswap.continuousOn (fun p (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Icc a b) => ⟨hmap p.2 hp.2, hp.1⟩))
    (hF'.comp hswap.continuousOn
      (fun p (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc a b) => ⟨hmap p.2 hp.2, hp.1⟩))
    (fun x hx => hd x.toNNReal (hmap x hx)) hP
  dsimp only at hi hdi hDJ
  have hJ (y : ℝ) : J y = ∫ x in a..b, w x * d x y := by
    rw [show J y = _ from Auxiliary774.wti_eq_integral hL (fun x => F x y - P y) ha.le hab ht']
    exact intervalIntegral.integral_congr fun x _ => by dsimp [w, d]; ring
  have hJd : HasDerivAt J (∫ x in a..b, w x * (deriv (F x.toNNReal) z - deriv P z)) z :=
    hDJ.congr_of_eventuallyEq (Eventually.of_forall hJ)
  let D := fun x => (1 + z) * (w x * (deriv (F x.toNNReal) z - deriv P z)) +
    (damping + 2 / z) * (w x * d x z) - (2 / z) * (w x * d x 0)
  let power := fun x => lam x ^ (1 + c) * j x
  let R := fun x => (B * A + E) * power x
  have hiz := hi z (Ioo_subset_Ico_self hz)
  have hi0 := hi 0 (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
  have hDi : IntervalIntegrable D volume a b :=
    ((hdi.const_mul (1 + z)).add (hiz.const_mul (damping + 2 / z))).sub (hi0.const_mul (2 / z))
  have hR : IntervalIntegrable R volume a b := hPow.const_mul _
  have hode : (1 + z) * deriv J z + (damping + 2 / z) * J z - 2 * J 0 / z =
      ∫ x in a..b, D x := by
    rw [hJd.deriv, hJ z, hJ 0]
    unfold D
    rw [intervalIntegral.integral_sub
      ((hdi.const_mul (1 + z)).add (hiz.const_mul (damping + 2 / z))) (hi0.const_mul (2 / z)),
      intervalIntegral.integral_add (hdi.const_mul (1 + z)) (hiz.const_mul (damping + 2 / z))]
    simp only [intervalIntegral.integral_const_mul]
    ring
  refine ⟨hiz, hJd.differentiableAt, ?_⟩
  rw [hode]
  let u := fun x => lam x * d x z
  let u' := fun x => deriv lam x * d x z + lam x * deriv (fun y => d y z) x
  have huc : ContinuousOn u (Icc a b) := fun x hx =>
    ((hlam x hx).1.continuousAt.mul (htransport x hx).1.continuousAt).continuousWithinAt
  have hud (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt u (u' x) x :=
    (hlam x (Ioo_subset_Icc_self hx)).1.hasDerivAt.mul
      (htransport x (Ioo_subset_Icc_self hx)).1.hasDerivAt
  have hbound (x : ℝ) (hx : x ∈ Ioo a b) : |u' x + D x| ≤ R x := by
    have hx' := Ioo_subset_Icc_self hx
    have hl := (hlam x hx').2.1
    have htd : |timeDeriv L lam x| ≤ A * lam x ^ 2 := by
      have hneg := Auxiliary774.timeDeriv_neg_of_window hl (hlam x hx').2.2.2.1
      rw [abs_of_neg hneg]
      exact (hlam x hx').2.2.2.2
    let err := timeDeriv L (fun y => d y z) x + (1 + z) * (deriv (F x.toNNReal) z - deriv P z) +
      (damping + 2 / z) * d x z - 2 * d x 0 / z
    have herr : |err| ≤ E * lam x ^ c := (htransport x hx').2
    have he : u' x + D x = timeDeriv L lam x * d x z * j x + w x * err := by
      dsimp only [u', D, err, w]
      rw [deriv_eq_timeDeriv_mul hL lam (ha.trans hx.1) (hcrit x hx'),
        deriv_eq_timeDeriv_mul hL (fun y => d y z) (ha.trans hx.1) (hcrit x hx')]
      dsimp only [lam, j]
      ring
    have hpow : lam x * lam x ^ c = lam x ^ (1 + c) := by
      rw [Real.rpow_add hl, Real.rpow_one]
    have hpow₂ : lam x ^ 2 ≤ lam x ^ (1 + c) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hl (hlam x hx').2.2.1 (by norm_num; linarith)
    have hja := (hj x hx').le
    have hw0 : 0 ≤ w x := mul_nonneg hl.le hja
    rw [he]
    calc
      _ ≤ |timeDeriv L lam x * d x z * j x| + |w x * err| := abs_add_le _ _
      _ ≤ (A * lam x ^ 2 * B) * j x + w x * (E * lam x ^ c) := by
        simp only [abs_mul, abs_of_nonneg hja, abs_of_nonneg hw0]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul htd (hmass x hx') (abs_nonneg _) (by positivity)) hja)
          (mul_le_mul_of_nonneg_left herr hw0)
      _ ≤ R x := by
        dsimp only [R, power]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₂ hA) hB) hja
        have h2 : w x * (E * lam x ^ c) = E * (lam x ^ (1 + c) * j x) := by
          change lam x * j x * (E * lam x ^ c) = _
          rw [← hpow]
          ring
        rw [h2]
        linarith only [h1]
  have huv := abs_integral_le hab huc hud hDi hR hbound
  have hm := (Auxiliary774.lam_window hL ha.le hab ht' (fun x hx => (hlam x hx).2.1)
    (fun x hx => (hlam x hx).2.2.2.1)).1.antitoneOn
  have hSa := left_mem_Icc.mpr hab
  have hTb := right_mem_Icc.mpr hab
  have hlab := hm hSa hTb hab
  have hll : lam a ≤ lam a ^ c := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (hlam a hSa).2.1 (hlam a hSa).2.2.1 hc₁
  have huB (x : ℝ) (hx : x ∈ Icc a b) (hx' : lam x ≤ lam a) : |u x| ≤ B * lam a ^ c := by
    rw [show u x = lam x * d x z from rfl, abs_mul, abs_of_pos (hlam x hx).2.1]
    simpa only [mul_comm] using
      mul_le_mul (hx'.trans hll) (hmass x hx) (abs_nonneg _) ((hlam a hSa).2.1.le.trans hll)
  have hpower : (∫ x in a..b, power x) ≤ lam a ^ c / (10 * c) := by
    refine le_trans (le_of_eq ?_) hPowBd
    rw [Auxiliary774.wti_eq_integral hL _ ha.le hab ht']
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only [power, lam, j]
    rw [Real.coe_toNNReal _ (ha.le.trans hx.1), Real.rpow_add (hlam x hx).2.1, Real.rpow_one]
  have hRi : (∫ x in a..b, R x) ≤ (B * A + E) * (lam a ^ c / (10 * c)) := by
    rw [show (∫ x in a..b, R x) = (B * A + E) * ∫ x in a..b, power x from
      intervalIntegral.integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hpower (by positivity)
  refine huv.trans ?_
  calc
    _ ≤ B * lam a ^ c + B * lam a ^ c + (B * A + E) * (lam a ^ c / (10 * c)) :=
      add_le_add (add_le_add (huB b hTb hlab) (huB a hSa le_rfl)) hRi
    _ = _ := by ring

end

end Auxiliary669

end Z6
