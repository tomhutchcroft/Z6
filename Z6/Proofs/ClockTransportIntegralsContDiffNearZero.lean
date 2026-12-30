module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Regularity of the clock transport integrals at zero

An exponential seed-volume bound permits a common two-sided neighborhood of the clock origin on a
compact subcritical interval.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff Interval
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary671

noncomputable section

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

private theorem kernel_bounds {d n r ε z : ℝ} (hd : 0 < d) (hn : d ≤ n) (hr : 0 < r)
    (hε : ε ≤ d * min (1 / 2) (r / 2)) (hz : z ∈ Ioo (-ε) ε) (N : ℕ) :
    (0 ≤ clockTest n z N ∧ clockTest n z N ≤ Real.exp (r * N)) ∧
      0 ≤ clockSlope n z N ∧ clockSlope n z N ≤ (2 / (d * r)) * Real.exp (r * N) := by
  have hn' : 0 < n := hd.trans_le hn
  have hmin : (0 : ℝ) ≤ min (1 / 2) (r / 2) := by positivity
  have hquot : |z / n| ≤ min (1 / 2) (r / 2) := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact ((abs_lt.mpr hz).le.trans hε).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hn hmin)
  have hbase : 0 ≤ 1 - z / n := by
    linarith [(le_abs_self (z / n)).trans (hquot.trans (min_le_left _ _))]
  have hexp : 1 - z / n ≤ Real.exp (r / 2) := by
    calc
      _ ≤ 1 + r / 2 := by
        linarith [(neg_le_abs (z / n)).trans (hquot.trans (min_le_right _ _))]
      _ ≤ _ := by linarith [Real.add_one_le_exp (r / 2)]
  have hpow (m : ℕ) (hm : m ≤ N) : (1 - z / n) ^ m ≤ Real.exp (r / 2 * N) := by
    refine (pow_le_pow_left₀ hbase hexp m).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
    nlinarith
  have hN : (N : ℝ) / n ≤ (2 / (d * r)) * Real.exp (r / 2 * N) := by
    have h0 : (N : ℝ) / n ≤ (N : ℝ) / d := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd hn
    apply h0.trans
    rw [div_le_iff₀ hd]
    have h1 : r / 2 * (N : ℝ) ≤ Real.exp (r / 2 * N) := by
      linarith [Real.add_one_le_exp (r / 2 * N)]
    have he : (2 / (d * r)) * Real.exp (r / 2 * N) * d =
        Real.exp (r / 2 * N) / (r / 2) := by field_simp
    rw [he, le_div_iff₀ (half_pos hr)]
    simpa [mul_comm] using h1
  rw [clockTest, clockSlope]
  refine ⟨⟨pow_nonneg hbase _, (hpow N le_rfl).trans (Real.exp_le_exp.mpr (by nlinarith))⟩,
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn'.le) (pow_nonneg hbase _), ?_⟩
  calc
    _ ≤ ((2 / (d * r)) * Real.exp (r / 2 * N)) * Real.exp (r / 2 * N) :=
      mul_le_mul hN (hpow _ (Nat.sub_le _ _)) (pow_nonneg hbase _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem clock_transform_regular {B : Set ℝ≥0} {n : ℝ≥0 → ℝ} {μ : ℝ≥0 → Measure ℕ}
    {d r ε : ℝ} (hd : 0 < d) (hr : 0 < r) (hε : ε ≤ d * min (1 / 2) (r / 2))
    (hscale : ∀ b ∈ B, d ≤ n b)
    (hExp : ∀ b ∈ B, (∫⁻ N : ℕ, ENNReal.ofReal (Real.exp (r * N)) ∂μ b) ≠ ⊤)
    (hval : ContinuousOn (fun p : ℝ≥0 × ℝ => ∫⁻ N,
        ENNReal.ofReal (clockTest (n p.1) p.2 N) ∂μ p.1) (B ×ˢ Ioo (-ε) ε))
    (hder : ContinuousOn (fun p : ℝ≥0 × ℝ => ∫⁻ N,
        ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1) (B ×ˢ Ioo (-ε) ε)) :
    let F := fun b z => ∫ N, clockTest (n b) z N ∂μ b
    (∀ b ∈ B, ContDiffOn ℝ 1 (F b) (Ioo (-ε) ε) ∧
      ∀ z ∈ Ioo (-ε) ε, Integrable (clockTest (n b) z) (μ b)) ∧
    ContinuousOn (fun p : ℝ≥0 × ℝ => (F p.1 p.2, deriv (F p.1) p.2)) (B ×ˢ Ioo (-ε) ε) := by
  intro F
  let I := Ioo (-ε) ε
  have hbound (b : ℝ≥0) (hb : b ∈ B) :
      Integrable (fun N : ℕ => Real.exp (r * N)) (μ b) := by
    have h := integrable_toReal_of_lintegral_ne_top
      (measurable_of_countable (fun N : ℕ => ENNReal.ofReal (Real.exp (r * N)))).aemeasurable (hExp b hb)
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hi (b : ℝ≥0) (hb : b ∈ B) (z : ℝ) (hz : z ∈ I) :
      Integrable (clockTest (n b) z) (μ b) := by
    refine (hbound b hb).mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun N => ?_)
    obtain ⟨⟨h0, h1⟩, _⟩ := kernel_bounds hd (hscale b hb) hr hε hz N
    simpa only [Real.norm_of_nonneg h0] using h1
  have hD (b : ℝ≥0) (hb : b ∈ B) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (F b) (∫ N, -clockSlope (n b) z N ∂μ b) z := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y => clockTest (n b) y)
      (F' := fun y N => -clockSlope (n b) y N)
      (bound := fun N : ℕ => (2 / (d * r)) * Real.exp (r * N))
      (isOpen_Ioo.mem_nhds hz) ?_ (hi b hb z hz) ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable
    · exact (measurable_of_countable _).aestronglyMeasurable
    · exact ae_of_all _ fun N y hy => by
        obtain ⟨_, h0, h1⟩ := kernel_bounds hd (hscale b hb) hr hε hy N
        simpa only [norm_neg, Real.norm_of_nonneg h0] using h1
    · exact (hbound b hb).const_mul _
    · exact ae_of_all _ fun N y _ => clockTest_hasDerivAt (n b) y N
  have he (p : ℝ≥0 × ℝ) (hp : p ∈ B ×ˢ I) :
      F p.1 p.2 = (∫⁻ N, ENNReal.ofReal (clockTest (n p.1) p.2 N) ∂μ p.1).toReal ∧
      deriv (F p.1) p.2 = -(∫⁻ N, ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1).toReal := by
    refine ⟨integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun N =>
      (kernel_bounds hd (hscale p.1 hp.1) hr hε hp.2 N).1.1)
      (measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [(hD p.1 hp.1 p.2 hp.2).deriv, integral_neg, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun N => (kernel_bounds hd (hscale p.1 hp.1) hr hε hp.2 N).2.1)
      (measurable_of_countable _).aestronglyMeasurable]
  have hfinite (p : ℝ≥0 × ℝ) (hp : p ∈ B ×ˢ I) :
      (∫⁻ N, ENNReal.ofReal (clockTest (n p.1) p.2 N) ∂μ p.1) ≠ ⊤ ∧
      (∫⁻ N, ENNReal.ofReal (clockSlope (n p.1) p.2 N) ∂μ p.1) ≠ ⊤ := by
    refine ⟨ne_top_of_le_ne_top (hExp p.1 hp.1) (lintegral_mono fun N =>
      ENNReal.ofReal_le_ofReal (kernel_bounds hd (hscale p.1 hp.1) hr hε hp.2 N).1.2), ?_⟩
    apply ne_top_of_le_ne_top (b := ∫⁻ N, ENNReal.ofReal ((2 / (d * r)) * Real.exp (r * N)) ∂μ p.1)
    · simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (d * r))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hExp p.1 hp.1)
    · exact lintegral_mono fun N =>
        ENNReal.ofReal_le_ofReal (kernel_bounds hd (hscale p.1 hp.1) hr hε hp.2 N).2.2
  have hpair : ContinuousOn (fun p : ℝ≥0 × ℝ => (F p.1 p.2, deriv (F p.1) p.2)) (B ×ˢ I) :=
    ((ENNReal.continuousOn_toReal.comp hval fun p hp => (hfinite p hp).1).prodMk
      ((ENNReal.continuousOn_toReal.comp hder fun p hp => (hfinite p hp).2).neg)).congr fun p hp =>
        Prod.ext (he p hp).1 (he p hp).2
  refine ⟨fun b hb => ⟨?_, hi b hb⟩, hpair⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun z hz => (hD b hb z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr
    (hpair.snd.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨hb, hz⟩)

private theorem transforms_regular (L : ℕ) (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 2 ∧
      let I := Ioo (-ε) ε
      (∀ b ∈ Icc s t, ContDiffOn ℝ 1 (clockHTransform L b) I ∧
        ContDiffOn ℝ 1 (clockMTransform L b) I ∧
        ∀ z ∈ I, Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
          Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ =>
        (clockHTransform L p.1 p.2, deriv (clockHTransform L p.1) p.2)) (Icc s t ×ˢ I) ∧
      ContinuousOn (fun p : ℝ≥0 × ℝ =>
        (clockMTransform L p.1 p.2, deriv (clockMTransform L p.1) p.2)) (Icc s t ×ˢ I) := by
  let B := Icc s t
  obtain ⟨hc, hp, -, -⟩ := scale_regular hL hs ht
  obtain ⟨a, ha, ha'⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst⟩ hc
  let d := clockScale L a
  have hd : 0 < d := hp a ha
  have hscale : ∀ b ∈ B, d ≤ clockScale L b := fun b hb => ha' hb
  obtain ⟨r, hr, hExp⟩ := exp_volume hL ht
  let ε : ℝ := min (1 / 2) (d * min (1 / 2) (r / 2))
  let I := Ioo (-ε) ε
  let S := B ×ˢ I
  have hε : ε ≤ d * min (1 / 2) (r / 2) := min_le_right _ _
  refine ⟨ε, lt_min (by norm_num) (mul_pos hd (lt_min (by norm_num) (half_pos hr))),
    min_le_left _ _, ?_⟩
  have hDen : ContinuousOn (fun p : ℝ≥0 × ℝ => clockScale L p.1) S :=
    hc.comp continuous_fst.continuousOn fun _ hp' => hp'.1
  have hnz (p : ℝ≥0 × ℝ) (hp' : p ∈ S) : clockScale L p.1 ≠ 0 := (hp p.1 hp'.1).ne'
  have hbase : ContinuousOn (fun p : ℝ≥0 × ℝ => 1 - p.2 / clockScale L p.1) S :=
    continuousOn_const.sub (continuous_snd.continuousOn.div hDen hnz)
  have htest (N : ℕ) : ContinuousOn (fun p : ℝ≥0 × ℝ =>
      ENNReal.ofReal (clockTest (clockScale L p.1) p.2 N)) S :=
    ENNReal.continuous_ofReal.comp_continuousOn (hbase.pow N)
  have hslope (N : ℕ) : ContinuousOn (fun p : ℝ≥0 × ℝ =>
      ENNReal.ofReal (clockSlope (clockScale L p.1) p.2 N)) S :=
    ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_const.div hDen hnz).mul (hbase.pow _))
  have hbounds (p : ℝ≥0 × ℝ) (hp' : p ∈ S) (N : ℕ) :=
    kernel_bounds hd (hscale p.1 hp'.1) hr hε hp'.2 N
  have hX := clock_lintegrals_regular (v := id) (S := B) hL hs ht hr.le (hExp 3)
    continuous_id.continuousOn (fun _ hb => hb)
    (fun _ N => ENNReal.ofReal (Real.exp (r * N))) (fun _ => continuousOn_const)
    (D := 1) zero_le_one (fun _ _ _ => by rw [one_mul])
  have hT := clock_lintegrals_regular hL hs ht hr.le (hExp 3) continuous_fst.continuousOn
    (fun _ (h : _ ∈ S) => h.1) _ htest (D := 1) zero_le_one
    (fun p hp' N => ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using (hbounds p hp' N).1.2))
  have hD := clock_lintegrals_regular hL hs ht hr.le (hExp 3) continuous_fst.continuousOn
    (fun _ (h : _ ∈ S) => h.1) _ hslope (D := 2 / (d * r)) (by positivity)
    (fun p hp' N => ENNReal.ofReal_le_ofReal (hbounds p hp' N).2.2)
  obtain ⟨hH, hcH⟩ := clock_transform_regular hd hr hε hscale hX.1.2 hT.1.1 hD.1.1
  obtain ⟨hM, hcM⟩ := clock_transform_regular hd hr hε hscale hX.2.2 hT.2.1 hD.2.1
  exact ⟨fun b hb => ⟨(hH b hb).1, (hM b hb).1, fun z hz => ⟨(hH b hb).2 z hz, (hM b hb).2 z hz⟩⟩,
    hcH, hcM⟩

private theorem radial_integral (f : ℝ → ℝ) :
    ∫ u, f u ∂clockRadialMeasure = ∫ u in (0 : ℝ)..1, 3 * (1 - u) ^ 2 * f u := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  simp (disch := positivity) [ENNReal.toReal_ofReal, smul_eq_mul]

private theorem profiles_regular {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ContDiffOn ℝ 1 (clockHProfile : ℝ → ℝ) (Ioo (-ε) ε) ∧
      ContDiffOn ℝ 1 (clockMCircProfile : ℝ → ℝ) (Ioo (-ε) ε) := by
  let I := Ioo (-ε) ε
  let S := I ×ˢ uIcc (0 : ℝ) 1
  have hk : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => clockRadialKernel p.1 p.2) S := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (1 + p.1 * p.2)⁻¹) S
    refine (show ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 1 + p.1 * p.2) S by fun_prop).inv ?_
    intro p hp
    have hu : p.2 ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hp.2
    have hz := (abs_lt.mpr hp.1).le.trans hε
    have hh : |p.1 * p.2| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans (by simpa using hz)
    linarith [neg_le_abs (p.1 * p.2)]
  have hw : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 3 * (1 - p.2) ^ 2) S := by fun_prop
  have hM : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      p.2 * (2 * clockRadialKernel p.1 p.2 + clockRadialKernel p.1 p.2 ^ 2)) S :=
    contDiffOn_snd.mul ((contDiffOn_const.mul hk).add (hk.pow 2))
  constructor
  · unfold clockHProfile
    simp_rw [radial_integral]
    exact (hw.mul hk).parametric_intervalIntegral (f := fun z u => 3 * (1 - u) ^ 2 * clockRadialKernel z u)
      isOpen_Ioo
  · unfold clockMCircProfile
    simp_rw [radial_integral]
    exact (hw.mul hM).parametric_intervalIntegral (f := fun z u =>
      3 * (1 - u) ^ 2 * (u * (2 * clockRadialKernel z u + clockRadialKernel z u ^ 2))) isOpen_Ioo

private theorem interval_parameter_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ → E}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ uIcc a b)) :
    ContinuousOn (fun z => ∫ x in a..b, f z x) I := by
  intro z hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hI z hz
  have hK : Metric.closedBall z (δ / 2) ⊆ I := fun y hy =>
    hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z (δ / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hf.mono (Set.prod_mono hK Subset.rfl))
  have hKevent : ∀ᶠ x in 𝓝[I] z, x ∈ Metric.closedBall z (δ / 2) :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z (half_pos hδ))
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hf' := hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hy, hx⟩)
    have hfi : IntervalIntegrable (f y) volume a b := hf'.intervalIntegrable
    exact (intervalIntegrable_iff.mp hfi).aestronglyMeasurable
  · filter_upwards [hKevent] with y hy
    exact ae_of_all _ fun x hx => hC (y, x) ⟨hy, uIoc_subset_uIcc hx⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun x hx => hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => ⟨hy, uIoc_subset_uIcc hx⟩) z hz

private theorem interval_parameter_regular {a b : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ uIcc a b))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ uIcc a b))
    (hd : ∀ x ∈ uIcc a b, ∀ z ∈ I, HasDerivAt (fun y => f y x) (g z x) z) :
    ContDiffOn ℝ 1 (fun z => ∫ x in a..b, f z x) I := by
  have hfd : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun y => f y p.2) p.1) (I ×ˢ uIcc a b) := by
    let E : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
    refine (E.continuous.comp_continuousOn hg).congr ?_
    intro p hp
    change fderiv ℝ (fun y => f y p.2) p.1 = E (g p.1 p.2)
    rw [← toSpanSingleton_deriv, (hd p.2 hp.2 p.1 hp.1).deriv]
    rfl
  have hD (z : ℝ) (hz : z ∈ I) :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (hI.mem_nhds hz) hf
      (fun x hx z hz' => (hd x hx z hz').differentiableAt.differentiableWithinAt) hfd
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hI]
  refine ⟨fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr ((interval_parameter_continuous hI hfd).congr fun z hz => (hD z hz).fderiv)

private theorem transport_regular {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {I : Set ℝ} (hI : IsOpen I)
    {F : ℝ≥0 → ℝ → ℝ} {P : ℝ → ℝ}
    (hslice : ∀ b ∈ Icc s t, ContDiffOn ℝ 1 (F b) I)
    (hjoint : ContinuousOn (fun p : ℝ≥0 × ℝ => (F p.1 p.2, deriv (F p.1) p.2)) (Icc s t ×ˢ I))
    (hP : ContDiffOn ℝ 1 P I) :
    (∀ z ∈ I, IntervalIntegrable (fun b : ℝ => (flowLambda L b * (flowG L b * chiReal L b)) *
      (F b.toNNReal z - P z)) volume (s : ℝ) (t : ℝ)) ∧
    ContDiffOn ℝ 1 (fun z => F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
      (fun b => F b z - P z)) I := by
  let w := fun b => flowLambda L b * (flowG L b * chiReal L b)
  let K := uIcc (s : ℝ) (t : ℝ)
  let f := fun z (b : ℝ) => w b * (F b.toNNReal z - P z)
  let g := fun z (b : ℝ) => w b * (deriv (F b.toNNReal) z - deriv P z)
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hmap (b : ℝ) (hb : b ∈ K) : b.toNNReal ∈ Icc s t := by
    rw [show K = Icc (s : ℝ) (t : ℝ) from uIcc_of_le hst'] at hb
    have hb₀ : 0 ≤ b := s.coe_nonneg.trans hb.1
    constructor
    · exact_mod_cast (Real.coe_toNNReal b hb₀).symm ▸ hb.1
    · exact_mod_cast (Real.coe_toNNReal b hb₀).symm ▸ hb.2
  have hbC (b : ℝ) (hb : b ∈ K) : ENNReal.ofReal b < criticalIntensity L := by
    rw [show K = Icc (s : ℝ) (t : ℝ) from uIcc_of_le hst'] at hb
    exact (ENNReal.ofReal_le_ofReal hb.2).trans_lt (by simpa using ht)
  have hw : ContinuousOn w K := by
    intro b hb
    have hb' : b ∈ Icc (s : ℝ) (t : ℝ) := by simpa only [K, uIcc_of_le hst'] using hb
    have hb₀ := hb'.1
    exact (Auxiliary743.contAt_integrand hL ((NNReal.coe_pos.mpr hs).trans_le hb₀) (hbC b hb)).continuousWithinAt
  have hprod : Continuous (fun p : ℝ × ℝ => (p.2.toNNReal, p.1)) := by fun_prop
  have hJ := hjoint.comp hprod.continuousOn (fun p (hp : p ∈ I ×ˢ K) => ⟨hmap p.2 hp.2, hp.1⟩)
  have hw' := hw.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ I ×ˢ K) => hp.2)
  have hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ K) :=
    hw'.mul (hJ.fst.sub (hP.continuousOn.comp continuous_fst.continuousOn fun _ hp => hp.1))
  have hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ K) :=
    hw'.mul (hJ.snd.sub ((hP.continuousOn_deriv_of_isOpen hI (by norm_num)).comp
      continuous_fst.continuousOn fun _ hp => hp.1))
  have hd (b : ℝ) (hb : b ∈ K) (z : ℝ) (hz : z ∈ I) : HasDerivAt (fun y => f y b) (g z b) z := by
    have hF := ((hslice b.toNNReal (hmap b hb)).differentiableOn (by norm_num) z hz).differentiableAt
      (hI.mem_nhds hz)
    have hP' := (hP.differentiableOn (by norm_num) z hz).differentiableAt (hI.mem_nhds hz)
    exact (hF.hasDerivAt.sub hP'.hasDerivAt).const_mul _
  refine ⟨fun z hz => ?_, ?_⟩
  · exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun b hb => ⟨hz, hb⟩)).intervalIntegrable
  · have he (z : ℝ) : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
        (fun b => F b z - P z) = ∫ b in (s : ℝ)..(t : ℝ), f z b := by
      rw [Auxiliary774.wti_eq_integral hL _ s.coe_nonneg hst' (by simpa using ht)]
      apply intervalIntegral.integral_congr
      intro b _
      dsimp [f, w]
      ring
    simp_rw [he]
    exact interval_parameter_regular hI hf hg hd

end

end Auxiliary671

open Auxiliary671

/-- A compact subcritical interval lies at positive intensity for the clock unit. Take a common open
clock neighbourhood of zero on the interval. The centered M transform inherits continuity of its
first derivative. -/
theorem clock_transport_integrals_contDiff_near_zero
    (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hs : 0 < βs) (hst : βs ≤ βt)
    (ht : (βt : ℝ≥0∞) < criticalIntensity L) :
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
      ContDiffOn ℝ 1 JH I ∧ ContDiffOn ℝ 1 JM I := by
  intro s t h m JH JM weight
  obtain ⟨ε, hε, hε₁, hslice, hH, hM⟩ := transforms_regular L hL hs hst ht
  let I := Ioo (-ε) ε
  have hI : IsOpen I := isOpen_Ioo
  obtain ⟨hPH, hPM⟩ := profiles_regular hε₁
  have hMC (b : ℝ≥0) (hb : b ∈ Icc βs βt) : ContDiffOn ℝ 1 (clockMCirc L b) I :=
    (hslice b hb).2.1.sub (hslice b hb).1
  have hMCder (p : ℝ≥0 × ℝ) (hp : p ∈ Icc βs βt ×ˢ I) :
      deriv (clockMCirc L p.1) p.2 =
        deriv (clockMTransform L p.1) p.2 - deriv (clockHTransform L p.1) p.2 := by
    exact deriv_sub (((hslice p.1 hp.1).2.1.differentiableOn (by norm_num) p.2 hp.2).differentiableAt
      (hI.mem_nhds hp.2)) (((hslice p.1 hp.1).1.differentiableOn (by norm_num) p.2 hp.2).differentiableAt
      (hI.mem_nhds hp.2))
  have hMCjoint : ContinuousOn (fun p : ℝ≥0 × ℝ =>
      (clockMCirc L p.1 p.2, deriv (clockMCirc L p.1) p.2)) (Icc βs βt ×ˢ I) :=
    ((hM.fst.sub hH.fst).prodMk (hM.snd.sub hH.snd)).congr fun p hp =>
      Prod.ext rfl (hMCder p hp)
  obtain ⟨hHi, hHc⟩ := transport_regular hL hs hst ht hI (fun b hb => (hslice b hb).1) hH hPH
  obtain ⟨hMi, hMc⟩ := transport_regular hL hs hst ht hI hMC hMCjoint hPM
  exact ⟨ε, hε, hslice, hH, hM, fun z hz => ⟨hHi z hz, hMi z hz⟩, hHc, hMc⟩

end Z6
