module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedRangeSmallness
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.SwitchingLemma
import Z6.Foundations.Brackets
import Z6.Foundations.CovarianceSign
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Label and clock measures for the decorated cycle -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6.Auxiliary663

theorem scales (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc1 : c₀ ≤ 1) :
    ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧
        1 ≤ clockScale L β ∧ (clockScale L β)⁻¹ ≤ D * flowLambda L β := by
  obtain ⟨D, hD, N, hN⟩ := stopped_range_smallness_of_inputs
    stopped_growth_lower_bound stopped_reciprocal_coupling
    (stopped_history_availability_of_inputs stopped_reciprocal_coupling stopped_growth_lower_bound
      (fun _ hL => Auxiliary2967.chi_bijection_from_mean hL fun _ hb =>
        (attachment_normalization hL hb).2.2.2.1))
    (@switching_lemma_of_inputs (@twoPoint_deriv_pivotal))
    1 one_pos δ M c₀ K K' hc hc1
  obtain ⟨R, hR⟩ := Auxiliary269.exists_entryJ_small hc (lt_min one_pos (inv_pos.mpr hD))
  refine ⟨D, hD, max N (max R 1), ?_⟩
  intro L hL T H β hb hs ht
  have h1 : 1 ≤ L := by omega
  obtain ⟨hb2, hl⟩ := Auxiliary269.lambda_le_of_stopped h1 H hb hs ht
  have hsmall := hl.trans (hR L (by omega) h1)
  have hb0 : 0 < (β : ℝ) := by linarith
  have hn := Auxiliary710.clockScale_pos h1 (NNReal.coe_pos.mp hb0) hb
  have hinv := hN L (by omega) T H β hb (by linarith [Auxiliary269.one_le_entryS0 h1]) ht
  rw [Real.rpow_one] at hinv
  have hG : 0 ≤ flowG L β := flowG_nonneg (by simpa using hb)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have he : (clockScale L β)⁻¹ ≤ D * flowLambda L β :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹)).trans hinv
  refine ⟨flowLambda_pos h1 hb0 (by simpa using hb), hsmall.trans (min_le_left _ _), ?_, he⟩
  apply (inv_le_one₀ hn).mp
  exact he.trans ((mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) hD.le).trans_eq
    (mul_inv_cancel₀ hD.ne'))

private theorem sum_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ι κ ρ : Type} [Countable ι] [Countable κ] [Countable ρ]
    (P : Measure Ω) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (Y : ι → κ → ρ → Ω → X) (hY : ∀ i j k, Measurable (Y i j k))
    (w : ι → κ → ρ → ℝ≥0∞) (c : ι → ℝ≥0∞) :
    ∃ μ : Measure X, ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μ = ∫⁻ ω, ∑' i, if ω ∈ E i then
        (∑' j, ∑' k, w i j k * f (Y i j k ω)) / c i else 0 ∂P := by
  refine ⟨Measure.sum (fun i => (c i)⁻¹ • Measure.sum (fun j => Measure.sum (fun k =>
    w i j k • (P.restrict (E i)).map (Y i j k)))), fun f hf => ?_⟩
  have hm (i j k) : Measurable fun ω => w i j k * f (Y i j k ω) :=
    measurable_const.mul (hf.comp (hY i j k))
  have hj (i j) : Measurable fun ω => ∑' k, w i j k * f (Y i j k ω) :=
    Measurable.tsum (hm i j)
  have hm' (i) : Measurable fun ω => ∑' j, ∑' k, w i j k * f (Y i j k ω) :=
    Measurable.tsum (hj i)
  rw [lintegral_sum_measure, lintegral_tsum]
  · refine tsum_congr fun i => ?_
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    trans ∫⁻ ω in E i, (∑' j, ∑' k, w i j k * f (Y i j k ω)) / c i ∂P
    · simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ (hm' i), lintegral_sum_measure, lintegral_tsum
        (fun j => (hj i j).aemeasurable)]
      congr 1
      refine tsum_congr fun j => ?_
      rw [lintegral_sum_measure, lintegral_tsum (fun k => (hm i j k).aemeasurable)]
      refine tsum_congr fun k => ?_
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (hY i j k),
        lintegral_const_mul _ (show Measurable (fun ω => f (Y i j k ω)) from hf.comp (hY i j k))]
    · rw [← lintegral_indicator (hE i)]
      rfl
  · intro i
    exact (((hm' i).div_const (c i)).indicator (hE i)).aemeasurable

private abbrev Sample (g : ContactGraph) := Option (Fin g.n) → Bond → Bool
private abbrev Shapes (g : ContactGraph) := Fin g.n → Finset Site
private abbrev Contacts (g : ContactGraph) := Fin g.m → Site × Site
private abbrev Marks {g : ContactGraph} (a : Fin g.n → ℕ) := (i : Fin g.n) → Fin (a i) → Site

private theorem exposure_law {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ)
    (law : Sample g → Shapes g → Prop)
    (η : Sample g → Shapes g → Fin g.n → Bond → Bool)
    (hlaw : ∀ A, MeasurableSet {ω | law ω A})
    {X : Type*} [MeasurableSpace X]
    (Y : (Fin g.n → Bond → Bool) → Contacts g → Marks (g := g) a → X)
    (hY : ∀ A ℓ v, Measurable fun ω => Y (η ω A) ℓ v)
    (hfin : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      let m := exposureSum L β g r law η a (fun ξ _ ℓ v => ENNReal.ofReal (f (Y ξ ℓ v)))
      (∫ x, f x ∂μ) = m.toReal / exposureUnit L β g a ∧
        (m < ⊤ → ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (m.toReal / exposureUnit L β g a)) := by
  let P := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  let E : Shapes g → Set (Sample g) := fun A => {ω | law ω A ∧ (0 : Site) ∈ A r}
  have hE (A) : MeasurableSet (E A) := (hlaw A).inter (MeasurableSet.const _)
  obtain ⟨μ, hμ⟩ := sum_law P E hE (fun A ℓ v ω => Y (η ω A) ℓ v) hY
    (fun A ℓ v => (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0))
    (fun A => ((A r).card : ℝ≥0∞))
  have he (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, f x ∂μ = exposureSum L β g r law η a (fun ξ _ ℓ v => f (Y ξ ℓ v)) := by
    rw [hμ f hf]
    apply lintegral_congr
    intro ω
    apply tsum_congr
    intro A
    by_cases h : law ω A ∧ (0 : Site) ∈ A r <;> simp only [E, Set.mem_ofPred_eq, h,
      ite_false, labelledWeight]
  have hm : μ Set.univ < ⊤ := by
    have h := he (fun _ => 1) measurable_const
    rw [lintegral_one] at h
    exact h.trans_lt hfin
  refine ⟨ENNReal.ofReal (exposureUnit L β g a)⁻¹ • μ, ?_, ?_⟩
  · exact ⟨by rw [smul_apply, smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm⟩
  · intro f hf hp m
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp) hf.aestronglyMeasurable,
      lintegral_smul_measure, smul_eq_mul, he _ hf.ennreal_ofReal]
    change (ENNReal.ofReal (exposureUnit L β g a)⁻¹ * m).toReal = _ ∧ _
    have hu := inv_nonneg.mpr (Auxiliary164.exposureUnit_nonneg hb g a)
    constructor
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu, div_eq_mul_inv, mul_comm]
    · intro h
      rw [div_eq_mul_inv, mul_comm m.toReal, ENNReal.ofReal_mul hu, ENNReal.ofReal_toReal h.ne]

private theorem cluster_event (A : Finset Site) :
    MeasurableSet {ω | (A : Set Site) ∈ clusters ω} := by
  change MeasurableSet {ω | ∃ x, cluster ω x = (A : Set Site)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private theorem genuine_event {g : ContactGraph} (A : Shapes g) :
    MeasurableSet {ω : Sample g | (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧
      Function.Injective A} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter _ (MeasurableSet.const _)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (cluster_event _).preimage (measurable_pi_apply none)

private theorem alternating_event {g : ContactGraph} (A : Shapes g) :
    MeasurableSet {ω : Sample g |
      (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const _).imp
      ((cluster_event _).preimage (measurable_pi_apply (some i)))
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const _).imp
      ((Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i)))

private theorem exp_gap {x y : ℝ} (hx : x ≤ 0) :
    Real.exp x - Real.exp y ≤ |x - y| := by
  have h := Real.add_one_le_exp (y - x)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos x)] at h
  calc
    _ ≤ Real.exp x * (x - y) := by linarith
    _ ≤ Real.exp x * |x - y| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr hx)

private theorem clock_coefficient {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Set.Icc 0 (1 / 2)) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ, Real.exp (-a * scaledClock n m) = clockTest n z m := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hz0 : 0 ≤ z / n := div_nonneg hz.1 hn0.le
  have hz1 : z / n ≤ 1 / 2 := (div_le_iff₀ hn0).mpr (by linarith [hz.2])
  have hb : 0 < 1 - z / n := by linarith
  refine ⟨n * Real.log (1 - z / n)⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [Real.log_inv]
    exact mul_nonneg hn0.le (neg_nonneg.mpr (Real.log_nonpos hb.le (by linarith)))
  · apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hb)) hn0.le).trans
    rw [mul_sub, mul_one, sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀ hb]
    have hcancel : n * (z / n) = z := mul_div_cancel₀ z hn0.ne'
    nlinarith [hz.2]
  · intro m
    rw [Real.log_inv, scaledClock, clockTest, RCLike.ofReal_real_eq_id, id_eq,
      show -(n * -Real.log (1 - z / n)) * (m / n) = m * Real.log (1 - z / n) by
        field_simp, Real.exp_nat_mul, Real.exp_log hb]

private noncomputable def scale {d : ℕ} (n : ℝ) (v : Fin d → ℕ) (i : Fin d) : ℝ≥0 :=
  (scaledClock n (v i)).toNNReal

private theorem coe_scale {d : ℕ} {n : ℝ} (hn : 0 < n) (v : Fin d → ℕ) (i : Fin d) :
    (scale n v i : ℝ) = scaledClock n (v i) :=
  Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hn.le)

private theorem scale_mono {d : ℕ} {n : ℝ} (hn : 0 < n) :
    Monotone (scale (d := d) n) := by
  intro v w h i
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i)) hn.le)

private theorem geometric {d : ℕ} {n : ℝ} (hn : 1 ≤ n) (z : Fin d → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc 0 (1 / 2)) :
    ∃ H : (Fin d → ℝ≥0) → ℝ, Measurable H ∧ (∀ s, 0 ≤ H s) ∧ (∀ s, |H s| ≤ 1) ∧
      (∀ s t, |H s - H t| ≤ ∑ i, |(s i : ℝ) - t i|) ∧
      ∀ v : Fin d → ℕ, H (scale n v) = ∏ i, clockTest n (z i) (v i) := by
  choose a ha he using fun i => clock_coefficient hn (hz i)
  let F (s : Fin d → ℝ≥0) := ∑ i, -a i * (s i : ℝ)
  have hF (s) : F s ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha i).1) (s i).coe_nonneg
  refine ⟨fun s => Real.exp (F s), ?_, fun _ => (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · unfold F
    fun_prop
  · intro s
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (hF s)
  · intro s t
    have h : |Real.exp (F s) - Real.exp (F t)| ≤ |F s - F t| := by
      refine abs_sub_le_iff.mpr ⟨exp_gap (hF s), ?_⟩
      rw [abs_sub_comm (F s)]
      exact exp_gap (hF t)
    apply h.trans
    unfold F
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (ha i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha i).2
  · intro v
    dsimp only [F]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [coe_scale (one_pos.trans_le hn), he i]

universe u

private abbrev Labels (g : ContactGraph) (a : Fin g.n → ℕ) :=
  ULift.{u} (Contacts g × Marks (g := g) a)

private theorem represent {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ)
    (law : Sample g → Shapes g → Prop)
    (η : Sample g → Shapes g → Fin g.n → Bond → Bool)
    (hlaw : ∀ A, MeasurableSet {ω | law ω A})
    (hη : ∀ A i, Measurable fun ω => η ω A i)
    {d : ℕ} {n : ℝ} (hn : 0 < n)
    (N : (Fin g.n → Bond → Bool) → Contacts g → Fin d → ℕ)
    (hN : ∀ ℓ, Measurable fun ξ => N ξ ℓ)
    (hfin : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤) :
    let raw := exposureSum L β g r law η a
    let eval := fun F => (raw F).toReal / exposureUnit L β g a
    ∃ μ : Measure (Labels.{u} g a × (Fin d → ℝ≥0)), IsFiniteMeasure μ ∧
      μ.real Set.univ = eval (fun _ _ _ _ => 1) ∧
      (∀ (b : Labels.{u} g a → ℝ) (H : (Fin d → ℝ≥0) → ℝ),
        Measurable b → Measurable H → (∀ x, 0 ≤ b x) → (∀ x, 0 ≤ H x) →
        (∫ p, b p.1 * H p.2 ∂μ) = eval (fun ξ _ ℓ v =>
          ENNReal.ofReal (b ⟨(ℓ, v)⟩) * ENNReal.ofReal (H (scale n (N ξ ℓ))))) ∧
      (∀ i : Fin d, let F : LabelledTest g a := fun ξ _ ℓ _ =>
          1 * ENNReal.ofReal (scaledClock n (N ξ ℓ i) ^ 2)
        raw F < ⊤ → (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) = ENNReal.ofReal (eval F)) := by
  intro raw eval
  let Y :
    (Fin g.n → Bond → Bool) → Contacts g → Marks (g := g) a → Labels.{u} g a × (Fin d → ℝ≥0) :=
    fun ξ ℓ v => (ULift.up (ℓ, v), scale n (N ξ ℓ))
  have hY (A ℓ v) : Measurable fun ω => Y (η ω A) ℓ v :=
    measurable_const.prodMk ((measurable_of_countable (scale n)).comp
      ((hN ℓ).comp (Measurable.of_eval (hη A))))
  obtain ⟨μ, hμ, hu⟩ := exposure_law hb r a law η hlaw Y hY hfin
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · have h := (hu (fun _ => 1) measurable_const (fun _ => zero_le_one)).1
    simpa only [integral_const, smul_eq_mul, mul_one, ENNReal.ofReal_one] using h
  · intro b H hbm hHm hb0 hH0
    have h := (hu (fun p => b p.1 * H p.2) ((hbm.comp measurable_fst).mul
      (hHm.comp measurable_snd)) (fun p => mul_nonneg (hb0 _) (hH0 _))).1
    simpa only [ENNReal.ofReal_mul (hb0 _)] using h
  · intro i F hf
    have h := (hu (fun p => (p.2 i : ℝ) ^ 2) (by fun_prop) (fun p => sq_nonneg _)).2
    simp only [Y, coe_scale hn] at h
    simp only [F, one_mul] at hf ⊢
    exact h hf

/-- Apply the measure transfer bound to one cycle with fixed clock positions.
The moment finiteness hypotheses refer to the unnormalized sums. -/
theorem transfer {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ)
    {d : ℕ} {n : ℝ} (hn : 1 ≤ n)
    (N : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → Fin d → ℕ)
    (hN : ∀ ℓ, Measurable fun ξ => N ξ ℓ)
    (π : Measure (Fin d → ℝ≥0)) {C₀ C ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : ∀ (Ω : Type u) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin d → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin d → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin d → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin d,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin d, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ (b : Ω → ℝ) (h : (Fin d → ℝ≥0) → ℝ),
        Measurable b → Measurable h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, |h s| ≤ 1) →
        (∀ s t, |h s - h t| ≤ ∑ i, |(s i : ℝ) - t i|) →
        |(∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν)| ≤ C * ε ^ (1 / 16 : ℝ)) :
    let rawG := exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a
    let rawA := exposureSum L β g r
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) a
    let G := exposureG L β g r a
    let A := exposureIe L β g r a
    let one : LabelledTest g a := fun _ _ _ _ => 1
    let readTest := fun (b : (Fin g.m → Site × Site) →
        ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
      (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
    rawG one < ⊤ → rawA one < ⊤ →
    (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3) ∂π) ≤ ENNReal.ofReal C₀ →
    |G one - A one| ≤ C₀ * ε →
    (∀ h : (Fin d → ℕ) → ℝ≥0∞, Antitone h → (∀ v, h v ≤ 1) →
      ∀ b, (∀ ℓ v, b ℓ v ≤ 1) → G (readTest b h) ≤ A (readTest b h) + C₀ * ε) →
    (∀ i : Fin d,
      let F := readTest (fun _ _ => 1)
        (fun v => ENNReal.ofReal (scaledClock n (v i) ^ 2))
      Integrable (fun v => (v i : ℝ) ^ 2) π ∧ rawG F < ⊤ ∧
        G F ≤ (∫ v, (v i : ℝ) ^ 2 ∂π) + C₀ * ε) →
    (∀ i : Fin d, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ t : ℝ, t = 0 ∨ t = a' ∨ t = 2 * a' →
      |A (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (Real.exp (-t * scaledClock n (v i))))) -
        (∫ s, Real.exp (-t * s i) ∂π)| ≤ C₀ * ε / a' ^ 4) →
    ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
    ∀ b, (∀ ℓ v, b ℓ v ≤ 1) →
      let F := readTest b (fun v => ENNReal.ofReal (∏ i, clockTest n (z i) (v i)))
      |G F - A F| ≤ C * ε ^ (1 / 16 : ℝ) := by
  intro rawG rawA G A one readTest hmG hmA hπ hm hd hs he z hz b hb1 F
  have hn0 := one_pos.trans_le hn
  obtain ⟨μ, hμ, mμ, tμ, sμ⟩ := represent.{u} hb r a _
    (fun ω _ _ => ω none) (genuine_event (g := g)) (fun _ _ => measurable_pi_apply none)
    hn0 N hN hmG
  obtain ⟨ν, hν, mν, tν, -⟩ := represent.{u} hb r a _
    (fun ω B i => if g.odd i then closeAt (g.evenNeighbourUnion B i) (ω (some i))
      else ω (some i)) (alternating_event (g := g)) (by
        intro B i
        by_cases hi : g.odd i = true
        · simp only [hi, ite_true]
          exact (measurable_closeAt _).comp (measurable_pi_apply _)
        · simp only [hi]
          exact measurable_pi_apply _) hn0 N hN hmA
  obtain ⟨H, hH, hH0, hH1, hLip, hprod⟩ := geometric hn z hz
  let B : Labels.{u} g a → ℝ := fun x => (b x.down.1 x.down.2).toReal
  have hB (x) : B x ∈ Set.Icc 0 1 := ⟨ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb1 x.down.1 x.down.2)⟩
  have hBm : Measurable B :=
    (measurable_of_countable (fun x : Contacts g × Marks (g := g) a =>
      (b x.1 x.2).toReal)).comp measurable_down
  have hB0 (x) := (hB x).1
  have htest : (fun ξ _ ℓ v => ENNReal.ofReal (B ⟨(ℓ, v)⟩) *
      ENNReal.ofReal (H (scale n (N ξ ℓ))) : LabelledTest g a) = F := by
    funext ξ D ℓ v
    dsimp only [F, readTest, B]
    rw [ENNReal.ofReal_toReal ((hb1 ℓ v).trans_lt ENNReal.one_lt_top).ne, hprod]
  have hG : (∫ p, B p.1 * H p.2 ∂μ) = G F := by
    rw [tμ B H hBm hH hB0 hH0, htest]
    rfl
  have hA : (∫ p, B p.1 * H p.2 ∂ν) = A F := by
    rw [tν B H hBm hH hB0 hH0, htest]
    rfl
  rw [← hG, ← hA]
  refine ht _ μ ν π ε hε hε1 hπ ?_ ?_ ?_ ?_ B H hBm hH hB hH1 hLip
  · rw [mμ, mν]
    exact hm
  · intro b' h' hbm hhm ha hb' hh'
    rw [tμ b' h' hbm hhm (fun x => (hb' x).1) (fun x => (hh' x).1),
      tν b' h' hbm hhm (fun x => (hb' x).1) (fun x => (hh' x).1)]
    apply sub_le_iff_le_add'.mpr
    exact hd (fun v => ENNReal.ofReal (h' (scale n v)))
      (fun _ _ h => ENNReal.ofReal_le_ofReal (ha (scale_mono hn0 h)))
      (fun v => ENNReal.ofReal_le_one.mpr (hh' _).2)
      (fun ℓ v => ENNReal.ofReal (b' ⟨(ℓ, v)⟩))
      (fun _ _ => ENNReal.ofReal_le_one.mpr (hb' _).2)
  · intro i
    obtain ⟨hint, hf, hle⟩ := hs i
    rw [sμ i hf, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun v => sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
  · intro i a' ha' t ht'
    have h := tν (fun _ => 1) (fun s => Real.exp (-t * s i)) measurable_const
      (by fun_prop) (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
    simp only [one_mul, ENNReal.ofReal_one, coe_scale hn0] at h
    rw [h]
    simpa only [readTest, one_mul, A, exposureIe] using he i a' ha' t ht'

/-- A common error parameter for the mass, square and Laplace transform comparisons. -/
theorem errors {l n x y z D U V W : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hinv : n⁻¹ ≤ D * l) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let e := l ^ min x (min y (min z 1))
    let B := U + V + (W + W * D)
    U * l ^ x ≤ B * e ∧ V * l ^ y ≤ B * e ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 4), W * l ^ z / t ^ 2 + W / n ≤ B * e / t ^ 4 := by
  intro e B
  have he : 0 < e := Real.rpow_pos_of_pos hl _
  have hx : l ^ x ≤ e := Real.rpow_le_rpow_of_exponent_ge hl hl1 (min_le_left _ _)
  have hy : l ^ y ≤ e :=
    Real.rpow_le_rpow_of_exponent_ge hl hl1 ((min_le_right _ _).trans (min_le_left _ _))
  have h : min x (min y (min z 1)) ≤ min z 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hz : l ^ z ≤ e := Real.rpow_le_rpow_of_exponent_ge hl hl1 (h.trans (min_le_left _ _))
  have hle : l ≤ e := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hl hl1 (h.trans (min_le_right _ _))
  have hWD := mul_pos hW hD
  have hu : U ≤ B := by dsimp [B]; linarith
  have hv : V ≤ B := by dsimp [B]; linarith
  refine ⟨mul_le_mul hu hx (by positivity) (hU.le.trans hu),
    mul_le_mul hv hy (by positivity) (hV.le.trans hv), ?_⟩
  intro t ht
  have ht0 := ht.1
  have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by decide)
  have ht4' : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hWn : W / n ≤ W * D * e := by
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hinv.trans (mul_le_mul_of_nonneg_left hle hD.le)) hW.le
  calc
    _ ≤ W * e / t ^ 4 + W * D * e / t ^ 4 := add_le_add
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz hW.le) (by positivity) ht4)
      (hWn.trans ((le_div_iff₀ (by positivity : 0 < t ^ 4)).mpr
        (mul_le_of_le_one_right (by positivity) ht4')))
    _ ≤ _ := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) he.le) (by positivity)

theorem read_measurable {g : ContactGraph} {d : ℕ}
    (pos : Fin d → Fin g.n) (u v : Fin d → Site) :
    Measurable (fun ξ : Fin g.n → Bond → Bool =>
      fun i => pivotalDist (ξ (pos i)) (u i) (v i)) :=
  Measurable.of_eval fun i =>
    (Auxiliary107.pivotalDist_measurable (u i) (v i)).comp (measurable_pi_apply (pos i))

end Z6.Auxiliary663
