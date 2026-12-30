module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.PivotalPathSwitching
import Z6.Assembly.BoxTruncation
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.SwitchingLemmaAux
import Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.LatticeWeakConvolutionAndPositiveMixture
import Z6.External.WeakLp
import Z6.Bridge.Law

/-!
# Smoothing and the susceptibility parametrization
ana:endpoint-feedback-eq
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1212

abbrev Pt := Fin 6 → ℤ

noncomputable abbrev smooth (L : ℕ) (f : Pt → ℝ) (x : Pt) :=
  ∑' y, interaction L y * f (x - y)

lemma smooth_nn {f : Pt → ℝ} (hf : ∀ x, 0 ≤ f x) (L : ℕ) (x : Pt) :
    0 ≤ smooth L f x :=
  tsum_nonneg fun _ => mul_nonneg (Bridge.interaction_nonneg L _) (hf _)

lemma smooth_fin (L : ℕ) : ∃ E : Finset Pt, ∀ f x,
    smooth L f x = ∑ y ∈ E, interaction L y * f (x - y) := by
  refine ⟨Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ)), fun f x =>
    tsum_eq_sum fun y hy => ?_⟩
  rw [interaction_eq_ite, ite_eq_right (fun h => hy (Finset.mem_Icc.mpr
    ⟨fun i => (abs_le.mp (h.2 i)).1, fun i => (abs_le.mp (h.2 i)).2⟩)), zero_mul]

lemma smooth_mass {L : ℕ} (hL : 1 ≤ L) {f : Pt → ℝ} (hf : HasSum f 1) :
    HasSum (smooth L f) 1 := by
  obtain ⟨E, he⟩ := smooth_fin L
  have hm : ∑ y ∈ E, interaction L y = 1 := by
    simpa [smooth, Auxiliary269.tsum_interaction_eq_one hL] using (he (fun _ => 1) 0).symm
  simp_rw [funext (he f)]
  exact hm ▸ (show HasSum (fun x => ∑ y ∈ E, interaction L y * f (x - y))
    (∑ y ∈ E, interaction L y) from hasSum_sum fun y _ => by
      simpa only [mul_one, Function.comp_apply, Equiv.subRight_apply] using ((Equiv.subRight y).hasSum_iff.mpr hf).mul_left (interaction L y))

lemma sigma_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (h0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (sigmaLaw L b) 1 := by
  have hc : ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb
  have hp := mul_pos (Auxiliary774.flowG_pos' hL b.coe_nonneg hc) (sq_pos_of_pos (chiReal_pos hc))
  obtain ⟨hs, hd⟩ := Auxiliary43.chiReal_deriv_tsum_russo hL h0 hb
    (fun _ ht => twoPoint_deriv_pivotal hL ht)
  have he := (hd.derivWithin (uniqueDiffOn_Ici 0 _ b.2)).symm.trans
    ((Auxiliary774.chi_hasDerivWithin hL b.coe_nonneg hc).derivWithin (uniqueDiffOn_Ici 0 _ b.2))
  have hh := hs.hasSum.div_const (flowG L b * chiReal L b ^ 2)
  rw [he] at hh
  rw [← div_self hp.ne']
  refine hh.congr_fun fun x => ?_
  rw [sigmaLaw, (twoPoint_deriv_pivotal hL hb x).2.derivWithin (uniqueDiffOn_Ici 0 _ b.2)]

lemma sigma_cut {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (h0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (r : ℝ) (v : Pt) :
    let a := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
    let pv := fun ω : Bond → Bool => (b : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 v /
        Real.sqrt ((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal
    let f := fun ω => ENNReal.ofReal (Real.sqrt
      (((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal / zetaReal L b) * pv ω)
    let μ := percolationMeasure L b
    let w := flowB L b / ((b:ℝ) * chiReal L b)
    0 ≤ sigmaLaw L b v ∧ sigmaLaw L b v ≤
      (ENNReal.ofReal w * ∫⁻ ω in {ω | v ∈ clusterOff ∅ ω 0 ∧ pv ω ≤ r}, f ω ∂μ).toReal +
      (ENNReal.ofReal w * ∫⁻ ω in {ω | v ∈ clusterOff ∅ ω 0 ∧ r < pv ω}, f ω ∂μ).toReal := by
  intro a pv f μ w
  have hc : ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb
  have hw : 0 ≤ w := div_nonneg (div_nonneg (Real.sqrt_nonneg _) (flowG_nonneg hc))
    (mul_nonneg b.2 (chiReal_pos hc).le)
  let S := {ω | v ∈ clusterOff ∅ ω 0}
  let A := {ω | v ∈ clusterOff ∅ ω 0 ∧ pv ω ≤ r}
  let B := {ω | v ∈ clusterOff ∅ ω 0 ∧ r < pv ω}
  have ht : (∫⁻ ω in S, f ω ∂μ) < ⊤ ∧
      sigmaOff L b ∅ 0 v = w * (∫⁻ ω in S, f ω ∂μ).toReal :=
    sigmaOff_eq_pivotal_weight_of_inputs (fun _ h _ hp => pivotal_path_switching h hp)
      box_truncation (fun _ h _ hb => subcritical_uniform_integrability h hb) hL h0 hb ∅ 0 v
  have he : sigmaLaw L b v = w * (∫⁻ ω in S, f ω ∂μ).toReal := by
    simpa only [sigmaOff, Auxiliary426.twoPointOff_empty, sigmaLaw] using ht.2
  have hA : (∫⁻ ω in A, f ω ∂μ) < ⊤ :=
    (lintegral_mono_set (show A ⊆ S from fun _ h => h.1) : _ ≤ ∫⁻ ω in S, f ω ∂μ).trans_lt ht.1
  have hB : (∫⁻ ω in B, f ω ∂μ) < ⊤ :=
    (lintegral_mono_set (show B ⊆ S from fun _ h => h.1) : _ ≤ ∫⁻ ω in S, f ω ∂μ).trans_lt ht.1
  have hi : (∫⁻ ω in S, f ω ∂μ) ≤ (∫⁻ ω in A, f ω ∂μ) + ∫⁻ ω in B, f ω ∂μ := by
    have hsub : S ⊆ A ∪ B := fun ω h =>
      (le_or_gt (pv ω) r).imp (fun l => ⟨h,l⟩) (fun l => ⟨h,l⟩)
    exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA.ne, hB.ne⟩) hi
  rw [ENNReal.toReal_add hA.ne hB.ne] at hr
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, ← mul_add]
  exact ⟨mul_nonneg hw ENNReal.toReal_nonneg, mul_le_mul_of_nonneg_left hr hw⟩

lemma sub {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb

lemma earlier {L : ℕ} {a b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hab : a ≤ b) : (a : ℝ≥0∞) < criticalIntensity L :=
  (ENNReal.coe_le_coe.mpr hab).trans_lt hb

lemma chi_strict {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (hab : a < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : chiReal L a < chiReal L b := by
  rw [← exp_flowTime (sub hb), ← exp_flowTime (sub (earlier hb hab.le))]
  exact Real.exp_lt_exp.mpr (Auxiliary774.flowTime_lt_of_lt hL a.2 hab (sub hb))

lemma chi_mono {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : chiReal L a ≤ chiReal L b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (chi_strict hL h hb).le

-- Use an enlarged compact interval to obtain ordinary derivatives at both endpoints.
lemma parametrization {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ B : ℝ → ℝ≥0, B (chiReal L a) = a ∧ B (chiReal L b) = b ∧
      ∀ y ∈ Icc (chiReal L a) (chiReal L b), B y ∈ Icc a b ∧ chiReal L (B y) = y ∧
        HasDerivAt (fun x => (B x : ℝ)) (flowG L (B y) * chiReal L (B y) ^ 2)⁻¹ y := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' := ENNReal.coe_lt_coe.mp hbc
  let I := Icc (0:ℝ) (c:ℝ)
  have hs : ∀ x ∈ I, ENNReal.ofReal x < criticalIntensity L := fun _ hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (sub hc)
  have hcont : ContinuousOn (chiReal L) I := fun x hx =>
    (Auxiliary774.chi_hasDerivWithin hL hx.1 (hs x hx)).continuousWithinAt.mono Icc_subset_Ici_self
  let F := I.domRestrict (chiReal L)
  have hi : Function.Injective F := by
    intro x z he
    have ht : flowTime L x = flowTime L z := congrArg Real.log he
    exact Subtype.ext (le_antisymm (Auxiliary774.le_of_flowTime_le hL (hs x x.2) z.2.1 ht.le)
      (Auxiliary774.le_of_flowTime_le hL (hs z z.2) x.2.1 ht.ge))
  let : Nonempty I := ⟨⟨c, c.2, le_rfl⟩⟩
  let g := Function.invFun F
  let B (y : ℝ) : ℝ≥0 := ⟨g y, (g y).2.1⟩
  have hinv (x : ℝ≥0) (hx : x ≤ c) : B (chiReal L x) = x :=
    NNReal.eq (congrArg (fun z : I => (z:ℝ)) (Function.leftInverse_invFun hi (⟨x, x.2, hx⟩ : I)))
  refine ⟨B, hinv a (hab.trans hbc'.le), hinv b hbc'.le, ?_⟩
  let J := Icc (chiReal L 0) (chiReal L c)
  have hfg : ∀ y ∈ J, F (g y) = y := by
    intro y hy
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc c.2 hcont hy
    exact Function.invFun_eq ⟨⟨x, hx⟩, he⟩
  have hfc : Continuous F := continuousOn_iff_continuous_domRestrict.mp hcont
  have hgc : ContinuousOn g J :=
    (hfc.isClosedEmbedding hi).isInducing.continuousOn_iff.mpr (continuousOn_id.congr hfg)
  intro y hy
  have hn : J ∈ 𝓝 y :=
    Icc_mem_nhds ((chi_strict hL ha (earlier hb hab)).trans_le hy.1)
      (hy.2.trans_lt (chi_strict hL hbc' hc))
  have he : chiReal L (B y) = y := hfg y (mem_of_mem_nhds hn)
  have hsub := hs _ (g y).2
  have hlow : a ≤ B y := by
    refine NNReal.coe_le_coe.mp (Auxiliary774.le_of_flowTime_le hL (sub (earlier hb hab)) (B y).2 ?_)
    rw [flowTime, flowTime, he]
    exact Real.log_le_log (chiReal_pos (sub (earlier hb hab))) hy.1
  have hu : B y ≤ b := by
    refine NNReal.coe_le_coe.mp (Auxiliary774.le_of_flowTime_le hL hsub b.2 ?_)
    rw [flowTime, flowTime, he]
    exact Real.log_le_log (he ▸ chiReal_pos hsub) hy.2
  have hd := (Auxiliary774.chi_hasDerivWithin hL (B y).2 hsub).hasDerivAt
    (Ici_mem_nhds (NNReal.coe_pos.mpr (ha.trans_le hlow)))
  exact ⟨⟨hlow, hu⟩, he, HasDerivAt.of_local_left_inverse
    (show ContinuousAt (fun z => (g z : ℝ)) y from
      continuous_subtype_val.continuousAt.comp (hgc.continuousAt hn)) hd
    (mul_pos (Auxiliary774.flowG_pos' hL (B y).2 hsub) (sq_pos_of_pos (chiReal_pos hsub))).ne'
    (eventually_of_mem hn hfg)⟩

lemma sigma_nn {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (h0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Pt) : 0 ≤ sigmaLaw L b z :=
  (sigma_cut hL h0 hb 0 z).1

noncomputable abbrev F (L : ℕ) (b : ℝ≥0) := smooth L (normalizedTwoPoint L b)
noncomputable abbrev D (L : ℕ) (b : ℝ≥0) := smooth L (sigmaLaw L b)

lemma F_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (F L b) 1 :=
  smooth_mass hL ((tsum_normalizedTwoPoint hb) ▸ (summable_normalizedTwoPoint hb).hasSum)

lemma deriv_smooth {L : ℕ} (hL : 1 ≤ L) {B : ℝ → ℝ≥0} {y : ℝ}
    (h0 : 0 < B y) (hb : (B y : ℝ≥0∞) < criticalIntensity L)
    (hB : HasDerivAt (fun x => (B x : ℝ)) (flowG L (B y) * chiReal L (B y) ^ 2)⁻¹ y)
    (z : Pt) : HasDerivAt (fun v => chiReal L (B v) * F L (B v) z) (D L (B y) z) y := by
  obtain ⟨E, he⟩ := smooth_fin L
  have hd (x : Pt) : HasDerivAt (fun v => (twoPoint L (B v) x).toReal)
      (sigmaLaw L (B y) x) y := by
    have h := (twoPoint_deriv_pivotal hL hb x).2
    rw [sigmaLaw, h.derivWithin (uniqueDiffOn_Ici 0 _ (B y).coe_nonneg), div_eq_mul_inv]
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      (h.hasDerivAt (Ici_mem_nhds (NNReal.coe_pos.mpr h0))).comp y hB
  unfold D
  rw [he]
  have ht := HasDerivAt.fun_sum (u := E) fun x _ => (hd (z-x)).const_mul (interaction L x)
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [hB.continuousAt (eventually_chiReal_pos (sub hb))] with v hv
  change 0 < chiReal L (B v) at hv
  unfold F
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [normalizedTwoPoint, mul_left_comm, mul_div_cancel₀ _ hv.ne']

lemma mixture_data {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {B : ℝ → ℝ≥0}
    (hB : ∀ y ∈ Icc (chiReal L a) (chiReal L b), B y ∈ Icc a b ∧ chiReal L (B y) = y ∧
        HasDerivAt (fun x => (B x : ℝ)) (flowG L (B y) * chiReal L (B y) ^ 2)⁻¹ y) :
    (∀ z, IntervalIntegrable (fun y => D L (B y) z) volume (chiReal L a) (chiReal L b)) ∧
    ∀ y ∈ Icc (chiReal L a) (chiReal L b), ∀ z, F L (B y) z =
      chiReal L a / y * F L (B (chiReal L a)) z +
        y⁻¹ * ∫ v in chiReal L a..y, D L (B v) z := by
  have hle := chi_mono hL hab hb
  let G (z : Pt) (y : ℝ) := chiReal L (B y) * F L (B y) z
  have hd (z : Pt) (y : ℝ) (hy : y ∈ Icc (chiReal L a) (chiReal L b)) :
      HasDerivAt (G z) (D L (B y) z) y :=
    deriv_smooth hL (ha.trans_le (hB y hy).1.1) (earlier hb (hB y hy).1.2) (hB y hy).2.2 z
  have hi (z : Pt) : IntervalIntegrable (fun y => D L (B y) z) volume
      (chiReal L a) (chiReal L b) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((measurable_deriv (G z)).aestronglyMeasurable.congr ?_) 1 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy using (hd z y hy).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have h0 := ha.trans_le (hB y hy).1.1
      have hc := earlier hb (hB y hy).1.2
      have hn := smooth_nn (sigma_nn hL h0 hc) L
      have hm := smooth_mass hL (sigma_mass hL h0 hc)
      rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
      exact (hm.summable.le_tsum z (fun x _ => hn x)).trans_eq hm.tsum_eq
  refine ⟨hi, fun y hy z => ?_⟩
  have hi' := (hi z).mono_set (show uIcc (chiReal L a) y ⊆ uIcc (chiReal L a) (chiReal L b) by
    rw [uIcc_of_le hy.1, uIcc_of_le hle]; exact Icc_subset_Icc le_rfl hy.2)
  have hpos := (chiReal_pos (sub (earlier hb hab))).trans_le hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G z) (fun v hv =>
    hd z v (by rw [uIcc_of_le hy.1] at hv; exact ⟨hv.1, hv.2.trans hy.2⟩)) hi']
  unfold G
  rw [(hB y hy).2.1, (hB _ (left_mem_Icc.mpr hle)).2.1]
  field_simp
  ring

private lemma profile_eq {L : ℕ} {β : ℝ≥0} (hs : 0 < corrLength L β ^ 6)
    (p : ℝ≥0∞) (f : Pt → ℝ) :
    eLpNorm ((corrLength L β ^ 6) • f) p
      (ENNReal.ofReal (corrLength L β ^ 6)⁻¹ • Measure.count) = scaledNorm L β p f := by
  rw [eLpNorm_const_smul, eLpNorm_smul_measure_of_ne_zero (by positivity),
    Real.eNorm_eq_ofReal_abs, abs_of_pos hs, smul_eq_mul, ← mul_assoc, one_div,
    ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hs.le, Real.inv_rpow hs.le, scaledNorm,
    show (6:ℝ) = (↑(6:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast_mul (corrLength_nonneg L β) 6, Real.rpow_sub hs,
    Real.rpow_one, div_eq_mul_inv]

private lemma weak_strong (m : Measure Pt) (f : Pt → ℝ) :
    weakN m (12 / 7) f ≤ eLpNorm f (ENNReal.ofReal (12 / 7)) m := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
    (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
  refine Auxiliary24.weakN_le fun E _ h0 ht => ?_
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (m.restrict E)
    (show (12 / 5 : ℝ).HolderConjugate (12 / 7) by rw [Real.holderConjugate_iff]; norm_num)
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
    (measurable_of_countable (fun x => ‖f x‖ₑ)).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const] at hh
  refine (mul_le_mul' le_rfl hh).trans ?_
  rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0.ne' ht.ne,
    show -(1 - 1 / (12 / 7:ℝ)) + 1 / (12 / 5) = 0 by norm_num,
    ENNReal.rpow_zero, one_mul]
  exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)

lemma weak_split {L : ℕ} {b : ℝ≥0} (hx : 0 < corrLength L b)
    {d f g : Pt → ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ x, 0 ≤ d x)
    (h : ∀ x, d x ≤ c * f x + g x) :
    latticeWeakNorm L b (12/7) d ≤ ENNReal.ofReal c * latticeWeakNorm L b (12/7) f +
      scaledNorm L b (ENNReal.ofReal (12/7)) g := by
  let s := corrLength L b ^ 6
  have hs : 0 < s := by unfold s; positivity
  let m : Measure Pt := ENNReal.ofReal s⁻¹ • Measure.count
  have : SigmaFinite m := Auxiliary426.sigmaFinite_scaled _ ENNReal.ofReal_ne_top
  have hw := weak_lp_normability m (show (1:ℝ) < 12/7 by norm_num)
  have hle : weakN m (12/7) (s • d) ≤ weakN m (12/7) (c • (s • f) + s • g) := by
    refine Auxiliary24.weakN_le fun E hE h0 ht =>
      le_trans (mul_le_mul' le_rfl (lintegral_mono ?_)) (Auxiliary24.le_weakN hE h0 ht)
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg hs.le (hd x))]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (h x) hs.le).trans ?_
    rw [mul_add, mul_left_comm]
    exact le_abs_self _
  refine (hle.trans (hw.2.1 _ _ (measurable_of_countable _) (measurable_of_countable _))).trans ?_
  rw [hw.2.2.1, Real.eNorm_eq_ofReal hc]
  exact add_le_add le_rfl ((weak_strong m _).trans_eq (profile_eq hs _ g))

lemma xi_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (h0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < corrLength L b :=
  Real.sqrt_pos.mpr (by
    have h := flowS_pos hL (NNReal.coe_pos.mpr h0) (sub hb)
    rw [flowS, lt_div_iff₀ (chiReal_pos (sub hb)), zero_mul] at h
    exact h)

lemma ratio {L : ℕ} {a b : ℝ≥0} (ha : (a : ℝ≥0∞) < criticalIntensity L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hx : 0 < corrLength L a)
    (h : flowS L b ≤ flowS L a) :
    corrLength L b / corrLength L a ≤ Real.sqrt (chiReal L b / chiReal L a) := by
  have hχ := chiReal_pos (sub ha)
  have hχ' := chiReal_pos (sub hb)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [div_pow, corrLength_sq, corrLength_sq, Real.sq_sqrt (by positivity)]
  rw [div_le_div_iff₀ (by rw [← corrLength_sq]; positivity) hχ, mul_comm (chiReal L b)]
  exact (div_le_div_iff₀ hχ' hχ).mp h

lemma crude {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < corrLength L b) :
    latticeWeakNorm L b (3/2) (F L b) ≤ ENNReal.ofReal (corrLength L b ^ 2) := by
  have hn := smooth_nn (normalizedTwoPoint_nonneg L b) L
  have hm := F_mass hL hb
  refine Auxiliary221.weakN_le_of hx _ hn fun E hE => ENNReal.ofReal_le_ofReal ?_
  have hn1 : 1 ≤ (E.card : ℝ) := by exact_mod_cast hE.card_pos
  rw [Auxiliary221.scale_eq hx (zero_lt_one.trans_le hn1),
      show (6:ℝ) * (1 - 1 / (3/2)) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  have hn2 : (E.card : ℝ) ^ (-(1 - 1 / (3/2:ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  exact (mul_le_of_le_one_right (by positivity) ((hm.summable.sum_le_tsum E
    (fun i _ => hn i)).trans_eq hm.tsum_eq)).trans (mul_le_of_le_one_right (by positivity) hn2)

/-- The good estimate and the exceptional strong bound give a single uniform
source bound. Here d bounds the coupling at every point of the interval. -/
lemma source_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (cut : ℝ) {A J H d C M R : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 < R)
    (hJ : markedSquareIntegral L b ≤ J) (hd : flowLambda L b ≤ d)
    (hh : 0 ≤ Real.log (1 / flowLambda L b)) (hH : Real.log (1 / flowLambda L b) ≤ H) :
    let a := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
    let pv := fun (v : Pt) (ω : Bond → Bool) => (b : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 v /
      Real.sqrt ((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal
    let f := fun v ω => ENNReal.ofReal (Real.sqrt
      (((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal / zetaReal L b) * pv v ω)
    let μ := percolationMeasure L b
    let w := flowB L b / ((b:ℝ) * chiReal L b)
    let r := cut * Real.log (1 / flowLambda L b)
    let good := fun v => (ENNReal.ofReal w *
      ∫⁻ ω in {ω | v ∈ clusterOff ∅ ω 0 ∧ pv v ω ≤ r}, f v ω ∂μ).toReal
    let bad := fun v => (ENNReal.ofReal w *
      ∫⁻ ω in {ω | v ∈ clusterOff ∅ ω 0 ∧ r < pv v ω}, f v ω ∂μ).toReal
    let Z := fun x => Real.sqrt (F L b x * smooth L (markedKernel L b) x)
    (∀ x, smooth L good x ≤ C * M * Real.log (1 / flowLambda L b) * Z x) →
    latticeWeakNorm L b (12/7) Z ≤ ENNReal.ofReal C * (ENNReal.ofReal A) ^ (1/2 : ℝ) *
      ENNReal.ofReal (markedSquareIntegral L b ^ (1/4 : ℝ)) →
    scaledNorm L b (ENNReal.ofReal (12/7)) (smooth L bad) ≤
      ENNReal.ofReal (R * flowLambda L b ^ (1:ℝ)) * (ENNReal.ofReal A) ^ (5/4 : ℝ) →
    latticeWeakNorm L b (12/7) (D L b) ≤ ENNReal.ofReal
      (C * M * C * H * A ^ (1/2:ℝ) * J ^ (1/4:ℝ) + R * d * A ^ (5/4:ℝ)) := by
  intro a pv f μ w r good bad Z hg hz hbad
  have hσ (v : Pt) : sigmaLaw L b v ≤ good v + bad v := (sigma_cut hL hb0 hb r v).2
  have hp := flowLambda_pos hL (NNReal.coe_pos.mpr hb0) (sub hb)
  have hI : 0 ≤ markedSquareIntegral L b := integral_nonneg fun _ => sq_nonneg _
  have hJ0 := hI.trans hJ
  have hd0 := hp.le.trans hd
  have hH0 := hh.trans hH
  have hdom (x : Pt) : D L b x ≤ C * M * Real.log (1 / flowLambda L b) * Z x +
      smooth L bad x := by
    refine le_trans ?_ (add_le_add (hg x) le_rfl)
    obtain ⟨E, he⟩ := smooth_fin L
    unfold D
    rw [he, he, he, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hσ _) (Bridge.interaction_nonneg L _)
  refine (weak_split (xi_pos hL hb0 hb) (by positivity)
    (smooth_nn (sigma_nn hL hb0 hb) L) hdom).trans
    ((add_le_add (mul_le_mul' le_rfl hz) hbad).trans ?_)
  rw [Real.rpow_one, ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
    ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine add_le_add ?_ (by gcongr)
  calc
    _ ≤ C * M * H * (C * A ^ (1/2:ℝ) * J ^ (1/4:ℝ)) := by gcongr
    _ = _ := by ring

lemma apply_mixture {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C Ce k : ℝ} (hC : 0 < C)
    (hCe : 0 < Ce) (hk : 0 ≤ k)
    (hF : latticeWeakNorm L a (3/2) (F L a) ≤ ENNReal.ofReal Ce)
    (hS : ∀ t ∈ Icc a b, flowS L b ≤ flowS L t)
    (hD : ∀ t ∈ Icc a b, latticeWeakNorm L t (12/7) (D L t) ≤ ENNReal.ofReal k)
    (hmix : ∀ x₀ x : ℝ, 0 < x₀ → x₀ ≤ x →
      ∀ (ξ : ℝ → ℝ) (F H : ℝ → (Fin 6 → ℤ) → ℝ) (K : ℝ≥0∞), K < ⊤ →
        let weak := fun y p (f : (Fin 6 → ℤ) → ℝ) =>
          weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z)
        (∀ y ∈ Set.Icc x₀ x, 0 < ξ y ∧ ξ x / ξ y ≤ 1 * Real.sqrt (x / y)) →
        (∀ y ∈ Set.Icc x₀ x, (∀ z, 0 ≤ F y z ∧ 0 ≤ H y z) ∧
          (∑' z, ENNReal.ofReal (F y z)) = 1 ∧ (∑' z, ENNReal.ofReal (H y z)) = 1 ∧
          weak y (12 / 7) (H y) ≤ K) →
        (∀ z, IntervalIntegrable (fun y => H y z) volume x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
          y⁻¹ * ∫ v in x₀..y, H v z) →
        weak x (3 / 2) (F x) ≤
          ENNReal.ofReal C * weak x₀ (3 / 2) (F x₀) + ENNReal.ofReal C * K ^ (4 / 5 : ℝ)) :
    latticeWeakNorm L b (3/2) (F L b) ≤ ENNReal.ofReal (C * Ce + C * k ^ (4/5:ℝ)) := by
  obtain ⟨B, hBa, hBb, hB⟩ := parametrization hL ha hab hb
  obtain ⟨hi, he⟩ := mixture_data hL ha hab hb hB
  have hm := hmix _ _ (chiReal_pos (sub (earlier hb hab))) (chi_mono hL hab hb)
    (fun y => corrLength L (B y)) (fun y => F L (B y)) (fun y => D L (B y))
    (ENNReal.ofReal k) ENNReal.ofReal_lt_top
  have hl : latticeWeakNorm L (B (chiReal L b)) (3/2) (F L (B (chiReal L b))) ≤
      ENNReal.ofReal C * latticeWeakNorm L (B (chiReal L a)) (3/2) (F L (B (chiReal L a))) +
        ENNReal.ofReal C * ENNReal.ofReal k ^ (4/5 : ℝ) := by
    refine hm ?_ ?_ hi he
    · intro y hy
      have ht := (hB y hy).1
      have hx := xi_pos hL (ha.trans_le ht.1) (earlier hb ht.2)
      refine ⟨hx, ?_⟩
      simpa only [hBb, (hB y hy).2.1, one_mul] using
        (show corrLength L (B (chiReal L b)) / corrLength L (B y) ≤
          Real.sqrt (chiReal L b / chiReal L (B y)) from by
            rw [hBb]; exact ratio (earlier hb ht.2) hb hx (hS _ ht))
    · intro y hy
      have ht := (hB y hy).1
      have hs := earlier hb ht.2
      have h0 := ha.trans_le ht.1
      have hn := smooth_nn (normalizedTwoPoint_nonneg L (B y)) L
      have hn' := smooth_nn (sigma_nn hL h0 hs) L
      have hf := F_mass hL hs
      have hd := smooth_mass hL (sigma_mass hL h0 hs)
      refine ⟨fun z => ⟨hn z, hn' z⟩, ?_, ?_, hD _ ht⟩
      · rw [← ENNReal.ofReal_tsum_of_nonneg hn hf.summable, hf.tsum_eq, ENNReal.ofReal_one]
      · rw [← ENNReal.ofReal_tsum_of_nonneg hn' hd.summable, hd.tsum_eq, ENNReal.ofReal_one]
  rw [hBb, hBa] at hl
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg hk (by norm_num)]
  exact hl.trans (add_le_add (mul_le_mul' le_rfl hF) le_rfl)

/-- Raise the mixture inequality to the power 5/4 before absorbing the
exceptional term. This leaves a factor of A to the power 3/4. -/
lemma absorb {A C Ce G B H J e : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hCe : 0 < Ce)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (he : 0 < e) (heq : 2 * e = (1 / (2 * C)) ^ (5/4:ℝ)) (hsmall : B ≤ e)
    (h : A ≤ C * Ce + C * (G * H * A ^ (1/2:ℝ) * J ^ (1/4:ℝ) +
      B * A ^ (5/4:ℝ)) ^ (4/5:ℝ)) :
    A ^ 3 ≤ ((Ce + 2 * C * Ce)^3 + (G / e)^4) * (1 + H^4 * J) := by
  have hconst : 0 ≤ (Ce + 2 * C * Ce)^3 := by positivity
  have hpow : 0 ≤ (G / e)^4 := by positivity
  by_cases hle : A ≤ 2 * C * Ce
  · exact (pow_le_pow_left₀ hA (hle.trans (le_add_of_nonneg_left hCe.le)) 3).trans
      ((le_add_of_nonneg_right hpow).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))))
  have ha : 0 < A := lt_trans (by positivity) (not_le.mp hle)
  let k := G * H * A ^ (1/2:ℝ) * J ^ (1/4:ℝ) + B * A ^ (5/4:ℝ)
  have hk : 0 ≤ k := by unfold k; positivity
  have haux : 1 / (2 * C) * A ≤ k ^ (4/5:ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    change A ≤ C * Ce + C * k ^ (4/5:ℝ) at h
    linarith only [hle, h]
  have ht := Real.rpow_le_rpow (by positivity) haux (by norm_num : (0:ℝ) ≤ 5/4)
  rw [Real.mul_rpow (by positivity) ha.le, ← heq, ← Real.rpow_mul hk,
    show (4/5:ℝ) * (5/4) = 1 by norm_num, Real.rpow_one] at ht
  have hgood : e * A ^ (5/4:ℝ) ≤ G * H * A ^ (1/2:ℝ) * J ^ (1/4:ℝ) := by
    unfold k at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ A ^ (5/4:ℝ))]
  have hu : A ^ (3/4:ℝ) ≤ (G / e) * H * J ^ (1/4:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < e * A ^ (1/2:ℝ) by positivity)
    rw [mul_assoc e, ← Real.rpow_add ha, show (1/2:ℝ) + 3/4 = 5/4 by norm_num]
    exact hgood.trans_eq (by field_simp)
  have hf := pow_le_pow_left₀ (by positivity) hu 4
  rw [← Real.rpow_mul_natCast ha.le, show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast, mul_pow, mul_pow, ← Real.rpow_mul_natCast hJ,
      show (1/4:ℝ) * ↑(4:ℕ) = 1 by norm_num, Real.rpow_one, mul_assoc] at hf
  exact hf.trans (mul_le_mul (le_add_of_nonneg_left hconst)
    (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity))

/-- Take the supremum only after bounding it by the mass and the largest
admissible lattice scale. The marked energy may be infinite in this step. -/
lemma feedback {L : ℕ} (hL : 1 ≤ L) {b₀ a b : ℝ≥0} (ha : 0 < a) (h₀ : b₀ ≤ a)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C Ce G B H e : ℝ} (hC : 0 < C) (hCe : 0 < Ce) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hH : 0 < H) (he : 0 < e) (heq : 2 * e = (1 / (2 * C)) ^ (5/4:ℝ)) (hsmall : B ≤ e)
    (hS : ∀ t ∈ Icc a b, flowS L t ≤ flowS L a)
    (hearly : ∀ t ∈ Icc b₀ a, latticeWeakNorm L t (3/2) (F L t) ≤ ENNReal.ofReal Ce)
    (hmix : ∀ A J : ℝ, 0 ≤ A → 0 ≤ J →
      (∀ t ∈ Icc a b, latticeWeakNorm L t (3/2) (F L t) ≤ ENNReal.ofReal A) →
      (∀ t ∈ Icc a b, markedSquareIntegral L t ≤ J) →
      ∀ t ∈ Icc a b, latticeWeakNorm L t (3/2) (F L t) ≤ ENNReal.ofReal
        (C * Ce + C * (G * H * A ^ (1/2:ℝ) * J ^ (1/4:ℝ) + B * A ^ (5/4:ℝ)) ^ (4/5:ℝ))) :
    let Past := {t : ℝ≥0 // b₀ ≤ t ∧ t ≤ b}
    let J := 1 + ⨆ t : Past, ENNReal.ofReal (markedSquareIntegral L t.1)
    (⨆ t : Past, latticeWeakNorm L t.1 (3/2) (F L t.1) ^ 3) ≤
      ENNReal.ofReal ((Ce + 2*C*Ce)^3 + (G/e)^4) * (1 + ENNReal.ofReal (H^4) * J) := by
  intro Past J
  let U := (Ce + 2*C*Ce)^3 + (G/e)^4
  have hU : 0 < U := by unfold U; positivity
  by_cases htop : J = ⊤
  · change _ ≤ ENNReal.ofReal U * _
    rw [htop, ENNReal.mul_top (by positivity : ENNReal.ofReal (H^4) ≠ 0), add_top,
      ENNReal.mul_top (by positivity : ENNReal.ofReal U ≠ 0)]
    exact le_top
  have hJ (t : ℝ≥0) (ht : t ∈ Icc a b) : markedSquareIntegral L t ≤ J.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal htop]
    exact le_trans (le_iSup (fun u : Past => ENNReal.ofReal (markedSquareIntegral L u.1))
      ⟨t, h₀.trans ht.1, ht.2⟩) (le_add_self)
  let W (t : ℝ≥0) := latticeWeakNorm L t (3/2) (F L t)
  let S := ⨆ t : Icc a b, W t
  have hs : S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (show S ≤ ENNReal.ofReal (flowS L a * chiReal L b) from iSup_le fun t => ?_)
    have ht := earlier hb t.2.2
    refine (crude hL ht (xi_pos hL (ha.trans_le t.2.1) ht)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [corrLength_sq]
    exact ((div_le_iff₀ (chiReal_pos (sub ht))).mp (hS _ t.2)).trans
      (mul_le_mul_of_nonneg_left (chi_mono hL t.2.2 hb) (flowS_nonneg L _))
  have hA (t : ℝ≥0) (ht : t ∈ Icc a b) : W t ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hs]
    exact le_iSup (fun u : Icc a b => W u) ⟨t, ht⟩
  have hi := hmix _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hA hJ
  have hbound : S.toReal ^ 3 ≤ U * (1 + H ^ 4 * J.toReal) := by
    apply absorb ENNReal.toReal_nonneg hC hCe hG hB hH.le ENNReal.toReal_nonneg he heq hsmall
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_toReal hs]
    exact iSup_le fun t => hi _ t.2
  have hr : ENNReal.ofReal (U * (1 + H ^ 4 * J.toReal)) =
      ENNReal.ofReal U * (1 + ENNReal.ofReal (H ^ 4) * J) := by
    rw [ENNReal.ofReal_mul hU.le, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]
  refine iSup_le fun t => le_trans ?_ hr.le
  rcases le_total t.1 a with hl | hl
  · refine (pow_le_pow_left' (hearly _ ⟨t.2.1,hl⟩) 3).trans ?_
    rw [← ENNReal.ofReal_pow hCe.le]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_mul_of_one_le_right hU.le
      (le_add_of_nonneg_right (by positivity))))
    exact (pow_le_pow_left₀ hCe.le (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C*Ce))
      3).trans (le_add_of_nonneg_right (by positivity))
  · refine (pow_le_pow_left' (hA _ ⟨hl,t.2.2⟩) 3).trans ?_
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hbound

end Auxiliary1212
end Z6
