module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.ThreeMarkProductProfileAux
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZero
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight

/-!
# The three-mark pendant quotient on a backwards interval

The continuation input bounds the two rates. The pendant equation controls variation with fixed
torus frequencies. Uniform continuity at zero then applies to the rescaled tuple at the earlier
endpoint.
-/

public section

namespace Z6
section Helpers
open MeasureTheory ProbabilityTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Classical
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Auxiliary2956

private theorem mark_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L b) {R : ℝ} (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (hw : ∀ i, ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ R ∧
      h i = F19.rescaledTorusFrequency (corrLength L b) w) :
    ‖markedTransform L b h hh‖ ≤ 1 := by
  have hc : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  refine le_trans ?_ (volumeBiasedReal_normalizedVolume hb).le
  rw [markedTransform, volumeBiasedComplex, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hc.le, volumeBiasedReal]
  apply div_le_div_of_nonneg_right _ hc.le
  apply norm_integral_le_of_norm_le
  · convert (Auxiliary853.integrable_encard_sq hb).div_const (zetaReal L b) using 1
    funext ω
    rw [normalizedVolume]
    ring
  · refine Eventually.of_forall fun ω => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (Auxiliary853.three_test_norm_le hb hξ h hw _) ENNReal.toReal_nonneg

private theorem chart {ξ : ℝ} (hξ : 0 < ξ) (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ ξ) :
    torusFreqNorm (F19.rescaledTorusFrequency ξ w) * ξ = ‖w‖ := by
  let d := 2 * Real.pi * ξ
  have hd : 0 < d := by unfold d; positivity
  have hc (i : Fin 6) : ‖F19.rescaledTorusFrequency ξ w i‖ = |w i / d| := by
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    rw [abs_one, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hi : |w i| ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w i
    exact (hi.trans hw).trans (by unfold d; nlinarith [Real.pi_gt_three])
  have he : Real.sqrt (∑ i, ‖F19.rescaledTorusFrequency ξ w i‖ ^ 2) =
      ‖d⁻¹ • w‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [hc, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, div_eq_inv_mul]
  rw [torusFreqNorm, he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ d⁻¹)]
  unfold d
  field_simp

private theorem exp_gap {x y : ℝ} (hx : x ≤ 0) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ x - y := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at he
  nlinarith [Real.exp_le_one_iff.mpr hx]

private theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Auxiliary603.flowTime_mono hab (by simpa using hb)

private theorem subcrit {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : (a : ℝ≥0∞) < criticalIntensity L :=
  (ENNReal.coe_le_coe.mpr hab).trans_lt hb

private theorem earlier {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {H : ℝ} (hH : 0 ≤ H)
    (ht : 2 ≤ flowTime L b - H) :
    ∃ a : ℝ≥0, a ≤ b ∧ flowTime L a = flowTime L b - H := by
  have hl : Real.log 2 < flowTime L b - H := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨-, a, ha, he⟩ := Auxiliary603.exists_start hL (β := b) (by simpa using hb) hl
    (sub_le_self _ hH)
  exact ⟨⟨a, by linarith [ha.1]⟩, ha.2, he⟩

private def Small (L : ℕ) (d T : ℝ) : Prop :=
  ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → T ≤ flowTime L b →
    0 < flowG L b ∧ |uRate L b| ≤ d ∧ |vRate L b| ≤ d

private theorem log_scale {L : ℕ} (hL : 1 ≤ L) {d T : ℝ} (hs : Small L d T)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ha : max 2 T ≤ flowTime L a) :
    |Real.log (flowS L b) - Real.log (flowS L a)| ≤ d * (flowTime L b - flowTime L a) := by
  let F : ℝ → ℂ := fun x => Real.log (flowS L x)
  suffices ‖F b - F a‖ ≤ d * (flowTime L b - flowTime L a) by
    simpa only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using this
  apply Auxiliary1203.variation hab hb
  intro y hy
  have hyc := subcrit hy.2 hb
  have hyr : ENNReal.ofReal (y : ℝ) < criticalIntensity L := by simpa using hyc
  have hty := ha.trans (time_mono hy.1 hyc)
  obtain ⟨hg, hu, -⟩ := hs y hyc (le_trans (le_max_right _ _) hty)
  have hy0 : 0 < (y : ℝ) := by
    by_contra! hn
    have he := Real.log_le_log (chiReal_pos hyr) (Auxiliary603.chiReal_le_two hL (by linarith))
    have ht2 : 2 ≤ flowTime L y := (le_max_left _ _).trans hty
    unfold flowTime at ht2
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd := ((Auxiliary645.differentiableAt_flowS hy0 hyr).log
    (flowS_pos hL hy0 hyr).ne').differentiableWithinAt (s := Set.Ici 0)
  have hv : 0 < derivWithin (flowTime L) (Set.Ici 0) y := by
    rw [derivWithin_flowTime hy0.le hyr]
    exact mul_pos hg (chiReal_pos hyr)
  refine ⟨hg, (uRate L y : ℂ), ?_, by simpa using hu⟩
  rw [← Complex.ofReal_mul, uRate, timeDeriv, mul_div_cancel₀ _ hv.ne']
  exact hd.hasDerivWithinAt.ofReal_comp

private theorem log_identity {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hx : 0 < corrLength L b) :
    Real.log (flowS L b) = 2 * Real.log (corrLength L b) - flowTime L b := by
  have hc : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [flowS, ← corrLength_sq, Real.log_div (by positivity) hc.ne', Real.log_pow, flowTime]
  norm_num

private theorem ratio {L : ℕ} (hL : 1 ≤ L) {d T : ℝ} (hs : Small L d T) (hd : d ≤ 1)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ha : max 2 T ≤ flowTime L a) :
    corrLength L a / corrLength L b ≤ 1 ∧
    |corrLength L a / corrLength L b - Real.exp (-(flowTime L b - flowTime L a) / 2)| ≤
      d * (flowTime L b - flowTime L a) := by
  have ht := time_mono hab hb
  have ha' : 2 ≤ flowTime L a := (le_max_left _ _).trans ha
  have xa := Auxiliary853.corrLength_pos_of_flowTime hL (subcrit hab hb) (by linarith)
  have xb := Auxiliary853.corrLength_pos_of_flowTime hL hb (by linarith)
  have h := log_scale hL hs hab hb ha
  rw [log_identity hb xb, log_identity (subcrit hab hb) xa, abs_le] at h
  let x := Real.log (corrLength L a) - Real.log (corrLength L b)
  let y := -(flowTime L b - flowTime L a) / 2
  have hx : x ≤ 0 := by
    unfold x
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht) hd]
  have hy : y ≤ 0 := by unfold y; linarith
  rw [show corrLength L a / corrLength L b = Real.exp x by
    unfold x; rw [Real.exp_sub, Real.exp_log xa, Real.exp_log xb]]
  refine ⟨Real.exp_le_one_iff.mpr hx, ?_⟩
  change |Real.exp x - Real.exp y| ≤ _
  have he : |Real.exp x - Real.exp y| ≤ |x - y| := by
    rcases le_total y x with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact exp_gap hx hle
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact exp_gap hy hle
  apply he.trans
  unfold x y
  rw [abs_le]
  constructor <;> linarith

private def Rates (L : ℕ) : Prop := ∀ d > (0 : ℝ), ∃ T : ℝ, Small L d T

private theorem tolerance {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d * H < ε := by
  have hp : 0 < H + 1 := by linarith
  refine ⟨min 1 (ε / (H + 1)), by positivity, min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ hp).mp (min_le_right 1 (ε / (H + 1)))
  linarith [show 0 < min 1 (ε / (H + 1)) by positivity]

private theorem shrink {L : ℕ} (hL : 1 ≤ L) (hr : Rates L) {R ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ H ≥ (0 : ℝ), ∃ T : ℝ, 2 ≤ T ∧ ∀ a b : ℝ≥0, a ≤ b →
      (b : ℝ≥0∞) < criticalIntensity L → T ≤ flowTime L a →
      flowTime L a = flowTime L b - H → corrLength L a / corrLength L b * R ≤ ρ := by
  obtain ⟨r, hr0, -, hrR⟩ := tolerance hρ hR
  let H := 2 * (2 / r)
  have hH : 0 ≤ H := by unfold H; positivity
  have he : Real.exp (-H / 2) ≤ r / 2 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    have h := Real.add_one_le_exp (H / 2)
    unfold H at *
    linarith
  obtain ⟨d, hd, hd1, hdH⟩ := tolerance (half_pos hr0) hH
  obtain ⟨T, hs⟩ := hr d hd
  refine ⟨H, hH, max 2 T, le_max_left _ _, fun a b hab hb ha heq => ?_⟩
  have h := (ratio hL hs hd1 hab hb ha).2
  rw [show flowTime L b - flowTime L a = H by linarith, abs_le] at h
  exact (mul_le_mul_of_nonneg_right (by linarith : corrLength L a / corrLength L b ≤ r)
    hR).trans hrR.le

private theorem large_scale {L : ℕ} (hL : 1 ≤ L) (hr : Rates L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      T ≤ flowTime L b → R ≤ corrLength L b := by
  obtain ⟨H, hH, T, hT, hs⟩ := shrink hL hr hR (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨T + H, fun b hb ht => ?_⟩
  obtain ⟨a, hab, he⟩ := earlier hL hb hH (by linarith)
  have hc : 2 ≤ chiReal L a := by
    rw [← exp_flowTime (by simpa using subcrit hab hb : ENNReal.ofReal (a : ℝ) < criticalIntensity L)]
    linarith [Real.add_one_le_exp (flowTime L a)]
  have hx := Auxiliary789.corrLength_ge_half (subcrit hab hb) hc
  have hu := hs a b hab hb (by linarith) he
  have xb := Auxiliary853.corrLength_pos_of_flowTime hL hb (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ xb] at hu
  nlinarith

private theorem rescale {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin 6)) :
    F19.rescaledTorusFrequency t w = F19.rescaledTorusFrequency s ((s / t) • w) := by
  funext j
  simp only [F19.rescaledTorusFrequency, PiLp.smul_apply, smul_eq_mul]
  congr 1
  field_simp

private theorem profile_eq {L : ℕ} {b : ℝ≥0} (hb : 0 < corrLength L b)
    (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ corrLength L b) :
    F22.psiAtFrequency L b (F19.rescaledTorusFrequency (corrLength L b) w) = profilePsi w := by
  unfold F22.psiAtFrequency profilePsi
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, chart hb w hw]

private theorem profile_bounds {L : ℕ} {b : ℝ≥0} {R : ℝ} (θ : UnitAddTorus (Fin 6))
    (h : torusFreqNorm θ * corrLength L b ≤ R) :
    1 / (1 + R ^ 2 / 12) ≤ F22.psiAtFrequency L b θ ∧ F22.psiAtFrequency L b θ ≤ 1 := by
  have ht : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hr := mul_nonneg ht (corrLength_nonneg L b)
  unfold F22.psiAtFrequency profilePsi
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  constructor
  · gcongr
  · exact div_le_self zero_le_one (by nlinarith [sq_nonneg (torusFreqNorm θ * corrLength L b)])

private theorem bounds {L : ℕ} {b : ℝ≥0} {R : ℝ} (h : Fin 3 → UnitAddTorus (Fin 6))
    (hr : ∀ i, torusFreqNorm (h i) * corrLength L b ≤ R) :
    (1 / (1 + R ^ 2 / 12)) ^ 3 ≤ ∏ i, F22.psiAtFrequency L b (h i) ∧
    |∑ i, (1 - F22.psiAtFrequency L b (h i))| ≤ 3 := by
  have hp := fun i => profile_bounds (h i) (hr i)
  have h0 : 0 < 1 / (1 + R ^ 2 / 12) := by positivity
  constructor
  · simpa using Finset.prod_le_prod₀ (s := (univ : Finset (Fin 3)))
      (fun _ _ => h0.le) (fun i _ => (hp i).1)
  · rw [Fin.sum_univ_three, abs_le]
    constructor <;> linarith [hp 0, hp 1, hp 2]

private theorem slope_bound {p P u v s d B : ℝ} {D Y : ℂ} (hp : 0 < p) (hP : p ≤ P)
    (hu : |u| ≤ d) (hv : |v| ≤ d) (hs : |s| ≤ 3) (hY : P * ‖Y‖ ≤ 1)
    (hD : ‖P • (D + (v - u * s) • Y)‖ < d) (hd : d = B * p / 5) :
    ‖D‖ ≤ B := by
  have hP0 := hp.trans_le hP
  have hB : 0 ≤ B := by
    have hd0 := (abs_nonneg _).trans hu
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h hp]
  have hcoef : |v - u * s| ≤ 4 * d := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul hu hs (abs_nonneg _) ((abs_nonneg _).trans hu)]
  have hn := norm_le_norm_add_norm_sub (D + (v - u * s) • Y) D
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hn
  rw [norm_smul, Real.norm_of_nonneg hP0.le] at hD
  apply (mul_le_mul_iff_right₀ hP0).mp
  have hc := mul_le_mul_of_nonneg_left hY (abs_nonneg (v - u * s))
  linarith [mul_le_mul_of_nonneg_left hn hP0.le, mul_le_mul_of_nonneg_right hP hB]

private noncomputable def Q (L : ℕ) (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (x : ℝ) : ℂ :=
  markedTransform L x.toNNReal h hh / ((∏ i, F22.psiAtFrequency L x.toNNReal (h i) : ℝ) : ℂ)

private def Equation (L : ℕ) (R : ℝ) : Prop :=
  ∀ d > (0 : ℝ), ∃ T : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
    T ≤ flowTime L b → ∀ (h : Fin 3 → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
    (∀ i, torusFreqNorm (h i) * corrLength L b ≤ R) →
    let P := ∏ i, F22.psiAtFrequency L b (h i)
    let c := vRate L b - uRate L b * ∑ i, (1 - F22.psiAtFrequency L b (h i))
    DifferentiableWithinAt ℝ (Q L h hh) (Set.Ici 0) (b : ℝ) ∧
    ‖P • ((flowG L b * chiReal L b)⁻¹ • derivWithin (Q L h hh) (Set.Ici 0) (b : ℝ) +
      c • Q L h hh b)‖ < d

private theorem derivative {L : ℕ} (hr : Rates L) {R : ℝ} (he : Equation L R)
    {B : ℝ} (hB : 0 < B) :
    ∃ T : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → T ≤ flowTime L b →
      ∀ (h : Fin 3 → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
      (∀ i, torusFreqNorm (h i) * corrLength L b ≤ R) → ‖markedTransform L b h hh‖ ≤ 1 →
      0 < flowG L b ∧ ∃ D : ℂ, HasDerivWithinAt (Q L h hh)
        ((derivWithin (flowTime L) (Set.Ici 0) (b : ℝ) : ℝ) * D) (Set.Ici 0) (b : ℝ) ∧
        ‖D‖ ≤ B := by
  let p := (1 / (1 + R ^ 2 / 12)) ^ 3
  have hp : 0 < p := by unfold p; positivity
  let d := B * p / 5
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨T, hT⟩ := hr d hd
  obtain ⟨U, hU⟩ := he d hd
  refine ⟨max T U, fun b hb ht h hh hf hm => ?_⟩
  obtain ⟨hg, hu, hv⟩ := hT b hb (le_trans (le_max_left _ _) ht)
  obtain ⟨hdiff, herr⟩ := hU b hb (le_trans (le_max_right _ _) ht) h hh hf
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hvel := mul_pos hg (chiReal_pos hb')
  obtain ⟨hP, hs⟩ := bounds h hf
  refine ⟨hg, (flowG L b * chiReal L b)⁻¹ • derivWithin (Q L h hh) (Set.Ici 0) (b : ℝ),
    ?_, slope_bound hp hP hu hv hs ?_ herr rfl⟩
  · rw [derivWithin_flowTime b.coe_nonneg hb', ← Complex.real_smul, smul_inv_smul₀ hvel.ne']
    exact hdiff.hasDerivWithinAt
  · rw [Q, Real.toNNReal_coe, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hp.trans_le hP).le, mul_div_cancel₀ _ (hp.trans_le hP).ne']
    exact hm

private def Window (L : ℕ) (R : ℝ) : Prop :=
  ∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
      0 < corrLength L βt ∧
      (∀ v ∈ Set.Icc (0 : ℝ) H, ∃ βs : ℝ≥0, βs ≤ βt ∧
        flowTime L βs = flowTime L βt - v ∧
        |corrLength L βs / corrLength L βt - Real.exp (-v / 2)| < ε) ∧
      ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
        ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
          ∃ hh : ∑ i, h i = 0,
            let Y := fun b : ℝ≥0 =>
              markedTransform L b h hh / ((∏ i, F22.psiAtFrequency L b (h i) : ℝ) : ℂ)
            ‖Y βt - Y βs‖ < ε

private theorem window {L : ℕ} (hL : 1 ≤ L) (hr : Rates L) {R : ℝ} (hR : 0 ≤ R)
    (he : Equation L R) : Window L R := by
  intro H hH ε hε
  obtain ⟨d, hd, hd1, hdH⟩ := tolerance hε hH
  obtain ⟨T, hs⟩ := hr d hd
  obtain ⟨U, hu⟩ := derivative hr he hd
  obtain ⟨V, hv⟩ := large_scale hL hr hR
  refine ⟨max V (max (max 2 T) U + H), fun b hb ht => ?_⟩
  obtain ⟨hv', ht⟩ := max_le_iff.mp ht
  have hxb := hv b hb hv'
  have ht1 : max 2 T ≤ flowTime L b - H := (le_max_left _ _).trans (le_sub_iff_add_le.mpr ht)
  have ht2 : 2 ≤ flowTime L b - H := (le_max_left _ _).trans ht1
  have xb := Auxiliary853.corrLength_pos_of_flowTime hL hb (by linarith)
  refine ⟨xb, ?_, ?_⟩
  · intro v h
    obtain ⟨a, hab, ha⟩ := earlier hL hb h.1 (by linarith [h.2])
    refine ⟨a, hab, ha, ?_⟩
    have gap := (ratio hL hs hd1 hab hb (by linarith [h.2])).2
    rw [show flowTime L b - flowTime L a = v by linarith] at gap
    exact gap.trans_lt ((mul_le_mul_of_nonneg_left h.2 hd.le).trans_lt hdH)
  obtain ⟨a, hab, ha⟩ := earlier hL hb hH ht2
  refine ⟨a, hab, ha, fun w hw hwR => ?_⟩
  let h := fun i => F19.rescaledTorusFrequency (corrLength L b) (w i)
  have hh : ∑ i, h i = 0 := Auxiliary853.sum_rescaled w hw
  refine ⟨hh, ?_⟩
  suffices ‖Q L h hh b - Q L h hh a‖ ≤ d * (flowTime L b - flowTime L a) by
    rw [show flowTime L b - flowTime L a = H by linarith] at this
    simpa only [Q, Real.toNNReal_coe, h] using this.trans_lt hdH
  apply Auxiliary1203.variation hab hb
  intro y hy
  have hyc := subcrit hy.2 hb
  have hyt := time_mono hy.1 hyc
  have hty : max 2 T ≤ flowTime L y := by linarith
  have xy := Auxiliary853.corrLength_pos_of_flowTime hL hyc (by linarith [max_le_iff.mp hty])
  have hx := (ratio hL hs hd1 hy.2 hb hty).1
  have hU : U ≤ flowTime L y := by linarith [le_max_right (max 2 T) U]
  apply hu y hyc hU h hh
  · intro i
    have hf : 0 ≤ torusFreqNorm (h i) := by unfold torusFreqNorm; positivity
    calc torusFreqNorm (h i) * corrLength L y ≤ torusFreqNorm (h i) * corrLength L b :=
           mul_le_mul_of_nonneg_left (by simpa using (div_le_iff₀ xb).mp hx) hf
      _ = ‖w i‖ := chart xb _ ((hwR i).trans hxb)
      _ ≤ R := hwR i
  · apply mark_le hyc xy h hh (R := R)
    intro i
    refine ⟨(corrLength L y / corrLength L b) • w i, ?_, rescale xy xb _⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ corrLength L y / corrLength L b)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hwR i)

private theorem quotient_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z : ℂ, ‖z - 1‖ < δ →
      ∀ w : Fin 3 → EuclideanSpace ℝ (Fin 6), (∀ i, ‖w i‖ < δ) →
        ‖z / ((∏ i, profilePsi (w i) : ℝ) : ℂ) - 1‖ < ε := by
  let X := ℂ × (Fin 3 → EuclideanSpace ℝ (Fin 6))
  let P : X → ℂ := fun x => ((∏ i, profilePsi (x.2 i) : ℝ) : ℂ)
  have hp : Continuous P := by
    unfold P profilePsi X
    fun_prop (disch := intros; positivity)
  have h1 : P (1, 0) = 1 := by simp [P, profilePsi]
  have hc : ContinuousAt (fun x : X => x.1 / P x) (1, 0) :=
    continuous_fst.continuousAt.div hp.continuousAt (by rw [h1]; norm_num)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun z hz w hw => ?_⟩
  have hdist : dist (z, w) ((1, 0) : X) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_eq_norm] using hz, by simpa using (pi_norm_lt_iff hδ).mpr hw⟩
  have he := h hdist
  rw [dist_eq_norm] at he
  simpa only [h1, div_one] using he

private theorem unscaled {z : ℂ} {ε : ℝ} (w : Fin 3 → EuclideanSpace ℝ (Fin 6))
    (h : ‖z / ((∏ i, profilePsi (w i) : ℝ) : ℂ) - 1‖ < ε) :
    ‖z - ((∏ i, profilePsi (w i) : ℝ) : ℂ)‖ < ε := by
  let p := ∏ i, profilePsi (w i)
  have hp (i) : 0 < profilePsi (w i) := by unfold profilePsi; positivity
  have h0 : 0 < p := Finset.prod_pos fun i _ => hp i
  have h1 : p ≤ 1 := by
    apply prod_le_one₀ (fun i _ => (hp i).le)
    intro i _
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg ‖w i‖] : 1 ≤ 1 + ‖w i‖ ^ 2 / 12)
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  change ‖z - (p : ℂ)‖ < ε
  rw [show z - (p : ℂ) = (z / p - 1) * p by rw [sub_mul, div_mul_cancel₀ _ hne, one_mul],
    norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans_lt h

private theorem terminal {L : ℕ} (hL : 1 ≤ L) (hr : Rates L) {R : ℝ} (hR : 0 ≤ R)
    (hwin : Window L R) {t : ℝ}
    (hm : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
        (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ ρ) →
        let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
        ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧ ‖markedTransform L β h hh - 1‖ < ε) :
    ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
        (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
        let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
        ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧
          let P : ℂ := ((∏ i, profilePsi (w i) : ℝ) : ℂ)
          ‖markedTransform L β h hh / P - 1‖ < ε ∧ ‖markedTransform L β h hh - P‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := quotient_modulus (half_pos hε)
  obtain ⟨ρ, hρ, hm'⟩ := hm δ hδ
  obtain ⟨H, hH, T, -, hs⟩ := shrink hL hr hR (show 0 < min ρ (δ / 2) by positivity)
  obtain ⟨U, hu⟩ := hwin H hH (ε / 2) (half_pos hε)
  obtain ⟨V, hv⟩ := large_scale hL hr hR
  refine ⟨max U (max (max T t) V + H), fun b hb ht w hw hwR => ?_⟩
  obtain ⟨hu', ht⟩ := max_le_iff.mp ht
  obtain ⟨xb, -, a, hab, ha, hdiff⟩ := hu b hb hu'
  obtain ⟨hh, hd⟩ := hdiff w hw hwR
  refine ⟨hh, xb, ?_⟩
  have ht' : max (max T t) V ≤ flowTime L a := by linarith
  obtain ⟨hTt, hVa⟩ := max_le_iff.mp ht'
  obtain ⟨hTa, hta⟩ := max_le_iff.mp hTt
  let r := corrLength L a / corrLength L b
  let u := fun i => r • w i
  have hu0 : ∑ i, u i = 0 := by simp [u, ← Finset.smul_sum, hw]
  have hr0 : 0 ≤ r := div_nonneg (corrLength_nonneg _ _) xb.le
  have huR (i) : ‖u i‖ ≤ min ρ (δ / 2) := by
    rw [show u i = r • w i from rfl, norm_smul, Real.norm_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left (hwR i) hr0).trans (hs a b hab hb hTa ha)
  have hac := subcrit hab hb
  obtain ⟨huu, xa, hsmall⟩ := hm' a hac hta u hu0 (fun i => (huR i).trans (min_le_left _ _))
  have hnear := hq _ hsmall u (fun i => (huR i).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hδ)))
  have hbR := hv b hb (by linarith)
  let h := fun i => F19.rescaledTorusFrequency (corrLength L b) (w i)
  have heq : h = fun i => F19.rescaledTorusFrequency (corrLength L a) (u i) :=
    funext fun i => rescale xa xb (w i)
  have hpa : (∏ i, F22.psiAtFrequency L a (h i)) = ∏ i, profilePsi (u i) := by
    rw [heq]
    refine prod_congr rfl fun i _ => profile_eq xa _ ?_
    change ‖r • w i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr0]
    apply (mul_le_mul_of_nonneg_left (hwR i) hr0).trans
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ xb]
    exact mul_le_mul_of_nonneg_left hbR xa.le
  have hpb : (∏ i, F22.psiAtFrequency L b (h i)) = ∏ i, profilePsi (w i) :=
    prod_congr rfl fun i _ => profile_eq xb _ ((hwR i).trans hbR)
  have he : ‖markedTransform L b h hh / ((∏ i, profilePsi (w i) : ℝ) : ℂ) - 1‖ < ε := by
    dsimp only at hd
    rw [hpa, hpb] at hd
    simp only [← heq] at hnear
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      ((add_lt_add hd hnear).trans_eq (add_halves ε))
  exact ⟨he, unscaled w he⟩

end Auxiliary2956
end Helpers

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate
open Auxiliary2956

/-- The terminal frequency is held fixed over each backwards interval. The terminal quotient uses the
Euclidean rescaled pendant factors, which agree with the torus profile in the late-time chart. -/
theorem three_mark_pendant_quotient_tends_to_one_of_inputs_v3
    (h_pendant_removed_marked_transform_equation :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
        ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
          (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
          let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
          let P := fun b => ∏ i, ψ b i
          let Y := fun b : ℝ => markedTransform L b.toNNReal h hh / (P b : ℂ)
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
            let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
              fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
            markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
          let forcing := ∑ I : parts,
            have hp := (mem_filter.mp I.property).2
            sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
              sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
          let damping := (n : ℝ) - 1 + (n : ℝ) * vRate L β -
            uRate L β * ∑ i, (1 - ψ β i)
          0 < flowG L β ∧ 0 < P β ∧
          (∀ i, DifferentiableWithinAt ℝ (fun b => Real.log (ψ b i)) (Set.Ici 0) (β : ℝ) ∧
            timeDeriv L (fun b => Real.log (ψ b i)) β =
              -(1 + uRate L β) * (1 - ψ β i)) ∧
          DifferentiableWithinAt ℝ Y (Set.Ici 0) (β : ℝ) ∧
          ‖P β • ((flowG L β * chiReal L β)⁻¹ • derivWithin Y (Set.Ici 0) (β : ℝ) +
            damping • Y β) - forcing‖ < ε)
    (h_occupation_continuation_and_operator_limit : ∀
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ T ≥ entryS0 L,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T →
          flowB L β ≤ M / 2 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
      ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
          ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
            F22.operatorProfileError L β θ < ENNReal.ofReal ε')
    (h_three_mark_spatial_tail_and_uniform_continuity_at_zero :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ t₀ : ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ∀ R > (0 : ℝ),
          let outside := fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖
          let p := (∫⁻ ω, finLift (fun A =>
                ((A.product A).filter (fun xy => outside xy.1 ∨ outside xy.2)).card) (cluster ω 0)
              ∂percolationMeasure L β) / (susceptibility L β * ENNReal.ofReal (zetaReal L β))
          let q := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
            finLift (fun F => ((F.filter outside).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A)
          let b₄ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2)
          let τ := (∑' x, if outside x then twoPoint L β x else 0) / susceptibility L β
          b₄ < ⊤ ∧ τ < ⊤ ∧ p ≤ 2 * q ∧
          2 * q ≤ 2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ∧
          2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ≤
            2 * b₄ ^ (1 / 2 : ℝ) / ENNReal.ofReal R) ∧
      ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
          (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ ρ) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧ ‖markedTransform L β h hh - 1‖ < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ R ≥ (0 : ℝ),
      (∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          0 < corrLength L βt ∧
          (∀ v ∈ Set.Icc (0 : ℝ) H, ∃ βs : ℝ≥0, βs ≤ βt ∧
            flowTime L βs = flowTime L βt - v ∧
            |corrLength L βs / corrLength L βt - Real.exp (-v / 2)| < ε) ∧
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let Y := fun b : ℝ≥0 =>
                  markedTransform L b h hh / ((∏ i, F22.psiAtFrequency L b (h i) : ℝ) : ℂ)
                ‖Y βt - Y βs‖ < ε) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
          (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
          have h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧
            let P : ℂ := ((∏ i, profilePsi (w i) : ℝ) : ℂ)
            ‖markedTransform L β h hh / P - 1‖ < ε ∧ ‖markedTransform L β h hh - P‖ < ε := by
  classical
  obtain ⟨Lp, hp⟩ := h_pendant_removed_marked_transform_equation
  obtain ⟨Lm, hm⟩ := h_three_mark_spatial_tail_and_uniform_continuity_at_zero
  -- Fix all finite demands before choosing the interaction range.
  obtain ⟨_, _, _, _, _, -, -, -, -, _, _, h₁⟩ :=
    h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl (by norm_num)
      1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨_, -, -, -, _, _, -, -, h₂⟩ := h₁ 1 1 1 1 1 1
    one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r, a, r', a', -, -, -, -, h₃⟩ := h₂ 1 1 1 1 1 le_rfl 0 le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, _, -, Lc, hc, h₄⟩ :=
    h₃ r a r' a' le_rfl le_rfl le_rfl le_rfl
  refine ⟨max (max Lp Lm) Lc, fun L hL R hR => ?_⟩
  obtain ⟨hpm, hLc⟩ := max_le_iff.mp hL
  obtain ⟨hLp, hLm⟩ := max_le_iff.mp hpm
  have hL1 := hc.trans hLc
  obtain ⟨t, -, hmod⟩ := hm L hLm
  have hpen := hp L hLp 1 le_rfl R hR
  have rates : Rates L := by
    intro d hd
    obtain ⟨T, -, hs⟩ := (h₄ L hLc).2.2.2 0 le_rfl d hd
    obtain ⟨U, hu⟩ := hpen 1 one_pos
    refine ⟨max T U, fun b hb ht => ?_⟩
    obtain ⟨ht', hu'⟩ := max_le_iff.mp ht
    have hg := (hu b hb hu' 0 (by simp) (by simpa [torusFreqNorm] using hR)).1
    have he := (hs b hb ht').1
    refine ⟨hg, ?_, ?_⟩ <;> linarith only [he, abs_nonneg (flowLambda L b),
      abs_nonneg (uRate L b), abs_nonneg (vRate L b)]
  have equation : Equation L R := by
    intro d hd
    obtain ⟨T, hs⟩ := hpen d hd
    refine ⟨T, fun b hb ht h hh hf => ?_⟩
    obtain ⟨-, -, -, hdif, herr⟩ := hs b hb ht h hh hf
    -- Three labels cannot be split into two parts of size at least two.
    let parts := (univ : Finset (Fin (1 + 2))).powerset.filter
      (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
    let _ : IsEmpty ↥parts := ⟨fun I => by
      have hc := (mem_filter.mp I.property).2
      have he := card_add_card_compl I.val
      simp only [Fintype.card_fin] at he
      omega⟩
    refine ⟨hdif, ?_⟩
    unfold Q
    simpa only [Finset.sum_of_isEmpty, sub_zero, Real.toNNReal_coe, Nat.cast_one, sub_self,
      zero_add, one_mul] using herr
  have hw := window hL1 rates hR equation
  exact ⟨hw, terminal hL1 rates hR hw hmod⟩

end Z6
