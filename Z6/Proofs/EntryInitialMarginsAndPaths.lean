module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryInitialMarginsAndPathsAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.RareShapeReturnReduction
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting

/-! # Initial path bounds and time margins -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary896

private theorem margins {B K x y : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hxy : x < y) :
    ∀ᶠ L : ℕ in atTop,
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - B * entryR L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      K * H ≤ gap ∧ K * H ≤ y * entryS0 L - x * entryS0 L := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (64 * B),
    tendsto_log_rangeCount.eventually_ge_atTop (64 * K),
    tendsto_log_rangeCount.eventually_ge_atTop (K / (y - x))] with L hL hb hk hd
  have hr : 0 < entryR L := lt_of_lt_of_le zero_lt_one (one_le_entryR hL)
  have he : Real.log (1 / entryJ L) = entryR L - 1 := by
    simp [entryR, one_div]
  have hb' : 64 * B ≤ entryR L := by rw [entryR_eq]; linarith
  have hk' : 64 * K ≤ entryR L := by rw [entryR_eq]; linarith
  have hd' : K ≤ entryR L * (y - x) := by
    apply (div_le_iff₀ (sub_pos.mpr hxy)).mp
    rw [entryR_eq]; linarith
  simp only [he, entryS0]
  have g : entryR L ^ 2 / 64 ≤ entryR L ^ 2 / 32 - B * entryR L := by
    linarith only [mul_le_mul_of_nonneg_right hb' hr.le]
  exact ⟨g, sub_le_self _ (mul_pos hB hr).le,
    le_trans (by linarith only [hK, mul_le_mul_of_nonneg_right hk' hr.le]) g,
    by linarith only [hK, mul_le_mul_of_nonneg_right hd' hr.le]⟩

private theorem marginThreshold {B K x y : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hxy : x < y) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - B * entryR L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      K * H ≤ gap ∧ K * H ≤ y * entryS0 L - x * entryS0 L := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (margins hB hK hxy)
  exact ⟨max 1 N, le_max_left _ _, fun L hL => hN L ((le_max_right _ _).trans hL)⟩

private theorem initialWindow {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ L : ℕ, N ≤ L →
      B * entryR L ≤ entryS0 L / 32 ∧ entryS0 L / 32 ≤ entryS0 L := by
  obtain ⟨N, hN, h⟩ := marginThreshold hB (le_refl (0 : ℝ)) zero_lt_one
  refine ⟨N, hN, fun L hL => ?_⟩
  have hS : 0 ≤ entryS0 L := sq_nonneg _
  have hg := (h L hL).1
  constructor <;> linarith

private theorem lowerBoundsOfApproximation {G V S : ℝ}
    (h : |G - 1| + |V - 1| + |S - 1| ≤ 1 / 2) :
    1 / 2 ≤ G ∧ 1 / 2 ≤ V ∧ 1 / 2 ≤ S := by
  have hG := neg_abs_le (G - 1)
  have hV := neg_abs_le (V - 1)
  have hS := neg_abs_le (S - 1)
  exact ⟨by linarith [abs_nonneg (V - 1), abs_nonneg (S - 1)],
    by linarith [abs_nonneg (G - 1), abs_nonneg (S - 1)],
    by linarith [abs_nonneg (G - 1), abs_nonneg (V - 1)]⟩

private abbrev Site := Fin 6 → ℤ
private abbrev Shape := Finset Site
private abbrev Tuple (n : ℕ) := Fin n → Shape

variable {L n : ℕ} {β : ℝ≥0} [NeZero n]

private theorem end_norm (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B U : Shape) (k : ℕ+) :
    ‖pathEndDeficit L β A B U 1 k‖ₑ ≤
      (A.card : ℝ≥0∞) * B.card * (susceptibility L β * volumeMoment L β k) := by
  have hoff (x : Site) (j : ℕ+) : offMoment L β U j x ≤ volumeMoment L β j := by
    by_cases hx : x ∈ U
    · simp [offMoment, clusterOff_of_mem hx, zero_pow j.pos.ne']
    exact Auxiliary49.offMoment_le_volumeMoment L β U j x hx
  rw [← Auxiliary230.tsum_attach_eq hL A, ← Auxiliary230.tsum_attach_eq hL B, ← volumeMoment_one, mul_assoc, ← ENNReal.tsum_mul_right]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun u => ?_)
  rw [← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun v => ?_)
  rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (attachWeight_nonneg _ _ _),
    Real.eNorm_of_nonneg (attachWeight_nonneg _ _ _),
    PNat.val_ofNat, Real.eNorm_of_nonneg (Auxiliary47.offDeficit_nonneg hb U 1 k le_rfl k.pos _ _)]
  refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal
    (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_)
  rw [← ENNReal.toReal_mul]
  exact ENNReal.ofReal_toReal_le.trans (mul_le_mul' (hoff u 1) (hoff v k))

private theorem scalar (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (i : Fin n) :
    |pathDeficit L β n| ≤ chiReal L β ^ (n+2) ∧
    |markedPathDeficit L β n i| ≤ chiReal L β ^ (n+2) * zetaReal L β ∧
    |secondMomentPathDeficit L β n| ≤ chiReal L β ^ (n+2) * zetaReal L β := by
  let t := susceptibility L β
  have ht : t ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hm := (volumeMoment_lt_top hb 2).ne
  have hOne : volumeBiased L β (fun _ => 1) = 1 := by
    simp only [volumeBiased, mul_one]
    exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' ht
  constructor
  · refine (Complex.abs_re_le_norm _).trans ?_
    have hp := pathIntegralNormLe hL hb hG i (fun A : Tuple n =>
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 0)
      (fun _ => 1) (fun _ _ => rfl) (t * volumeMoment L β 1) (fun A => by
        rw [Auxiliary533.end_zero hb, ← ofReal_norm, Complex.norm_real, ofReal_norm, mul_one]
        exact (end_norm hL hb _ _ _ 1).trans_eq (mul_comm _ _))
    rw [hOne, mul_one, volumeMoment_one] at hp
    have hfin : t * t * t ^ n ≠ ⊤ := by finiteness
    have hr := ENNReal.toReal_mono hfin hp
    simpa only [phasedPathDeficit, rootBracketComplex, Complex.real_smul, Complex.ofReal_inv,
      div_eq_inv_mul, toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_pow, t, ← chiReal_coe,
      pow_add, sq, mul_comm] using hr
  have fin : t * volumeMoment L β 2 * t ^ n ≠ ⊤ := by finiteness
  have H (x : ℝ) (hx : ‖x‖ₑ ≤ t * volumeMoment L β 2 * t ^ n) :
      |x| ≤ chiReal L β ^ (n+2) * zetaReal L β := by
    have hr := ENNReal.toReal_mono fin hx
    rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, volumeMoment_two, volumeSecondMoment_toReal_eq hb] at hr
    unfold t at hr
    rw [← chiReal_coe] at hr
    exact hr.trans_eq (by ring)
  constructor
  · apply H
    let f := fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞)
    have he : t * volumeBiased L β f = volumeMoment L β 2 := by
      rw [volumeMoment_two_eq_mul hb]
      simp [t, volumeBiased, f, volumeSecondMoment, sq]
    have hp := pathIntegralNormLe hL hb hG i (fun A : Tuple n => ((A i).card : ℝ) *
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1) f
      (fun z A => by simp only [f, (add_left_injective z).encard_image])
      (t * volumeMoment L β 1) (fun A => by
        rw [eNorm_mul]
        have hmark : ‖((A i).card : ℝ)‖ₑ ≤ f (A i) := by simp [f]
        refine (mul_le_mul' hmark (end_norm hL hb _ _ _ 1)).trans_eq ?_
        simp only [t, PNat.val_ofNat]
        ac_rfl)
    simp only [markedPathDeficit, rootBracketReal, div_eq_inv_mul]
    rw [← he]
    exact hp.trans_eq (by rw [volumeMoment_one]; unfold t; ac_rfl)
  · apply H
    have hp := pathIntegralNormLe hL hb hG i (fun A : Tuple n =>
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 2)
      (fun _ => 1) (fun _ _ => rfl) (t * volumeMoment L β 2)
      (fun A => by rw [mul_one]; exact (end_norm hL hb _ _ _ 2).trans_eq (mul_comm _ _))
    simpa only [secondMomentPathDeficit, rootBracketReal, div_eq_inv_mul,
      smul_eq_mul, hOne, mul_one] using hp

private theorem radius_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 1/2 ≤ flowS L β / entryQJ L) :
    0 < xiSqReal L β ∧ (1 + ENNReal.ofReal (entryQJ L) + ENNReal.ofReal (xiSqReal L β)).toReal ≤ 5 * xiSqReal L β := by
  have hq := Auxiliary519.qpos hL
  have h1 : 1 ≤ entryQJ L := by
    rw [entryQJ_eq, entryJ, ← div_eq_mul_inv]
    apply (one_le_div (by exact_mod_cast rangeCount_pos hL : (0 : ℝ) < rangeCount L)).mpr
    rw [rangeCount_cast]
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left (by positivity)
      (by nlinarith only [hl, sq_nonneg (L : ℝ)]))
  have hc := one_le_chiReal (L := L) (β := β) (by simpa using hb)
  have h := (le_div_iff₀ (zero_lt_one.trans_le hc)).mp ((le_div_iff₀ hq).mp hs)
  have hh := (le_mul_of_one_le_right (by positivity : 0 ≤ 1 / 2 * entryQJ L) hc).trans h
  have hx : 0 < xiSqReal L β := by linarith
  refine ⟨hx, ?_⟩
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hx.le]
  linarith

private theorem units {c : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 1/2 ≤ flowG L β) (hl : c * entryJ L ≤ flowLambda L β) {k r : ℕ} (hr : r ≤ k)
    {d a x : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (h : |x| ≤ a * chiReal L β ^ (r+1) * d) :
    |x / (cycleUnitU L β r * d)| ≤ a * (2 ^ k / (c * entryJ L)) := by
  have hj := entryJ_pos hL
  have ht := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hG : 0 < flowG L β := lt_of_lt_of_le (by norm_num) hg
  have hv := (mul_pos hc hj).trans_le hl
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  rw [abs_div, abs_of_pos (mul_pos hu hd), div_le_iff₀ (mul_pos hu hd), ← mul_assoc _ (cycleUnitU L β r)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  rw [mul_assoc, cycleUnitU]
  apply mul_le_mul_of_nonneg_left _ ha
  have hg' : 1 ≤ 2 ^ k * flowG L β ^ r := by
    refine le_trans (b := 2 ^ r * flowG L β ^ r) ?_ (by gcongr; norm_num)
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_succ]
  calc
    _ ≤ chiReal L β ^ r * chiReal L β * flowLambda L β * (2 ^ k * flowG L β ^ r) :=
      (mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_mul_of_one_le_right (by positivity) hg')
    _ = _ := by ring

private theorem paths {c : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 1/2 ≤ flowG L β) (hl : c * entryJ L ≤ flowLambda L β)
    (hs : 1/2 ≤ flowS L β / entryQJ L) {k : ℕ} (hn : n ≤ k) (i : Fin n) :
    ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
    |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
      |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤
      (3 + 60 * 36 ^ (k+1)) * (2 ^ (k+1) / (c * entryJ L)) := by
  obtain ⟨hx, hr⟩ := radius_bound hL hb hs
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hb))
  obtain ⟨hp, hm, hk⟩ := scalar hL hb (by linarith) i
  have h {d a x : ℝ} := units hc hL hb hg hl (Nat.succ_le_succ hn) (d := d) (a := a) (x := x)
  have u := h (d := 1) (a := 1) zero_lt_one zero_le_one (x := pathDeficit L β n) (by simpa using hp)
  simp only [mul_one, one_mul] at u
  have v := h hz (a := 1) zero_le_one (x := markedPathDeficit L β n i) (by simpa using hm)
  have w := h hz (a := 1) zero_le_one (x := secondMomentPathDeficit L β n) (by simpa using hk)
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨hDiff, hCurvature⟩ := phasedPathCurvature hL hb m
    refine ⟨hDiff, ?_⟩
    have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
    have hlap := h hx (a := 60 * 36 ^ (k+1)) (by positivity)
      (x := -(Laplacian.laplacian (phasedPathDeficit L β (m+1)) 0).re) (by
        rw [abs_neg]
        refine hCurvature.trans ?_
        calc
          _ ≤ (6:ℝ) * (2 * 36 ^ (k+1) * chiReal L β ^ (m+3) * (5 * xiSqReal L β)) := by
            gcongr 6 * (2 * 36 ^ ?_ * _ * ?_) <;> first | omega | norm_num
          _ = _ := by simp only [Nat.succ_eq_add_one]; ring)
    unfold normalizedPathDeficit normalizedMarkedPathDeficit normalizedSecondMomentPathDeficit
      spatialPathDeficitCoeff
    exact (add_le_add (add_le_add (add_le_add u v) w) hlap).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)

end Auxiliary896

open Auxiliary896

set_option linter.unusedVariables false

theorem entry_analytic_initial_polynomial_bounds_and_time_margins_c6_1_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      c ≤ flowG L β := by
  obtain ⟨B, C, c, hB, hC, hc, Lc, hLc, hCoarse, hApprox, _, _⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨N, hN, hWindow⟩ := initialWindow hB
  obtain ⟨Lε, hLcε, hNear⟩ := hApprox (1 / 2) (by norm_num)
  refine ⟨B, 1 / 2, hB, by norm_num, ?_⟩
  intro _ _ _ _ _ _ _ _
  refine ⟨1, zero_lt_one, max N Lε, hN.trans (le_max_left _ _), ?_⟩
  intro L hL _ _ _ β hb hTime
  obtain ⟨hlo, hhi⟩ := hWindow L ((le_max_left _ _).trans hL)
  have hNear' := hNear L ((le_max_right _ _).trans hL) β hb
    (hTime.symm ▸ hlo) (hTime.symm ▸ hhi)
  exact (lowerBoundsOfApproximation hNear').1

theorem entry_analytic_initial_polynomial_bounds_and_time_margins_c6_2_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      c ≤ flowV L β := by
  obtain ⟨B, C, c, hB, hC, hc, Lc, hLc, hCoarse, hApprox, _, _⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨N, hN, hWindow⟩ := initialWindow hB
  obtain ⟨Lε, hLcε, hNear⟩ := hApprox (1 / 2) (by norm_num)
  refine ⟨B, 1 / 2, hB, by norm_num, ?_⟩
  intro _ _ _ _ _ _ _ _
  refine ⟨1, zero_lt_one, max N Lε, hN.trans (le_max_left _ _), ?_⟩
  intro L hL _ _ _ β hb hTime
  obtain ⟨hlo, hhi⟩ := hWindow L ((le_max_left _ _).trans hL)
  have hNear' := hNear L ((le_max_right _ _).trans hL) β hb
    (hTime.symm ▸ hlo) (hTime.symm ▸ hhi)
  exact (lowerBoundsOfApproximation hNear').2.1

theorem entry_analytic_initial_polynomial_bounds_and_time_margins_c6_4_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
        ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
        |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
          |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound) := by
  obtain ⟨B, C, c, hB, hC, hc, Lc, hLc, hCoarse, hApprox, _, _⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨N, hN, hWindow⟩ := initialWindow hB
  obtain ⟨Lε, hLcε, hNear⟩ := hApprox (1 / 2) (by norm_num)
  refine ⟨B, 1 / 2, hB, by norm_num, ?_⟩
  intro rankMax _ _ _ _ _ _ _
  let D : ℝ := (3 + 60 * 36 ^ (rankMax + 1)) * 2 ^ (rankMax + 1) / c
  have hD : 0 < D := by dsimp [D]; positivity
  have hJ : Tendsto entryJ atTop (𝓝 0) :=
    Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  obtain ⟨Nj, hNj⟩ := eventually_atTop.1 (hJ.eventually (gt_mem_nhds (one_div_pos.mpr hD)))
  refine ⟨2, by norm_num, max (max N Lε) Nj, ?_, ?_⟩
  · exact hN.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro L hL _ _ _ β hb hTime _ n _ hn i
  have hNL : N ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hεL : Lε ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  obtain ⟨hlo, hhi⟩ := hWindow L hNL
  have hLower : B * entryR L ≤ flowTime L β := hTime.symm ▸ hlo
  have hUpper : flowTime L β ≤ entryS0 L := hTime.symm ▸ hhi
  obtain ⟨hG, _, hS⟩ := lowerBoundsOfApproximation (hNear L hεL β hb hLower hUpper)
  have hData := (hCoarse L (hLcε.trans hεL)).2.2.2 β hb hLower hUpper
  obtain ⟨_, _, _, _, _, _, _, hLam, _⟩ := hData
  obtain ⟨hDiff, hPaths⟩ := paths hc (hN.trans hNL) hb hG hLam hS hn i
  refine ⟨hDiff, hPaths.trans ?_⟩
  have hj := entryJ_pos (hN.trans hNL)
  have hDj : D * entryJ L ≤ 1 := by
    have hsmall : entryJ L < 1 / D := hNj L ((le_max_right _ _).trans hL)
    rw [mul_comm D]
    exact ((lt_div_iff₀ hD).mp hsmall).le
  calc
    _ = D / entryJ L := by dsimp [D]; ring
    _ ≤ entryJ L ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hj.le, Real.rpow_two, ← one_div, div_le_div_iff₀ hj (sq_pos_of_pos hj)]
      nlinarith only [mul_le_mul_of_nonneg_right hDj hj.le]

end Z6
