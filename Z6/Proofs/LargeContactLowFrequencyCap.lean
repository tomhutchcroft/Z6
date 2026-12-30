module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

/-!
# Low-frequency cap for independent large contacts

The low-frequency part of the contact weight is below half the threshold. The proof bounds the
Fourier integral over the ball `|k| ξ ≤ R` by the sup norm times the ball volume, converts `|A||B|
R^6 ξ^-6` into powers of `λ` through the flow variables, and uses the scale exponent bound for
`G`. Smallness of `λ` on the stopped history is obtained by integrating the sign of `λ'` from the
entry time given by the intermediate value theorem for `χ`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary269

theorem tsum_interaction_eq_one {L : ℕ} (hL : 1 ≤ L) : ∑' z : Fin 6 → ℤ, interaction L z = 1 := by
  rw [Bridge.interaction_eq_boxStep]
  exact PercLib.Analysis.tsum_boxStep (by decide) hL

theorem summable_interaction_add (L : ℕ) (c : Fin 6 → ℤ) :
    Summable fun z : Fin 6 → ℤ => interaction L (z + c) :=
  (Equiv.addRight c).summable_iff.mpr (Bridge.summable_interaction L)

theorem tsum_interaction_add {L : ℕ} (hL : 1 ≤ L) (c : Fin 6 → ℤ) :
    ∑' z : Fin 6 → ℤ, interaction L (z + c) = 1 := by
  exact ((Equiv.addRight c).tsum_eq (interaction L)).trans (tsum_interaction_eq_one hL)

/-- The merger rate of finite sets as a finite double sum. -/
theorem mergeRate_toReal_eq (L : ℕ) (A B : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    (mergeRate L (A : Set (Fin 6 → ℤ)) ((B.image (· + x) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))).toReal
      = ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) := by
  unfold mergeRate
  rw [Finset.tsum_subtype' A (fun a => ∑' b : ((B.image (· + x) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)),
    ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)))]
  have : ∀ a ∈ A, ∑' b : ((B.image (· + x) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)) =
      ∑ b ∈ B, ENNReal.ofReal (interaction L (b + x - a)) := by
    intro a _
    rw [Finset.tsum_subtype' (B.image (· + x)) (fun b => ENNReal.ofReal (interaction L (b - a))),
      Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  rw [Finset.sum_congr rfl this]
  have h2 : ∀ a ∈ A, ∑ b ∈ B, ENNReal.ofReal (interaction L (b + x - a)) =
      ENNReal.ofReal (∑ b ∈ B, interaction L (b + x - a)) := fun a _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)).symm
  rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)]

theorem summable_W (L : ℕ) (A B : Finset (Fin 6 → ℤ)) :
    Summable fun x : Fin 6 → ℤ => ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) := by
  refine summable_sum fun a _ => summable_sum fun b _ => ?_
  have : (fun x : Fin 6 → ℤ => interaction L (b + x - a)) =
      fun x => interaction L (x + (b - a)) := by
    funext x; congr 1; abel
  rw [this]
  exact summable_interaction_add L _

theorem interaction_shift_eq (L : ℕ) (a b : Fin 6 → ℤ) :
    (fun x : Fin 6 → ℤ => interaction L (b + x - a)) = fun x => interaction L (x + (b - a)) := by
  funext x; congr 1; abel

theorem tsum_W {L : ℕ} (hL : 1 ≤ L) (A B : Finset (Fin 6 → ℤ)) :
    ∑' x : Fin 6 → ℤ, ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) = (A.card : ℝ) * B.card := by
  have hs1 : ∀ a b : Fin 6 → ℤ, Summable fun x : Fin 6 → ℤ => interaction L (b + x - a) := by
    intro a b
    rw [interaction_shift_eq]
    exact summable_interaction_add L _
  have h1 : ∀ a b : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, interaction L (b + x - a) = 1 := by
    intro a b
    rw [interaction_shift_eq]
    exact tsum_interaction_add hL _
  have hs : ∀ a ∈ A, Summable fun x : Fin 6 → ℤ => ∑ b ∈ B, interaction L (b + x - a) :=
    fun a _ => summable_sum fun b _ => hs1 a b
  rw [Summable.tsum_finsetSum hs]
  have : ∀ a ∈ A, ∑' x : Fin 6 → ℤ, ∑ b ∈ B, interaction L (b + x - a) = (B.card : ℝ) := by
    intro a _
    rw [Summable.tsum_finsetSum (fun b _ => hs1 a b)]
    simp [h1]
  rw [Finset.sum_congr rfl this]
  simp

theorem norm_mFourier_le_one (n : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) : ‖mFourier n θ‖ ≤ 1 := by
  have := ContinuousMap.norm_coe_le_norm (mFourier n) θ
  rwa [mFourier_norm] at this

/-- Fourier transform of a nonnegative summable weight. -/
theorem fourier_facts (W : (Fin 6 → ℤ) → ℝ) (h0 : ∀ x, 0 ≤ W x) (hs : Summable W) :
    (∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (W z : ℂ) * mFourier z θ)) ∧
    Continuous (fun θ : UnitAddTorus (Fin 6) => ∑' z, (W z : ℂ) * mFourier z θ) ∧
    ∀ θ : UnitAddTorus (Fin 6), ‖∑' z, (W z : ℂ) * mFourier z θ‖ ≤ ∑' z, W z := by
  have hb : ∀ z θ, ‖(W z : ℂ) * mFourier z θ‖ ≤ W z := by
    intro z θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 z)]
    exact mul_le_of_le_one_right (h0 z) (norm_mFourier_le_one z θ)
  refine ⟨fun θ => Summable.of_norm_bounded hs (fun z => hb z θ), ?_, fun θ => ?_⟩
  · exact continuous_tsum (fun z => by fun_prop) hs hb
  · exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => hb z θ) hs)).trans
      (Summable.tsum_le_tsum (fun z => hb z θ)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => hb z θ) hs) hs)

theorem ball_volume_le {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 ≤ R) :
    (volume {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R}).toReal ≤
      (R / (Real.pi * ξ)) ^ 6 := by
  set r : ℝ := R / (2 * Real.pi * ξ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hsub : {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R} ⊆
      Set.pi Set.univ (fun _ : Fin 6 => Metric.closedBall (0 : UnitAddCircle) r) := by
    intro θ hθ i _
    have h1 : torusFreqNorm θ * ξ ≤ R := hθ
    rw [mem_closedBall_zero_iff]
    have h2 : ‖θ i‖ ≤ Real.sqrt (∑ j, ‖θ j‖ ^ 2) := by
      have := Real.abs_le_sqrt (x := ‖θ i‖) (y := ∑ j, ‖θ j‖ ^ 2)
        (Finset.single_le_sum (f := fun j => ‖θ j‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    refine h2.trans ?_
    rw [hr, le_div_iff₀ (by positivity)]
    unfold torusFreqNorm at h1
    nlinarith [h1]
  have hvol : volume (Set.pi Set.univ (fun _ : Fin 6 => Metric.closedBall (0 : UnitAddCircle) r))
      = ENNReal.ofReal (min 1 (2 * r)) ^ 6 := by
    rw [volume_pi, Measure.pi_pi]
    simp [AddCircle.volume_closedBall]
  have hle : volume {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R} ≤
      ENNReal.ofReal ((2 * r) ^ 6) := by
    refine (measure_mono hsub).trans ?_
    rw [hvol, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 6)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have : 2 * r = R / (Real.pi * ξ) := by
    rw [hr]; field_simp
  rw [this]

theorem low_bound {L : ℕ} (hL : 1 ≤ L) (A B : Finset (Fin 6 → ℤ)) (W : (Fin 6 → ℤ) → ℝ)
    (hW : ∀ y, W y = ∑ a ∈ A, ∑ b ∈ B, interaction L (b + y - a)) {ξ R : ℝ}
    (hξ : 0 < ξ) (hR : 0 ≤ R) (x : Fin 6 → ℤ) :
    (∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (W z : ℂ) * mFourier z θ)) ∧
    (IntegrableOn (fun θ => (∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ))
      {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R}) ∧
    ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R},
        (∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ)‖ ≤
      (Real.pi ^ 6)⁻¹ * A.card * B.card * R ^ 6 / ξ ^ 6 := by
  have hWe : W = fun y => ∑ a ∈ A, ∑ b ∈ B, interaction L (b + y - a) := funext hW
  have h0 : ∀ y, 0 ≤ W y := fun y => by
    rw [hW]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  have hs : Summable W := by rw [hWe]; exact summable_W L A B
  have hts : ∑' y, W y = (A.card : ℝ) * B.card := by rw [hWe]; exact tsum_W hL A B
  obtain ⟨hsum, hcont, hnorm⟩ := fourier_facts W h0 hs
  have hbd : ∀ θ : UnitAddTorus (Fin 6),
      ‖(∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ)‖ ≤ (A.card : ℝ) * B.card := by
    intro θ
    rw [norm_mul, Complex.norm_conj]
    calc _ ≤ ‖∑' z, (W z : ℂ) * mFourier z θ‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_mFourier_le_one x θ) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one, ← hts]; exact hnorm θ
  have hmeas : Continuous (fun θ : UnitAddTorus (Fin 6) =>
      (∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ)) :=
    hcont.mul (Complex.continuous_conj.comp (mFourier x).continuous)
  refine ⟨hsum, ?_, ?_⟩
  · exact (Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)).integrableOn
  · have hfin : volume {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R} < ⊤ :=
      measure_lt_top _ _
    refine (norm_setIntegral_le_of_norm_le_const hfin (fun θ _ => hbd θ)).trans ?_
    have hv := ball_volume_le hξ hR
    have hS : 0 ≤ (A.card : ℝ) * B.card := by positivity
    calc (A.card : ℝ) * B.card * (volume {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R}).toReal
        ≤ (A.card : ℝ) * B.card * (R / (Real.pi * ξ)) ^ 6 := mul_le_mul_of_nonneg_left hv hS
      _ = _ := by
        rw [div_pow, mul_pow]
        field_simp

/-! ### Continuity and small values of the susceptibility -/

theorem chiReal_eq_cluster_integral {L : ℕ} {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

theorem analyticOnNhd_chiReal (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L)
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  let U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hAnalytic : AnalyticOnNhd ℝ
      (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal)) U := by
    have heq : U = {b : ℝ | 0 < b ∧
        (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
          (Bridge.boxKernel L) 0} := by
      ext b
      simp only [U, Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
      rfl
    rw [heq]
    simpa only [pow_one] using
      (PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
        (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) 1)
  exact hAnalytic.congr hU (fun b hb => (chiReal_eq_cluster_integral hb.2).symm)

theorem rowSum_boxKernel_le {L : ℕ} (hL : 1 ≤ L) (v : Fin 6 → ℤ) :
    PercLib.Percolation.Bond.rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v ≤ 1 := by
  open PercLib.Percolation.Bond in
  classical
  rw [rowSum_def]
  have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
    (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
  calc
    (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
        ≤ ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
          tsum_le_tsum fun w => by
            split_ifs <;> simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
    _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
    _ = 1 := by
      have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
          ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
      rw [ht, tsum_interaction_eq_one hL]
      simp

theorem chiReal_half_le {L : ℕ} (hL : 1 ≤ L) : chiReal L (1 / 2) ≤ 2 := by
  have h := PercLib.Percolation.Bond.chi_intensity_le (Bridge.boxKernel L) 1
    (rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
      rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
      simp [ENNReal.inv_lt_one]) 0
  have h2 : susceptibility L (1 / 2 : ℝ≥0) ≤ 2 := by
    rw [Bridge.susceptibility_eq_chi]
    refine h.trans ?_
    rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
    simp
  have e : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have h3 : chiReal L (1 / 2) = (susceptibility L (1 / 2 : ℝ≥0)).toReal := by
    rw [chiReal, e]
  rw [h3]
  simpa using ENNReal.toReal_mono (by simp) h2

theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : susceptibility L b ≠ ⊤) : flowTime L a ≤ flowTime L b := by
  rw [flowTime_coe, flowTime_coe]
  have ha := (ne_top_of_le_ne_top hb (susceptibility_mono L hab))
  exact Real.log_le_log (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_susceptibility L a)).ne'
    ha) (ENNReal.toReal_mono hb (susceptibility_mono L hab))

theorem flowTime_mono_real {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have := time_mono (L := L) (a := a.toNNReal) (b := b.toNNReal)
    (Real.toNNReal_le_toNNReal hab) (susceptibility_lt_top hb).ne
  rwa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans hab)] at this

theorem one_le_entryS0 {L : ℕ} (hL : 1 ≤ L) : 1 ≤ entryS0 L := by
  have := one_le_entryR hL
  rw [entryS0]
  nlinarith

theorem flowTime_half_lt {L : ℕ} (hL : 1 ≤ L) : flowTime L (1 / 2) < 1 := by
  have h1 : 1 ≤ chiReal L (1 / 2) := by
    have e : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by norm_num)]
      norm_num
    have hfin : susceptibility L (1 / 2 : ℝ≥0) ≠ ⊤ := by
      have h := PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1
        (rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
          rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
          simp [ENNReal.inv_lt_one]) 0
      rw [Bridge.susceptibility_eq_chi]
      exact h.ne
    rw [chiReal, e]
    have := ENNReal.toReal_mono hfin (one_le_susceptibility L (1 / 2 : ℝ≥0))
    simpa using this
  rw [flowTime]
  calc Real.log (chiReal L (1 / 2)) ≤ Real.log 2 :=
        Real.log_le_log (by linarith) (chiReal_half_le hL)
    _ < 1 := by have := Real.log_two_lt_d9; linarith

theorem exists_entry_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) :
    ∃ b0 : ℝ, 1 / 2 ≤ b0 ∧ b0 ≤ β ∧ flowTime L b0 = entryS0 L := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hhalf : (1 / 2 : ℝ) ≤ β := by
    by_contra h
    rw [not_le] at h
    have hfin : susceptibility L (1 / 2 : ℝ≥0) ≠ ⊤ := by
      have h := PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1
        (rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
          rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
          simp [ENNReal.inv_lt_one]) 0
      rw [Bridge.susceptibility_eq_chi]
      exact h.ne
    have hle : β ≤ (1 / 2 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact h.le
    have := time_mono (L := L) hle hfin
    have h2 := flowTime_half_lt hL
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; rfl
    rw [e] at this
    linarith [one_le_entryS0 hL]
  have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
    have han := (analyticOnNhd_chiReal L x ⟨hx0, hxc⟩).continuousAt
    exact (han.log (chiReal_pos hxc).ne').continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hhalf hcont
    (show entryS0 L ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
      ⟨by linarith [flowTime_half_lt hL, one_le_entryS0 hL], hs⟩)
  exact ⟨x, hx.1, hx.2, he⟩

/-- On the stopped history `λ` is at most its entry value, and `β ≥ 1/2`. -/
theorem lambda_le_of_stopped {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) :
    (1 / 2 : ℝ) ≤ β ∧ flowLambda L β ≤ c₀⁻¹ * entryJ L := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨b0, hb0h, hb0β, hb0t⟩ := exists_entry_time hL hβ hs
  have hs0 : 1 ≤ entryS0 L := one_le_entryS0 hL
  have hb0c : ENNReal.ofReal b0 < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb0β).trans_lt hβ'
  obtain ⟨hδ0, hδ5, hM, hpb⟩ := H.1
  have hent := H.2 ⟨b0, by linarith⟩ (lt_of_eq_of_lt (ENNReal.ofReal_coe_nnreal (p := (⟨b0, by linarith⟩ : ℝ≥0))).symm hb0c) (by
    change entryS0 L / 2 ≤ flowTime L b0
    rw [hb0t]; linarith) (by
    change flowTime L b0 ≤ entryS0 L
    rw [hb0t])
  have hlam0 : flowLambda L b0 ≤ c₀⁻¹ * entryJ L := hent.2.2.1
  have hneg : ∀ b ∈ Set.Icc b0 (β : ℝ), derivWithin (flowLambda L) (Set.Ici 0) b < 0 := by
    intro b hb
    have hb0 : 0 < b := by linarith [hb.1]
    have hbc : ENNReal.ofReal b < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
    have ht1 : entryS0 L / 2 ≤ flowTime L b := by
      have := flowTime_mono_real (L := L) (by linarith : 0 ≤ b0) hb.1 hbc
      linarith
    have ht2 : flowTime L b ≤ T :=
      (flowTime_mono_real hb0.le hb.2 hβ').trans hT
    have hx := (hpb b hb0.le hbc ht1 ht2).2.2.1
    have hlpos := flowLambda_pos hL hb0 hbc
    by_contra hge
    rw [not_lt] at hge
    have hGχ : 0 ≤ flowG L b * chiReal L b :=
      mul_nonneg (flowG_nonneg hbc) (chiReal_pos hbc).le
    have hx0 : 0 ≤ timeDeriv L (flowLambda L) b := by
      rw [timeDeriv_eq _ hb0.le hbc]
      exact div_nonneg hge hGχ
    have := (abs_le.mp hx).2
    have h3 : 0 ≤ timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 := by positivity
    norm_num at hδ5
    linarith
  have hdiff : ∀ b ∈ Set.Icc b0 (β : ℝ), DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) b :=
    fun b hb => differentiableWithinAt_of_derivWithin_ne_zero (hneg b hb).ne
  have hanti : AntitoneOn (flowLambda L) (Set.Icc b0 (β : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro b hb
      exact (hdiff b hb).continuousWithinAt.mono (fun y hy => by
        have : (0 : ℝ) ≤ y := by linarith [hy.1]
        exact this)
    · intro b hb
      rw [interior_Icc] at hb
      have hb0 : 0 < b := by linarith [hb.1]
      exact ((hdiff b ⟨hb.1.le, hb.2.le⟩).differentiableAt (Ici_mem_nhds hb0)).differentiableWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      have hb0 : 0 < b := by linarith [hb.1]
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hb0)]
      exact (hneg b ⟨hb.1.le, hb.2.le⟩).le
  refine ⟨by exact_mod_cast hb0h.trans hb0β, ?_⟩
  exact (hanti ⟨le_rfl, hb0β⟩ ⟨hb0β, le_rfl⟩ hb0β).trans hlam0

/-! ### The scalar estimates -/

theorem cap_le (C C4 d χ ξ ζ a b : ℝ) (hC : 0 ≤ C) (hC4 : 0 < C4) (hd : 0 < d) (hχ : 0 < χ)
    (hξ : 0 < ξ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ ζ * d ^ (-(1 / 100) : ℝ))
    (hB : b ≤ ζ * d ^ (-(1 / 100) : ℝ)) (hdef : d = C4 * (ζ ^ 2 / (χ * ξ ^ 6))) :
    C * a * b * (d ^ (-(1 / 12) : ℝ)) ^ 6 / ξ ^ 6 ≤ C / C4 * χ * d ^ (1 / 2 - 1 / 50 : ℝ) := by
  have hp : 0 < d ^ (-(1 / 100) : ℝ) := Real.rpow_pos_of_pos hd _
  have hab : a * b ≤ (ζ * d ^ (-(1 / 100) : ℝ)) * (ζ * d ^ (-(1 / 100) : ℝ)) :=
    mul_le_mul hA hB hb (ha.trans hA)
  have hpp : d ^ (-(1 / 100) : ℝ) * d ^ (-(1 / 100) : ℝ) = d ^ (-(1 / 50) : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  have hR : (d ^ (-(1 / 12) : ℝ)) ^ 6 = d ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
  have hζ : ζ ^ 2 / ξ ^ 6 = d * χ / C4 := by
    have : ζ ^ 2 = d * (χ * ξ ^ 6) / C4 := by
      rw [hdef]; field_simp
    rw [this]; field_simp
  have hmain : d * d ^ (-(1 / 50) : ℝ) * d ^ (-(1 / 2) : ℝ) = d ^ (1 / 2 - 1 / 50 : ℝ) := by
    have h1 : d * d ^ (-(1 / 50) : ℝ) * d ^ (-(1 / 2) : ℝ) =
        d ^ (1 : ℝ) * d ^ (-(1 / 50) : ℝ) * d ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hd, ← Real.rpow_add hd]; norm_num
  have hx : 0 ≤ d ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hd _).le
  have hξ6 : 0 < ξ ^ 6 := by positivity
  calc C * a * b * (d ^ (-(1 / 12) : ℝ)) ^ 6 / ξ ^ 6
      = C * (a * b) * d ^ (-(1 / 2) : ℝ) / ξ ^ 6 := by rw [hR]; ring
    _ ≤ C * ((ζ * d ^ (-(1 / 100) : ℝ)) * (ζ * d ^ (-(1 / 100) : ℝ))) * d ^ (-(1 / 2) : ℝ) / ξ ^ 6 := by
        gcongr
    _ = C * (ζ ^ 2 / ξ ^ 6) * (d ^ (-(1 / 100) : ℝ) * d ^ (-(1 / 100) : ℝ)) * d ^ (-(1 / 2) : ℝ) := by
        ring
    _ = C / C4 * χ * (d * d ^ (-(1 / 50) : ℝ) * d ^ (-(1 / 2) : ℝ)) := by
        rw [hζ, hpp]; field_simp
    _ = _ := by rw [hmain]

theorem rpow_half_mul (g : ℝ) (hg : 0 < g) : g ^ (1 / 2 : ℝ) * g = g ^ (3 / 2 : ℝ) := by
  calc g ^ (1 / 2 : ℝ) * g = g ^ (1 / 2 : ℝ) * g ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hg]; norm_num

theorem strict_cap (c C' G d χ δ : ℝ) (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1)
    (hχ : 0 < χ) (hδ : δ ≤ 1e-8) (hG : c * d ^ (2 / 7 + 8 * δ) ≤ G)
    (hsmall : C' * d ^ (1 / 50 : ℝ) ≤ c ^ (3 / 2 : ℝ) / 4) :
    C' * χ * d ^ (1 / 2 - 1 / 50 : ℝ) < Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ / 2 := by
  have hg0 : 0 < c * d ^ (2 / 7 + 8 * δ) := mul_pos hc (Real.rpow_pos_of_pos hd _)
  have hGpos : 0 < G := hg0.trans_le hG
  have h1 : c ^ (3 / 2 : ℝ) * d ^ ((2 / 7 + 8 * δ) * (3 / 2)) ≤ Real.sqrt G * G := by
    have h := mul_le_mul (Real.sqrt_le_sqrt hG) hG hg0.le (Real.sqrt_nonneg _)
    refine le_trans (le_of_eq ?_) h
    rw [Real.sqrt_eq_rpow]
    rw [rpow_half_mul _ hg0, Real.mul_rpow hc.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le]
  have h2 : d ^ (0.46 : ℝ) ≤ d ^ ((2 / 7 + 8 * δ) * (3 / 2) + 1 / 40 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num; linarith)
  have h3 : d ^ (1 / 2 - 1 / 50 : ℝ) = d ^ (1 / 50 : ℝ) * d ^ (0.46 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  have h4 : d ^ ((2 / 7 + 8 * δ) * (3 / 2) + 1 / 40 : ℝ) =
      d ^ ((2 / 7 + 8 * δ) * (3 / 2)) * d ^ (1 / 40 : ℝ) := Real.rpow_add hd _ _
  have hc32 : 0 < c ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  have hd46 : 0 < d ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hd _
  have hdd : 0 < d ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hd _
  have e1 : C' * d ^ (1 / 2 - 1 / 50 : ℝ) < c ^ (3 / 2 : ℝ) / 2 * d ^ (0.46 : ℝ) := by
    rw [h3, ← mul_assoc]
    calc C' * d ^ (1 / 50 : ℝ) * d ^ (0.46 : ℝ) ≤ c ^ (3 / 2 : ℝ) / 4 * d ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall hd46.le
      _ < _ := by nlinarith
  have e2 : c ^ (3 / 2 : ℝ) / 2 * d ^ (0.46 : ℝ) ≤
      Real.sqrt G * d ^ (1 / 40 : ℝ) * G / 2 := by
    calc c ^ (3 / 2 : ℝ) / 2 * d ^ (0.46 : ℝ)
        ≤ c ^ (3 / 2 : ℝ) / 2 * d ^ ((2 / 7 + 8 * δ) * (3 / 2) + 1 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (c ^ (3 / 2 : ℝ) * d ^ ((2 / 7 + 8 * δ) * (3 / 2))) * d ^ (1 / 40 : ℝ) / 2 := by
          rw [h4]; ring
      _ ≤ (Real.sqrt G * G) * d ^ (1 / 40 : ℝ) / 2 := by gcongr
      _ = _ := by ring
  calc C' * χ * d ^ (1 / 2 - 1 / 50 : ℝ) = χ * (C' * d ^ (1 / 2 - 1 / 50 : ℝ)) := by ring
    _ < χ * (Real.sqrt G * d ^ (1 / 40 : ℝ) * G / 2) :=
        mul_lt_mul_of_pos_left (e1.trans_le e2) hχ
    _ = _ := by ring

theorem pointwise_cap (Wx : ℝ) (low : ℂ) (T : ℝ) (hT : 0 < T) (hlow : ‖low‖ < T / 2) :
    (if T < Wx then Wx else 0) ≤ 4 * ‖(Wx : ℂ) - low‖ ^ 2 / T := by
  by_cases h : T < Wx
  · simp only [h, ↓reduceIte]
    rw [le_div_iff₀ hT]
    have h1 : ‖(Wx : ℂ)‖ - ‖low‖ ≤ ‖(Wx : ℂ) - low‖ := norm_sub_norm_le _ _
    have h2 : ‖(Wx : ℂ)‖ = Wx := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hT.le.trans h.le)]
    have h3 : Wx / 2 ≤ ‖(Wx : ℂ) - low‖ := by linarith
    have h4 : (Wx / 2) ^ 2 ≤ ‖(Wx : ℂ) - low‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) h3 2
    nlinarith
  · simp only [h, ↓reduceIte]
    positivity

theorem stopped_facts {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (1 / 2 : ℝ) ≤ β) :
    0 < chiReal L β ∧ 0 < flowLambda L β ∧ 0 < corrLength L β ∧
      flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ0 : (0 : ℝ) < β := by linarith
  have hχ := chiReal_pos hβ'
  have hS := flowS_pos hL hβ0 hβ'
  have hxdef : flowS L β = xiSqReal L β / chiReal L β := rfl
  have hx : 0 < xiSqReal L β := by
    rw [hxdef] at hS
    exact (div_pos_iff_of_pos_right hχ).mp hS
  have hξ : corrLength L β ^ 2 = xiSqReal L β :=
    Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨hχ, flowLambda_pos hL hβ0 hβ', Real.sqrt_pos.mpr hx, ?_⟩
  have h6 : corrLength L β ^ 6 = xiSqReal L β ^ 3 := by
    rw [← hξ]; ring
  rw [h6]
  unfold flowLambda flowV flowS
  field_simp

theorem entryJ_le {L : ℕ} (hL : 1 ≤ L) : entryJ L ≤ 1 / (2 * L) := by
  have h1 : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
  have h2 : (0 : ℝ) < 2 * L := by positivity
  unfold entryJ
  rw [one_div]
  exact inv_anti₀ h2 h1

theorem exists_entryJ_small {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → 1 ≤ L → c₀⁻¹ * entryJ L ≤ η := by
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (c₀⁻¹ / η)
  refine ⟨L₁, fun L hL hL1 => ?_⟩
  have hLr : (L₁ : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have h1 : c₀⁻¹ ≤ η * L := by
    have := (div_le_iff₀ hη).mp (hL₁.trans hLr)
    linarith
  calc c₀⁻¹ * entryJ L ≤ c₀⁻¹ * (1 / (2 * L)) :=
        mul_le_mul_of_nonneg_left (entryJ_le hL1) (by positivity)
    _ = c₀⁻¹ / (2 * L) := by ring
    _ ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

end Auxiliary269

/-- Conditional on the scale exponent bound. -/
theorem large_contact_low_frequency_cap_of_inputs
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ →
      c₀ ≤ 1 → δ ≤ 1e-8 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let R := d ^ (-(1/12) : ℝ)
        let ℓ := Real.sqrt G * d ^ (1/40 : ℝ)
        ∀ A B : Finset (Fin 6 → ℤ), (A.card : ℝ) ≤ ζ * d ^ (-(1/100) : ℝ) →
          (B.card : ℝ) ≤ ζ * d ^ (-(1/100) : ℝ) →
          let W (x : Fin 6 → ℤ) := (mergeRate L A (B.image (· + x))).toReal
          let fourierW (θ : UnitAddTorus (Fin 6)) := ∑' z, (W z : ℂ) * mFourier z θ
          (∀ θ, Summable (fun z => (W z : ℂ) * mFourier z θ)) ∧
          ∀ x : Fin 6 → ℤ,
            let ball := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R}
            let low := ∫ θ in ball, fourierW θ * conj (mFourier x θ)
            IntegrableOn (fun θ => fourierW θ * conj (mFourier x θ)) ball ∧
            ‖low‖ ≤ C * A.card * B.card * R ^ 6 / ξ ^ 6 ∧
            C * A.card * B.card * R ^ 6 / ξ ^ 6 ≤ C' * χ * d ^ (1/2 - 1/50 : ℝ) ∧
            C' * χ * d ^ (1/2 - 1/50 : ℝ) < ℓ * G * χ / 2 ∧
            (if ℓ * G * χ < W x then W x else 0) ≤
              4 * ‖(W x : ℂ) - low‖ ^ 2 / (ℓ * G * χ) := by
  obtain ⟨c, hc, Lc, hLc⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hCpos : 0 < (Real.pi ^ 6)⁻¹ := by positivity
  have hC'pos : 0 < (Real.pi ^ 6)⁻¹ / continuumC4 := div_pos hCpos hC4
  set C' : ℝ := (Real.pi ^ 6)⁻¹ / continuumC4 with hC'
  have hc32 : 0 < c ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  set x0 : ℝ := c ^ (3 / 2 : ℝ) / (4 * C') with hx0
  have hx0pos : 0 < x0 := by positivity
  have hη : 0 < min 1 (x0 ^ 50) := lt_min one_pos (by positivity)
  obtain ⟨L1, hL1⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  refine ⟨(Real.pi ^ 6)⁻¹, C', hCpos, hC'pos, max (max Lc L1) 1, ?_⟩
  intro L hL T hEH β hβ hs hT
  have hL1' : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLc' : Lc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1'' : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  obtain ⟨hb, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1' hEH hβ hs hT
  obtain ⟨hχ, hd, hξ, hdef⟩ := Auxiliary269.stopped_facts hL1' hβ hb
  have hdη : flowLambda L β ≤ min 1 (x0 ^ 50) := hlam.trans (hL1 L hL1'' hL1')
  have hG := hLc L hLc' T hEH β hβ hs hT
  intro G χ d ξ ζ R ℓ A B hA hB W fourierW
  have hd1 : d ≤ 1 := hdη.trans (min_le_left _ _)
  have hGpos : 0 < G := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hd _)) hG
  have hsmall : C' * d ^ (1 / 50 : ℝ) ≤ c ^ (3 / 2 : ℝ) / 4 := by
    have h1 : d ^ (1 / 50 : ℝ) ≤ (x0 ^ 50) ^ (1 / 50 : ℝ) :=
      Real.rpow_le_rpow hd.le (hdη.trans (min_le_right _ _)) (by norm_num)
    have h2 : (x0 ^ 50) ^ (1 / 50 : ℝ) = x0 := by
      have := Real.pow_rpow_inv_natCast hx0pos.le (n := 50) (by norm_num)
      simpa using this
    rw [h2] at h1
    calc C' * d ^ (1 / 50 : ℝ) ≤ C' * x0 := mul_le_mul_of_nonneg_left h1 hC'pos.le
      _ = c ^ (3 / 2 : ℝ) / 4 := by rw [hx0]; field_simp
  have hstrict : C' * χ * d ^ (1 / 2 - 1 / 50 : ℝ) < ℓ * G * χ / 2 :=
    Auxiliary269.strict_cap c C' G d χ δ hc hd hd1 hχ hδ hG hsmall
  have hW : ∀ y, W y = ∑ a ∈ A, ∑ b ∈ B, interaction L (b + y - a) :=
    fun y => Auxiliary269.mergeRate_toReal_eq L A B y
  have hR : 0 ≤ R := (Real.rpow_pos_of_pos hd _).le
  have hT0 : 0 < ℓ * G * χ := by
    have : 0 < ℓ := mul_pos (Real.sqrt_pos.mpr hGpos) (Real.rpow_pos_of_pos hd _)
    positivity
  refine ⟨(Auxiliary269.low_bound hL1' A B W hW hξ hR 0).1, fun x => ?_⟩
  obtain ⟨_, hint, hlow⟩ := Auxiliary269.low_bound hL1' A B W hW hξ hR x
  have hcap : (Real.pi ^ 6)⁻¹ * A.card * B.card * R ^ 6 / ξ ^ 6 ≤ C' * χ * d ^ (1 / 2 - 1 / 50 : ℝ) :=
    Auxiliary269.cap_le _ _ d χ ξ ζ _ _ hCpos.le hC4 hd hχ hξ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hA hB hdef
  refine ⟨hint, hlow, hcap, hstrict, ?_⟩
  exact Auxiliary269.pointwise_cap (W x) _ (ℓ * G * χ) hT0 (lt_of_le_of_lt (hlow.trans hcap) hstrict)

end Z6

end
