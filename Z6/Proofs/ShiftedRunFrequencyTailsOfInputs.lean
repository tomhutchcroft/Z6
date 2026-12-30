module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Shifted frequency tails for the phased trace (conditional on five inputs)

Conditional on the four input statements.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2125
namespace ShiftedRunFrequencyTails
open Auxiliary1208 (Freq Site Shape prob volume_sum)

variable {L : ℕ} {β : ℝ≥0}

noncomputable section

@[expose] def term (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) (z : Site) : ℂ :=
  mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

@[expose] def energy (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℝ≥0∞ :=
  ∑' A : Shape, ∑' C : Shape, prob L β A * prob L β C * ‖∑' z, term L β θ A C z‖ₑ ^ 2

theorem term_summable (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (A C : Shape) : Summable (term L β θ A C) := by
  unfold term
  apply Summable.div_const
  apply Summable.of_eNorm
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_
    (Auxiliary93.kernel_shift_majorant hL hb A.val C.val))
  refine tsum_le_tsum fun z => ?_
  rw [eNorm_mul, ← ofReal_norm (mFourier z θ), Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one,
    one_mul, Auxiliary257.finset_vadd_eq_image, Auxiliary257.markedContactKernel_one]
  exact le_rfl

theorem energy_measurable (L : ℕ) (β : ℝ≥0) : Measurable (energy L β) := by
  unfold energy
  refine Measurable.tsum fun A => Measurable.tsum fun C =>
    measurable_const.mul (Measurable.pow_const (Measurable.eNorm ?_) _)
  refine Measurable.tsum fun z => ?_
  unfold term
  exact ((mFourier z).continuous.measurable.mul_const _).div_const _

theorem energy_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    energy L β θ = volumeBiased L β (finLift fun A =>
      volumeBiased L β (finLift fun C =>
        ‖(∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A
          (C.image (· + z))) / ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2)) := by
  rw [volume_sum hb]
  refine tsum_congr fun A => ?_
  rw [finLift_coe, volume_sum hb, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  simp only [finLift_coe, term, Auxiliary257.finset_vadd_eq_image, tsum_div_const, mul_assoc]

@[expose] def shift (k θ : Freq) (t : Bool) : Freq := if t then θ + k else θ

theorem integral_shift (k : Freq) (a : Bool) (E : Freq → ℝ≥0∞) :
    (∫⁻ θ, E (shift k θ a) ∂nuMeasure L β) = ∫⁻ θ, E θ ∂nuMeasure L β := by
  cases a
  · rfl
  · unfold nuMeasure
    simp only [shift, ↓reduceIte, lintegral_smul_measure, lintegral_add_right_eq_self]

private theorem cross_le (x y : ℝ≥0∞) :
    x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ x + y := by
  rw [← Auxiliary435.half_sq (x + y), sq]
  exact mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (by norm_num))
    (ENNReal.rpow_le_rpow le_add_self (by norm_num))

theorem shifted_integral {E op : Freq → ℝ≥0∞} (hm : Measurable E)
    {B D : ℝ≥0∞} (hD : D ≠ ⊤) (hE : (∫⁻ θ, E θ ∂nuMeasure L β) ≤ B)
    (k : Freq) {U : Set Freq} (hU : MeasurableSet U)
    (hop : ∀ θ ∈ U, op θ ≤ D ∧ op (θ + k) ≤ D)
    (n : ℕ) (s : Fin n → Bool) (a b : Bool) :
    (∫⁻ θ in U, E (shift k θ a) ^ (1 / 2 : ℝ) * E (shift k θ b) ^ (1 / 2 : ℝ) *
      ∏ j, op (shift k θ (s j)) ∂nuMeasure L β) ≤ (B + B) * D ^ n := by
  have ha : Measurable fun θ => E (shift k θ a) := by
    cases a
    · exact hm
    · exact hm.comp (measurable_id.add_const k)
  calc
    _ ≤ ∫⁻ θ in U, (E (shift k θ a) + E (shift k θ b)) * D ^ n ∂nuMeasure L β := by
      apply setLIntegral_mono' hU
      intro θ hθ
      refine mul_le_mul' (cross_le _ _) ?_
      have h (j : Fin n) : op (shift k θ (s j)) ≤ D := by
        cases hsj : s j
        · exact (hop θ hθ).1
        · exact (hop θ hθ).2
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun j _ => h j)
    _ ≤ ∫⁻ θ, (E (shift k θ a) + E (shift k θ b)) * D ^ n ∂nuMeasure L β :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top hD), lintegral_add_left ha,
        integral_shift, integral_shift]
      exact mul_le_mul_left (add_le_add hE hE) _

private theorem cost {d c g B D : ℝ} {n m : ℕ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hc : 0 < c) (hg : c * d ^ (0.287 : ℝ) ≤ g) (hB : 0 < B) (hD : 1 ≤ D)
    (hn : 350 ≤ n) (hm : n ≤ m) :
    ENNReal.ofReal (d ^ (-2 / 28800 : ℝ)) *
      ((ENNReal.ofReal (B / g ^ 4) + ENNReal.ofReal (B / g ^ 4)) *
        ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)) ^ n) ≤
    ENNReal.ofReal ((2 * B / c ^ 4 * D ^ m) * d ^ (1 / 100 : ℝ)) := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hg₀ : 0 < g := lt_of_lt_of_le (by positivity) hg
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul, ← mul_div_assoc, mul_pow]
  calc
    _ ≤ d ^ (-2 / 28800 : ℝ) *
        (2 * B / (c * d ^ (0.287 : ℝ)) ^ 4 * (D ^ m * (d ^ (1 / 288 : ℝ)) ^ n)) := by
      gcongr
    _ = 2 * B / c ^ 4 * D ^ m *
        d ^ (-2 / 28800 + 1 / 288 * (n : ℝ) - 0.287 * 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
        Real.rpow_sub hd, Real.rpow_add hd]
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
      have hn' : (350 : ℝ) ≤ n := by exact_mod_cast hn
      linarith

private theorem psi_comparison {C : ℝ} (hC : 2 ≤ C)
    (p k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ ≤ 1) :
    profilePsi p / C ≤ profilePsi (p + k) ∧ profilePsi (p + k) ≤ C * profilePsi p := by
  have hc : 0 < C := by linarith
  have h (x y : EuclideanSpace ℝ (Fin 6)) (hxy : ‖y‖ ≤ ‖x‖ + 1) :
      profilePsi x ≤ C * profilePsi y := by
    unfold profilePsi
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans (b := 2 * (1 + ‖x‖ ^ 2 / 12)) ?_
      (mul_le_mul_of_nonneg_right hC (by positivity))
    nlinarith [sq_nonneg (‖x‖ - 1), pow_le_pow_left₀ (norm_nonneg y) hxy 2]
  constructor
  · rw [div_le_iff₀ hc, mul_comm]
    exact h p _ (by linarith [norm_add_le p k])
  · exact h _ p (by simpa using (norm_sub_le (p + k) k).trans (add_le_add le_rfl hk))

private theorem freq_add (θ θ' : Freq) :
    torusFreqNorm (θ + θ') ≤ torusFreqNorm θ + torusFreqNorm θ' := by
  unfold torusFreqNorm
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ i‖)
  let b : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ' i‖)
  have h := norm_add_le a b
  simp only [EuclideanSpace.norm_eq, a, b, PiLp.add_apply, Real.norm_eq_abs, abs_norm, sq_abs] at h
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) h
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

private theorem freq_shift {ξ : ℝ} (hξ : 0 < ξ) (p k : Freq)
    (hk : torusFreqNorm k * ξ ≤ 1) :
    torusFreqNorm (p + k) * ξ ≤ torusFreqNorm p * ξ + 1 ∧
    torusFreqNorm p * ξ ≤ torusFreqNorm (p + k) * ξ + 1 := by
  have h (u v : Freq) (hv : torusFreqNorm v * ξ ≤ 1) :
      torusFreqNorm (u + v) * ξ ≤ torusFreqNorm u * ξ + 1 := by
    refine (mul_le_mul_of_nonneg_right (freq_add u v) hξ.le).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl hv
  have hneg : torusFreqNorm (-k) = torusFreqNorm k := by simp [torusFreqNorm]
  exact ⟨h p k hk, by simpa using h (p + k) (-k) (by rwa [hneg])⟩

private theorem radii {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (h : d ≤ (1 / 2 : ℝ) ^ (1000000 : ℝ)) :
    2 ≤ d ^ (-0.000001 : ℝ) ∧ 2 ≤ d ^ (-1 / 128 : ℝ) := by
  have hi : 2 ≤ d ^ (-0.000001 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos hd h (by norm_num : (-0.000001 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by norm_num), show (1000000 : ℝ) * -0.000001 = -1 by norm_num,
      Real.rpow_neg_one] at hh
    simpa using hh
  exact ⟨hi, hi.trans (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num))⟩

private theorem annular_decay {d x : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (hx : d ^ (-1 / 128 : ℝ) / 2 ≤ x) :
    (1 / (1 + x ^ 2 / 12)) ^ 2 ≤ 2304 * d ^ (1 / 288 : ℝ) := by
  have hl : 0 < d ^ (-1 / 128 : ℝ) / 2 := by positivity
  have hh : 1 / (1 + x ^ 2 / 12) ≤ 48 / (d ^ (-1 / 128 : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hl.le hx 2]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [div_pow, ← pow_mul, ← Real.rpow_mul_natCast hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le,
    show (48 : ℝ) ^ 2 = 2304 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num))
    (by norm_num)

open Auxiliary265 (nsq nsq_const_mul nsq_add_le)

theorem block_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Freq)
    {r : ℝ} (hψ : F22.psiAtFrequency L β k ^ 2 ≤ r)
    (he : F22.operatorProfileError L β k ≤ ENNReal.ofReal r) :
    F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
      ENNReal.ofReal (2 * r) := by
  let B := markedBlock L β (fun _ _ _ _ => 1)
  let a := F22.psiAtFrequency L β k ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  refine iSup_le fun f => iSup_le fun hf => ?_
  let u := markProjection L β k f.1
  have hf' : nsq L β f.1 ≤ 1 := by
    rw [← Auxiliary435.half_sq (nsq L β f.1)]
    change nsq L β f.1 ^ (1 / 2 : ℝ) ≤ 1 at hf
    simpa only [one_pow] using pow_le_pow_left' hf 2
  have hu : nsq L β u ≤ 1 := Auxiliary435.projection_bound hL hb k _ hf'
  have hs : nsq L β (a • u) ≤ ENNReal.ofReal r ^ 2 := by
    simp only [Pi.smul_def, Complex.real_smul]
    rw [nsq_const_mul hb]
    refine (mul_le_of_le_one_right' hu).trans (pow_le_pow_left' ?_ 2)
    change ‖(a : ℂ)‖ₑ ≤ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha]
    exact ENNReal.ofReal_le_ofReal hψ
  have hferr : nsq L β (B f.1 - a • u) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal r := by
    unfold F22.operatorProfileError F22.clusterOperatorNorm at he
    refine le_trans ?_ he
    refine le_iSup_of_le f ?_
    refine le_iSup_of_le hf ?_
    exact le_rfl
  have hsq := pow_le_pow_left' hferr 2
  rw [Auxiliary435.half_sq] at hsq
  apply Auxiliary435.of_sq_le
  change (nsq L β (B f.1) ^ (1 / 2 : ℝ)) ^ 2 ≤ _
  rw [Auxiliary435.half_sq]
  have hadd : nsq L β (B f.1) ≤ 2 * nsq L β (B f.1 - a • u) + 2 * nsq L β (a • u) := by
    simpa only [Pi.sub_apply, sub_add_cancel] using nsq_add_le hb (B f.1 - a • u) (a • u)
  refine hadd.trans ((add_le_add (mul_le_mul_right hsq 2) (mul_le_mul_right hs 2)).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

theorem annular_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {d A B : ℝ}
    (hd : 0 < d) (h1 : d ≤ 1)
    (hin : ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      F22.operatorProfileError L β k ≤ ENNReal.ofReal (A * d ^ (1 / 288 : ℝ)))
    (hout : ∀ k, d ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (B * d ^ (1 / 288 : ℝ)))
    (k : Freq) (hk : d ^ (-1 / 128 : ℝ) / 2 ≤ torusFreqNorm k * corrLength L β) :
    F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
      ENNReal.ofReal (max (2 * max 2304 A) B * d ^ (1 / 288 : ℝ)) := by
  rcases le_or_gt (torusFreqNorm k * corrLength L β) (d ^ (-(1 / 128 : ℝ))) with h | h
  · have hψ : F22.psiAtFrequency L β k ^ 2 ≤ max 2304 A * d ^ (1 / 288 : ℝ) := by
      unfold F22.psiAtFrequency profilePsi
      have hn (x : ℝ) : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ =
          ‖x‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 x
      rw [hn, Real.norm_eq_abs, sq_abs]
      exact (annular_decay hd h1 hk).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have he := (hin k (h.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 2304 A) (by positivity)))
    refine (block_bound hL hb k hψ he).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact (hout k h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

@[expose] def op (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ⨆ (v : clusterHilbert L β θ) (_ : Auxiliary1208.sq L β v.val ≤ 1),
    (Auxiliary1208.sq L β (markedBlock L β (fun _ _ _ _ => 1) v.val)) ^ (1 / 2 : ℝ)

theorem op_eq (L : ℕ) (β : ℝ≥0) (θ : Freq) :
    op L β θ = F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) := by
  have hu (r : ℝ≥0∞) : (r ^ (1 / 2 : ℝ) ≤ 1) = (r ≤ 1) := by
    apply propext
    refine ⟨fun h => ?_, fun h => ENNReal.rpow_le_one h (by norm_num)⟩
    simpa only [Auxiliary435.half_sq, one_pow] using pow_le_pow_left' h 2
  simp only [F22.clusterOperatorNorm, op, Auxiliary1208.sq, hu]

/-- A single pointwise estimate suffices on the frequencies reached by translating
the exterior by at most one scaled unit. -/
@[expose] def Exterior (L : ℕ) (β : ℝ≥0) (D : ℝ) : Prop :=
  ∀ p k : Freq, torusFreqNorm k * corrLength L β ≤ 1 →
    flowLambda L β ^ (-1 / 128 : ℝ) < torusFreqNorm p * corrLength L β →
    op L β (p + k) ≤ ENNReal.ofReal (D * flowLambda L β ^ (1 / 288 : ℝ))

theorem Exterior.mono {D R : ℝ} (hd : 0 < flowLambda L β) (hD : D ≤ R) (h : Exterior L β D) :
    Exterior L β R := fun p k hk hp => (h p k hk hp).trans
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (by positivity)))

theorem Exterior.pair {D : ℝ} (h : Exterior L β D) (k : Freq)
    (hk : torusFreqNorm k * corrLength L β ≤ 1) (p : Freq)
    (hp : flowLambda L β ^ (-1 / 128 : ℝ) < torusFreqNorm p * corrLength L β) :
    op L β p ≤ ENNReal.ofReal (D * flowLambda L β ^ (1 / 288 : ℝ)) ∧
    op L β (p + k) ≤ ENNReal.ofReal (D * flowLambda L β ^ (1 / 288 : ℝ)) :=
  ⟨by simpa only [add_zero] using h p 0 (by simp [torusFreqNorm]) hp, h p k hk hp⟩

end
end ShiftedRunFrequencyTails
end Auxiliary2125

open Auxiliary1208 (Freq Shape) in
open Auxiliary2125.ShiftedRunFrequencyTails in
set_option linter.unusedVariables false in
theorem shifted_run_frequency_tails_of_inputs
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_wide_ball_operator_tail : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
    (h_capped_alternating_trace_exterior : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := C₀ * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ))
    (h_leading_marked_trace_word : ∀ (m : ℕ) (_inst : NeZero m) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let pF := ∑' A : Sh, if good A.val then 0 else prob A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        (∀ θ ∈ ball, (∑' A : Sh, if good A.val then 0 else prob A * ‖u θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₀ * Ω) * pF ^ (1 / 2 : ℝ)) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let H := fun θ j (A C : Sh) => mark (a j) A * lead θ j A C
          let HQ := fun θ j (A C : Sh) => if good A ∧ good C then H θ j A C else 0
          let main := fun θ => ∏ j, scalar θ (a j) *
            (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let h := 2 * m - n - 2 * J.card
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧ Summable (wordTerm (HQ θ)) ∧
            (∀ j ∈ J, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧ tr (H θ) = main θ) ∧
          (∫⁻ θ in ball, ‖tr (HQ θ) - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (59 / 200 - 7 / 128 - (n : ℝ) / 28800)) ∧
          (∫⁻ θ in innerBall, ‖main θ - (model (w θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * (ε + lam ^ (0.00002 : ℝ))) ∧
          (∀ θ ∈ ball \ innerBall, ‖main θ‖ ≤ C₀ * profilePsi (w θ) ^ h) ∧
          (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) +
              (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (C₀ * Ω₀ ^ (6 - 2 * (h : ℝ))) ∧
          (∀ θ ∈ innerBall, ∀ k : ℕ, k ≤ 2 →
            ‖scalar θ k - (∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * (Z A : ℂ) ^ k * u θ A)‖ ≤
              C₀ * lam ^ P))
    (m : ℕ) (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
          (sq (B v.val)) ^ (1 / 2 : ℝ)
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let Ω₀ := lam ^ (-0.000001 : ℝ)
        let size := fun θ => torusFreqNorm θ * corrLength L β
        let hs := fun θ => (∑' (A : Sh) (C : Sh), prob A * prob C * ‖block θ A C‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ p k : EuclideanSpace ℝ (Fin 6), ‖k‖ ≤ 1 →
          profilePsi p / C₀ ≤ profilePsi (p + k) ∧ profilePsi (p + k) ≤ C₀ * profilePsi p) ∧
        ∀ k, size k ≤ 1 →
          (∀ p, size p ≤ Ω₀ / 2 → size p ≤ Ω₀ ∧ size (p + k) ≤ Ω₀) ∧
          (∀ p, Ω < size p → Ω / 2 ≤ size p ∧ Ω / 2 ≤ size (p + k) ∧
            op p ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) ∧
            op (p + k) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ))) ∧
          ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
            let freq := fun (θ : UnitAddTorus (Fin 6)) (t : Bool) => if t then θ + k else θ
            ENNReal.ofReal (lam ^ (-2 / 28800 : ℝ)) *
              (∫⁻ θ in {θ | Ω < size θ}, hs (freq θ a) * hs (freq θ b) *
                ∏ j, op (freq θ (s j)) ∂nuMeasure L β) ≤
                ENNReal.ofReal (C₀ * lam ^ (1 / 100 : ℝ)) := by
  obtain ⟨τe₀, hτ, hglob⟩ := h_global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨F, hF, Nf, hf⟩ := hglob τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨A, _, Na, ha⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨B, _, Nb, hB⟩ := h_wide_ball_operator_tail δ M c₀ K K' hδ hc₀ hc₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨c, hc, _, _, _, _, _, _, Ns, hscale⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  obtain ⟨Nj, hj⟩ := Auxiliary269.exists_entryJ_small hc₀
    (η := min 1 ((1 / 2 : ℝ) ^ (1000000 : ℝ))) (by positivity)
  let R := max 2 (max (2 * max 2304 A) B)
  let C := max R (2 * F / c ^ 4 * R ^ m)
  have hR : 2 ≤ R := le_max_left _ _
  have hC : R ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hR.trans hC),
    max (max Na Nb) (max Nf (max Ns (max Nj 1))), ?_⟩
  intro L hL T S β hb hs ht
  have H : EntryHistory L δ M c₀ K K' T := S.1
  have ho : EntryOperatorProfiles Cb CopAbs Klook Cop L := S.2.2.2.2.1
  have hcy : EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
    intro b hb hbs hbt
    obtain ⟨a, b', c, d, e, f, g, i⟩ := S.2.2.2.2.2.2.2 b hb hbs hbt
    exact ⟨a, b', c, d, e, f, g, fun n hn => i n (hn.trans (Nat.zero_le _))⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLa, hLb⟩, hLf, hLs, hLj, h1⟩ := hL
  obtain ⟨hh, hdj⟩ := Auxiliary269.lambda_le_of_stopped h1 H hb hs ht
  obtain ⟨_, hd, hξ, _⟩ := Auxiliary269.stopped_facts h1 hb hh
  obtain ⟨hd1, hd2⟩ := le_min_iff.mp (hdj.trans (hj L hLj h1))
  obtain ⟨hΩ₀, hΩ⟩ := radii hd hd1 hd2
  have hgeom (k : Freq) (hk : torusFreqNorm k * corrLength L β ≤ 1) (p : Freq)
      (hp : flowLambda L β ^ (-1 / 128 : ℝ) < torusFreqNorm p * corrLength L β) :
      flowLambda L β ^ (-1 / 128 : ℝ) / 2 ≤ torusFreqNorm p * corrLength L β ∧
      flowLambda L β ^ (-1 / 128 : ℝ) / 2 ≤ torusFreqNorm (p + k) * corrLength L β := by
    have h : torusFreqNorm p * corrLength L β ≤ torusFreqNorm (p + k) * corrLength L β + 1 :=
      (freq_shift hξ p k hk).2
    have hΩ' : 2 ≤ flowLambda L β ^ (-1 / 128 : ℝ) := hΩ
    constructor <;> linarith only [hΩ', hp, h]
  have he : Exterior L β R := by
    have hi := ha L hLa T H ho hcy β hb hs ht
    have ht' := hB L hLb T H ho hcy β hb hs ht
    apply Exterior.mono hd (le_max_right 2 _)
    intro p k hk hp
    rw [op_eq]
    exact annular_op h1 hb hd hd1 hi ht' (p + k) (hgeom k hk p hp).2
  have hsum : ∀ (θ : Freq) (A C : Shape), Summable (term L β θ A C) := term_summable h1 hb
  have hU : MeasurableSet {θ : Freq | flowLambda L β ^ (-1 / 128 : ℝ) <
      torusFreqNorm θ * corrLength L β} :=
    measurableSet_lt measurable_const (by unfold torusFreqNorm; fun_prop)
  have hE : (∫⁻ θ, energy L β θ ∂nuMeasure L β) ≤ ENNReal.ofReal (F / flowG L β ^ 4) := by
    simp_rw [energy_eq hb]
    exact (hf L hLf T S β hb hs ht).2
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [Auxiliary269.one_le_entryS0 h1, hs]
  have hg := ((hscale L hLs T H).2.2 β hb hhalf ht).2.2.2.1
  refine ⟨hsum, psi_comparison (hR.trans hC), ?_⟩
  intro k hk
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h : torusFreqNorm (p + k) * corrLength L β ≤ torusFreqNorm p * corrLength L β + 1 :=
      (freq_shift hξ p k hk).1
    have hΩ₀' : 2 ≤ flowLambda L β ^ (-0.000001 : ℝ) := hΩ₀
    constructor <;> linarith only [hΩ₀', hp, h]
  · intro p hp
    exact ⟨(hgeom k hk p hp).1, (hgeom k hk p hp).2, (he.mono hd hC).pair k hk p hp⟩
  · intro n s a b hn hm freq
    have hI := shifted_integral (energy_measurable L β) ENNReal.ofReal_ne_top hE k hU
      (he.pair k hk) n s a b
    refine (mul_le_mul_right hI _).trans ((cost hd hd1 hc hg hF
      (show 1 ≤ R by linarith only [hR]) hn (show n ≤ m by omega)).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Z6
