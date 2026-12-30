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

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2708
namespace ShiftedRunFrequencyTailsOnHistory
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

theorem cross_le (x y : ℝ≥0∞) :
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

theorem cost {d c g B D : ℝ} {n m : ℕ} (hd : 0 < d) (hd₁ : d ≤ 1)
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

theorem psi_comparison {C : ℝ} (hC : 2 ≤ C)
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

theorem freq_add (θ θ' : Freq) :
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

theorem freq_shift {ξ : ℝ} (hξ : 0 ≤ ξ) (p k : Freq)
    (hk : torusFreqNorm k * ξ ≤ 1) :
    torusFreqNorm (p + k) * ξ ≤ torusFreqNorm p * ξ + 1 ∧
    torusFreqNorm p * ξ ≤ torusFreqNorm (p + k) * ξ + 1 := by
  have h (u v : Freq) (hv : torusFreqNorm v * ξ ≤ 1) :
      torusFreqNorm (u + v) * ξ ≤ torusFreqNorm u * ξ + 1 := by
    refine (mul_le_mul_of_nonneg_right (freq_add u v) hξ).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl hv
  have hneg : torusFreqNorm (-k) = torusFreqNorm k := by simp [torusFreqNorm]
  exact ⟨h p k hk, by simpa using h (p + k) (-k) (by rwa [hneg])⟩

theorem radii {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (h : d ≤ (1 / 2 : ℝ) ^ (1000000 : ℝ)) :
    2 ≤ d ^ (-0.000001 : ℝ) ∧ 2 ≤ d ^ (-1 / 128 : ℝ) := by
  have hi : 2 ≤ d ^ (-0.000001 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos hd h (by norm_num : (-0.000001 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by norm_num), show (1000000 : ℝ) * -0.000001 = -1 by norm_num,
      Real.rpow_neg_one] at hh
    simpa using hh
  exact ⟨hi, hi.trans (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num))⟩

theorem annular_decay {d x : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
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

end
end ShiftedRunFrequencyTailsOnHistory
end Auxiliary2708
end Z6
