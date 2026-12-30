module

public import Mathlib
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Defs.Sec6
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux

/-! # Wide-ball trace comparison at a free small parameter -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2707

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary1208 (Freq Shape Mark)
open Auxiliary2974.WideBallTraceWordExpansion (Cov Op Bdd Kernel wt mask sandwich psi rate energy terms major
  cm rk mask_energy from_energy rank_energy en_diff psi_le)
open Classical
open scoped ComplexConjugate Pointwise
variable {m L : ℕ} [NeZero m] {β : ℝ≥0} {d : ℝ}
noncomputable section

private abbrev innerD (d : ℝ) := d ^ (-0.000001:ℝ) / 2
private abbrev wideD (d : ℝ) := d ^ (-1/128:ℝ)
private theorem major_boundD (hξ : 0 < corrLength L β) (hd : 0 < d)
    (hd1 : d ≤ 1) (p : Freq) (hp : position L β p ≤ wideD d) :
    psi L β p ^ 2 ≤ 24^4 * major L β p := by
  have h := Auxiliary2974.WideBallTraceWordExpansion.decay (X:=0) hξ hd hd1 p hp
  simp only [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero] at h
  exact le_of_mul_le_mul_right (h.trans_eq (by ring)) (Real.rpow_pos_of_pos hd _)

private theorem psi_annulusD (hd : 0 < d) (p : Freq)
    (hp : innerD d ≤ position L β p) :
    psi L β p ≤ 2304 * d ^ (0.000004:ℝ) := by
  let x := position L β p
  have h : 1 / (1 + x ^ 2 / 12) ≤ 48 / (d ^ (-0.000001 : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := pow_le_pow_left₀ (by unfold innerD; positivity) hp 2
    change (d ^ (-0.000001 : ℝ) / 2)^2 ≤ x^2 at hh
    nlinarith
  rw [psi,F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [div_pow,← pow_mul,← Real.rpow_mul_natCast hd.le,div_eq_mul_inv,← Real.rpow_neg hd.le]
  norm_num

private theorem compare_decayD (m : ℕ) {C X : ℝ} (hC : 0 ≤ C) (hξ : 0 < corrLength L β)
    (hd : 0 < d) (hd1 : d ≤ 1) (p : Freq)
    (hp : position L β p ≤ wideD d) :
    let e := d ^ (1/576:ℝ)
    let U := X * d ^ (-0.574:ℝ)
    2^m * ((2*C)^m * radD d ^ 2 * (psi L β p ^ 2 * e + U^2 * (e^2)^347)) ≤
      cost m C X * d ^ (0.000002:ℝ) * major L β p := by
  intro e U
  have hM := (sq_nonneg _).trans (major_boundD hξ hd hd1 p hp)
  have hn : 0 ≤ major L β p := nonneg_of_mul_nonneg_right hM (by norm_num)
  have h := Auxiliary2974.WideBallTraceWordExpansion.decay (X:=X) hξ hd hd1 p hp
  have hpow : radD d ^ 2 * e ≤ d ^ (0.000002:ℝ) := by
    unfold radD e
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity : (0:ℝ) ≤ 2^m)).trans ?_
  rw [show (2:ℝ)^m * ((2*C)^m * radD d ^ 2 * ((24^4+X^2*2^7)*e*major L β p)) =
    cost m C X * (radD d ^ 2 * e) * major L β p by unfold cost; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by unfold cost; positivity)) hn

private theorem outer_decayD (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hξ : 0 < corrLength L β)
    (hd : 0 < d) (hd1 : d ≤ 1) (p : Freq)
    (hp : position L β p ≤ wideD d) (hs : innerD d ≤ position L β p) :
    (2*C)^m * radD d ^ 2 * (psi L β p ^ 2 * psi L β p ^ 40) ≤
      outerCost m C * d ^ (0.000002:ℝ) * major L β p := by
  have hy := major_boundD hξ hd hd1 p hp
  have hn : 0 ≤ major L β p := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hy) (by norm_num)
  have hpow : radD d ^ 2 * (d ^ (0.000004:ℝ))^40 ≤ d ^ (0.000002:ℝ) := by
    unfold radD
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hq := pow_le_pow_left₀ (sq_nonneg _) (psi_annulusD hd p hs) 40
  rw [mul_pow] at hq
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hy hq (by positivity) (by positivity))
    (show 0 ≤ (2*C)^m * radD d ^ 2 by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ outerCost m C by unfold outerCost; positivity)) hn)
  unfold outerCost
  ring

private abbrev exactTraceD (L : ℕ) (β : ℝ≥0) (d : ℝ) (a b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (t : Fin m → ℕ → ℝ≥0) (p : Freq) :=
  ∑' A, terms L β (rows L β (cutD d) (radD d) a b i k t p) A

private abbrev mainTraceD (L : ℕ) (β : ℝ≥0) (d : ℝ) (a b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) (p : Freq) :=
  ∑' A, terms L β (leading L β (cutD d) (radD d) a b i k t J p) A

private structure WideD (L : ℕ) (β : ℝ≥0) (d C X : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hd : 0 < d
  hd1 : d ≤ 1
  hξ : 0 < corrLength L β
  hC : 4 ≤ C
  hX : 1 ≤ X
  hg : 1 / flowG L β ^ 2 ≤ X * d ^ (-0.574:ℝ)
  zero : Op L β 0 (mask L β (cutD d) (fun _ => 1) (Auxiliary77.kernel L β 0)) C
  normal : ∀ p, normalError L β (cutD d) p (C * (d ^ (1/576:ℝ))^2)
  cross : ∀ η θ, position L β η ≤ 2 * wideD d → position L β θ ≤ 2 * wideD d →
    Cross L β (cutD d) η θ (C * d ^ (1/576:ℝ))

private theorem WideD.bound {C X : ℝ} (w : WideD L β d C X) (hm : 1424 ≤ 2*m)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, ¬ isOddMark i j → b j = 0) (k : Freq) (hk : position L β k ≤ 1)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (p : Freq) (hp : position L β p ≤ wideD d) :
    let f := exactTraceD L β d a b i k t p
    let g := mainTraceD L β d a b i k t J p
    ‖f-g‖ₑ ≤ ENNReal.ofReal (cost m C X * d ^ (0.000002:ℝ) * major L β p) ∧
    (innerD d ≤ position L β p →
      ‖g‖ₑ ≤ ENNReal.ofReal (outerCost m C * d ^ (0.000002:ℝ) * major L β p)) := by
  intro f g
  let R := radD d
  let e := d ^ (1/576:ℝ)
  let U := X * d ^ (-0.574:ℝ)
  let D j := 2*C*R^(a j+b j)
  have hd := w.hd
  have hC := w.hC
  have hc : 0 ≤ C := by linarith
  have hr : 0 ≤ R := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hd.le w.hd1 (by norm_num)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le w.hX
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd w.hd1 (by norm_num))
  have hwide : 1 ≤ wideD d := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd w.hd1 (by norm_num)
  have hshift : position L β (p+k) ≤ position L β p + 1 :=
    (Auxiliary2988.ShiftedRunFrequencyTails.freq_shift w.hξ p k hk).1
  have hx := w.cross (p+k) p (by linarith) (by linarith)
  have h (j : Fin m) := row_estimate w.hL w.hb hr a b i k p t ht J hout hbo j
    (by linarith : 2 ≤ C) he he1 hu w.hg (sq_nonneg _) (psi_le L β p)
    (psi_arc w.hξ i p k hk j hC) (w.normal _) w.zero hx
  have hP := plain_many i J hJ hm
  have hD (j : Fin m) : 0 ≤ D j := by unfold D; positivity
  have hprod : (∏ j, D j) = (2*C)^m * R^2 := by
    unfold D
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_pow_eq_pow_sum,hdeg]
  constructor
  · have hh := compare_rows w.hb (by omega) (incoming i p k) _ _ D _ hP hD he he1 hu (sq_nonneg _) (psi_le L β p) h
    rw [hprod] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (compare_decayD m hc w.hξ hd w.hd1 p hp))
  intro hs
  have hh := leading_bound w.hb hm (incoming i p k) _ _ D _ hP hD (sq_nonneg _) (psi_le L β p) h
  rw [hprod] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (outer_decayD m hc w.hξ hd w.hd1 p hp hs))

private theorem WideD.reduce {C X : ℝ} (w : WideD L β d C X) (hm : 1424 ≤ 2*m)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, ¬ isOddMark i j → b j = 0) (k : Freq) (hk : position L β k ≤ 1)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (f g : Freq → ℂ)
    (hf : ∀ p, f p = exactTraceD L β d a b i k t p) {A Ct ε : ℝ} (hA : 0 ≤ A)
    (hCt : 0 ≤ Ct) (hε : 0 ≤ ε)
    (hinner : ∀ p, position L β p ≤ innerD d →
      ‖mainTraceD L β d a b i k t J p - g p‖ ≤ A * (ε + d ^ (0.000002:ℝ)) * major L β p)
    (hext : (∫⁻ p in {p | wideD d < position L β p}, ‖f p‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (C^m * (Ct * d ^ (1/100:ℝ)))) :
    let s := {p | position L β p ≤ innerD d}
    let B := totalCost m C X A Ct
    let x := d ^ (0.000002:ℝ)
    (∫ p in s, ‖f p - g p‖ ∂nuMeasure L β) / continuumC4 ≤ B * (ε + x) ∧
    (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ B * x := by
  intro s B x
  have hC : 0 ≤ C := le_trans (by norm_num) w.hC
  have hd := w.hd
  have hx : 0 ≤ x := Real.rpow_nonneg hd.le _
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm' : Measurable (position L β) := by unfold position torusFreqNorm; fun_prop
  have hs : MeasurableSet s := measurableSet_le hm' measurable_const
  have hw := w.bound hm a b hdeg i hbo k hk t ht J hJ hout
  have hq : innerD d ≤ wideD d :=
    (half_le_self (Real.rpow_nonneg hd.le _)).trans (Real.rpow_le_rpow_of_exponent_ge hd w.hd1 (by norm_num))
  have hu : 0 ≤ cost m C X := by unfold cost; positivity
  have hv : 0 ≤ outerCost m C := by unfold outerCost; positivity
  let Z := cost m C X + A + outerCost m C
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hc' (z : ℝ) (hz' : 0 ≤ z) (F : Freq → ℂ) (S : Set Freq)
      (h : (∫⁻ p in S, ‖F p‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal ((Z*z)*12^6) +
        ENNReal.ofReal (C^m*(Ct*z))) :
      (∫ p in S, ‖F p‖ ∂nuMeasure L β) / continuumC4 ≤ B*z := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    refine (div_le_div_of_nonneg_right (integral_of_bound _ F (by positivity) h) hc.le).trans_eq ?_
    change _ = ((Z * 12^6 + C^m * Ct) / continuumC4)*z
    ring
  constructor
  · refine hc' _ (by positivity) (fun p => f p-g p) s ((major_integrate w.hξ
      (by positivity : 0 ≤ Z*(ε+x)) hs ?_).trans (le_add_of_nonneg_right bot_le))
    intro p hp
    have h := (hw p (le_trans hp hq)).1
    rw [← hf p,← ofReal_norm] at h
    have hm := major_nonneg w.hξ p
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ cost m C X*x*major L β p)).mp h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mainTraceD L β d a b i k t J p) _).trans
      ((add_le_add h1 (hinner p hp)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hm
    change cost m C X*x + A*(ε+x) ≤ Z*(ε+x)
    unfold Z; nlinarith [mul_nonneg hu hε,mul_nonneg hv (add_nonneg hε hx)]
  let T := sᶜ ∩ {p | position L β p ≤ wideD d}
  let U := {p | wideD d < position L β p}
  have hsub : sᶜ ⊆ T ∪ U := fun p hp => (le_or_gt (position L β p) _).imp (fun h => ⟨hp,h⟩) id
  refine hc' x hx f sᶜ ((lintegral_mono_set hsub).trans ((lintegral_union_le _ T U).trans (add_le_add
    (major_integrate w.hξ (mul_nonneg hz hx) (hs.compl.inter (measurableSet_le hm' measurable_const)) ?_)
    (hext.trans (ENNReal.ofReal_le_ofReal ?_)))))
  · rintro p ⟨hp,hpw⟩
    have hh := hw p hpw
    have hm := major_nonneg w.hξ p
    have ht := hh.2 (le_of_not_ge hp)
    rw [hf p,← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← ofReal_norm] at ht
    have he := hh.1
    rw [← ofReal_norm] at he
    refine (norm_le_norm_sub_add _ (mainTraceD L β d a b i k t J p)).trans
      ((add_le_add ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ cost m C X*x*major L β p)).mp he)
        ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ outerCost m C*x*major L β p)).mp ht)).trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold Z; linarith) hx) hm
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd w.hd1 (by norm_num)) hCt) (by positivity)

end
end Auxiliary2707
end Z6
