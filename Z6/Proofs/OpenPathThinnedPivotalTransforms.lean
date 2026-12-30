module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap

import Z6.Proofs.OpenPathThinnedPivotalTransformsAux

/-!
# Thinned transforms of the open path
A moment of order 2(j+1) dominates all derivatives through order j+1, for both choices of mark.
The weighted transform uses the two-time comparison in the auxiliary module and the stopped scale
window.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

namespace Auxiliary624

private noncomputable def kernel (n : ℝ) (k : ℕ) (x : ℝ) (N : ℕ) : ℝ :=
  N.descFactorial k * (-1 / n) ^ k * (1 - x / n) ^ (N-k)

private lemma kernel_deriv (n : ℝ) (k N : ℕ) (x : ℝ) :
    HasDerivAt (fun y => kernel n k y N) (kernel n (k+1) x N) x := by
  have h := ((((hasDerivAt_id' x).div_const n).const_sub 1).pow (N-k)).const_mul
    ((N.descFactorial k : ℝ) * (-1/n)^k)
  unfold kernel
  convert h using 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.sub_sub]
  ring

private lemma kernel_bound {n x z : ℝ} (hn : 1 < n) (hx : x ∈ Icc (0:ℝ) 1)
    {k p : ℕ} (hk : 2*k ≤ p) (N : ℕ) :
    |z * kernel n k x N| ≤ 1 + z^2 + ((N : ℝ) / n)^p := by
  have hn0 := zero_lt_one.trans hn
  have h0 := div_nonneg hx.1 hn0.le
  have h1 := (div_le_one hn0).mpr (hx.2.trans hn.le)
  have hd : (N.descFactorial k : ℝ) ≤ (N : ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow N k
  have ha : |kernel n k x N| ≤ ((N : ℝ)/n)^k := by
    simp only [kernel, abs_mul, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hn0,
      Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr h1)]
    calc
      _ ≤ (N : ℝ)^k * (1/n)^k * 1 := by
        gcongr
        exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0)
      _ = _ := by rw [← mul_pow]; ring_nf
  have h : 0 ≤ (N : ℝ)/n := by positivity
  have hb : (((N : ℝ)/n)^k)^2 ≤ 1 + ((N : ℝ)/n)^p := by
    rw [← pow_mul, mul_comm k]
    rcases le_total ((N : ℝ)/n) 1 with h'|h'
    · exact (pow_le_one₀ h h').trans (le_add_of_nonneg_right (pow_nonneg h _))
    exact (pow_le_pow_right₀ h' hk).trans (le_add_of_nonneg_left zero_le_one)
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left ha (abs_nonneg z)).trans
  nlinarith [sq_nonneg (|z| - ((N : ℝ)/n)^k), sq_abs z, sq_nonneg z,
    sq_nonneg (((N : ℝ)/n)^k)]

private noncomputable abbrev pivot (n : ℝ) (p : ℕ) (ω : Cfg) :=
  ∑' v : cluster ω 0, ((pivotalDist ω 0 v : ℝ) / n)^p

private lemma smooth {j : ℕ} {n χ C B : ℝ} {μ : Measure Cfg}
    (hn : 1 < n) (hc : 0 < χ) (hfin : ∀ᵐ ω ∂μ, (cluster ω 0).Finite)
    (hm : Integrable mass μ ∧ (∫ ω, mass ω ∂μ) = χ)
    (hp : Integrable (pivot n (2*(j+1))) μ ∧ (∫ ω, pivot n (2*(j+1)) ω ∂μ) / χ ≤ C)
    (z : Cfg → ℝ) (hz : Measurable z)
    (hv : Integrable (fun ω => mass ω * z ω ^ 2) μ ∧
      (∫ ω, mass ω * z ω ^ 2 ∂μ) / χ ≤ B) :
    let w (x : ℝ) (ω : Cfg) := z ω * weight (1 - x/n) ω
    let f := fun x => (∫ ω, w x ω ∂μ) / χ
    ContDiffOn ℝ j f (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1,
      Integrable (w x) μ ∧ |iteratedDerivWithin j f (Icc 0 1) x| ≤ 1 + B + C := by
  let F (k : ℕ) (x : ℝ) (ω : Cfg) := z ω * ∑' v : cluster ω 0, kernel n k x (pivotalDist ω 0 v)
  let P := pivot n (2*(j+1))
  let D (ω : Cfg) := mass ω + mass ω * z ω ^ 2 + P ω
  have hi : Integrable D μ := (hm.1.add hv.1).add hp.1
  have hb : (∫ ω, D ω ∂μ) / χ ≤ 1 + B + C := by
    unfold D P
    erw [integral_add (hm.1.add hv.1) hp.1, integral_add hm.1 hv.1, hm.2,
      add_div, add_div, div_self hc.ne']
    exact add_le_add (add_le_add le_rfl hv.2) hp.2
  have h := jets hc j F hi hb (fun k x => hz.mul (test_meas (kernel n k x)))
  have hd : ∀ᵐ ω ∂μ, ∀ k ≤ j, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F k y ω) (F (k+1) x ω) x ∧
      ‖F k x ω‖ ≤ D ω ∧ ‖F (k+1) x ω‖ ≤ D ω := by
    filter_upwards [hfin] with ω hω
    let := hω.fintype
    intro k hk x hx
    have b (i : ℕ) (hi : i ≤ j+1) : ‖F i x ω‖ ≤ D ω := by
      unfold F D P pivot
      rw [← sum_one hω, Real.norm_eq_abs, tsum_fintype, tsum_fintype, tsum_fintype,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by
        rw [one_mul]; exact kernel_bound hn hx (by omega) _)
    refine ⟨?_,b _ (by omega),b _ (by omega)⟩
    simp only [F, tsum_fintype]
    exact (HasDerivAt.fun_sum (u := Finset.univ (α := ↥(cluster ω 0))) (fun v _ => kernel_deriv n k (pivotalDist ω 0 v) x)).const_mul _
  simpa only [F, kernel, Nat.descFactorial_zero, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    weight] using h hd

variable {L : ℕ} {β : ℝ≥0}
private lemma normalize (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (1/2:ℝ) ≤ β) (hn : 1 < clockScale L β) (p : ℕ)
    {M C B : ℝ} (hM : 2 ≤ M) (hB : 0 < B) (hflow : flowB L β ≤ M)
    (hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (p+1)) ≤
      ENNReal.ofReal B)
    (hp : let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let z := volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (p + 1))
          (∫⁻ ω, ∑' v : clusterOff ∅ ω 0,
              ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 v) ^ p)
                ∂percolationMeasure L β) ≤
            ENNReal.ofReal (C * zetaReal L β ^ ((p : ℝ) / 2)) * susceptibility L β *
              (1 + z) ^ (1 / 2 : ℝ)) :
    Integrable (pivot (clockScale L β) p) (percolationMeasure L β) ∧
    (∫ ω, pivot (clockScale L β) p ω ∂percolationMeasure L β) / chiReal L β ≤
      |C| * (2*M)^p * Real.sqrt (1+B) := by
  let n := clockScale L β
  let χ := chiReal L β
  let G := flowG L β
  let ζ := zetaReal L β
  let R := (β:ℝ) * (G * χ)
  have hχ : 0 < χ := Auxiliary2967.chi_pos_at hβ
  have hζ : 0 < ζ := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at hβ)
  have hn' : 0 < n := zero_lt_one.trans hn
  have hb' : 0 < (β:ℝ) := by linarith
  have ha : 0 < switchingFactor L β := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb' (entryJ_pos hL))))
  have hg : 0 < G * χ := (div_pos_iff_of_pos_right ha).mp hn'
  have hg' : 0 < G := (mul_pos_iff_of_pos_right hχ).mp hg
  have hR : 0 < R := mul_pos hb' hg
  have hm : 0 < M := by linarith
  have hs : Real.sqrt ζ ≤ (2*M)*R := by
    change Real.sqrt (ζ / χ^2) / G ≤ M at hflow
    rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_le_iff₀ hg', div_le_iff₀ hχ] at hflow
    exact hflow.trans (by unfold R; nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ M * G * χ by positivity)])
  have vz : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (p+1)) ≤
      ENNReal.ofReal B := by
    refine le_trans (le_of_eq (Auxiliary257.volumeBiased_congr hβ ?_)) hv
    intro A hA _
    have hfin : (A.encard : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hA)
    rw [normalizedVolume, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hfin]
  let Y := pivot n p
  have yn (ω) : 0 ≤ Y ω := tsum_nonneg fun _ => by positivity
  have ym : Measurable Y := test_meas (fun i => ((i:ℝ)/n)^p)
  have hpow : ζ ^ ((p:ℝ)/2) = Real.sqrt ζ ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hζ.le, show (p:ℝ)/2 = 1/2*p by ring]
  have hu : (∫⁻ ω, ENNReal.ofReal (R^p * Y ω) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (|C| * Real.sqrt ζ ^ p) * susceptibility L β *
        (1 + ENNReal.ofReal B) ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq ?_) (hp.trans ?_)
    · refine lintegral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hω => ?_)
      let := hω.fintype
      have h0 : closeAt ∅ ω = ω := by ext; simp [closeAt]
      have h1 : clusterOff ∅ ω 0 = cluster ω 0 := by simp [clusterOff, h0]
      dsimp only
      rw [h1,h0]
      unfold Y pivot
      rw [tsum_fintype, tsum_fintype, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
      refine Finset.sum_congr rfl fun v _ => congrArg ENNReal.ofReal ?_
      rw [← mul_pow]
      congr 1
      change R * (_ / (G * χ / switchingFactor L β)) = (β:ℝ) * switchingFactor L β * _
      unfold R; field_simp
    · change ENNReal.ofReal (C * ζ ^ ((p:ℝ)/2)) * _ * _ ≤ _
      rw [hpow]
      gcongr
      exact le_abs_self _
  have hft : ENNReal.ofReal (|C| * Real.sqrt ζ ^ p) * susceptibility L β *
        (1 + ENNReal.ofReal B) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (susceptibility_lt_top hβ).ne)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness))
  have nn : 0 ≤ᵐ[percolationMeasure L β] fun ω => R^p * Y ω :=
    ae_of_all _ fun ω => mul_nonneg (pow_nonneg hR.le _) (yn ω)
  have hi : Integrable (fun ω => R^p * Y ω) (percolationMeasure L β) :=
    ⟨(measurable_const.mul ym).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (hu.trans_lt (lt_top_iff_ne_top.mpr hft))⟩
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hR.ne'), one_mul] using
      hi.const_mul (R^p)⁻¹
  have h := ENNReal.toReal_mono hft hu
  rw [← integral_eq_lintegral_of_nonneg_ae nn hi.1, integral_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
    ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hB.le, ← Real.sqrt_eq_rpow, ← chiReal_coe] at h
  apply (div_le_iff₀ hχ).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hR p)
  exact h.trans (calc
    _ ≤ |C| * ((2*M)*R)^p * χ * Real.sqrt (1+B) := by gcongr
    _ = _ := by rw [mul_pow]; ring)

private lemma ratio_est {a b g d C : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : |a-b| ≤ C*d) (hg : |g-b⁻¹| ≤ C*d) :
    g-a⁻¹ ≤ 2*C*d ∧ |a⁻¹^2 - (b^2)⁻¹| ≤ 2*C*d := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have he : |a⁻¹-b⁻¹| ≤ C*d := by
    rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp, abs_div, abs_of_pos (mul_pos ha' hb'),
      abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans hc
  constructor
  · linarith [abs_le.mp he, abs_le.mp hg]
  rw [← inv_pow, show a⁻¹^2 - b⁻¹^2 = (a⁻¹ - b⁻¹) * (a⁻¹ + b⁻¹) by ring, abs_mul]
  have hsum : |a⁻¹ + b⁻¹| ≤ 2 := by
    rw [abs_of_pos (by positivity)]
    linarith [inv_le_one_of_one_le₀ ha,inv_le_one_of_one_le₀ hb]
  nlinarith only [mul_le_mul he hsum (abs_nonneg _) ((abs_nonneg _).trans he)]

private lemma scalar {d a b g h v C W B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hC : 0 < C) (hW : 0 < W) (_hB : 0 < B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : |a-b| ≤ C*d) (hg : |g-b⁻¹| ≤ C*d)
    (hz : |v / (a⁻¹^2) - 1| ≤ W*d*Real.log (1/d))
    (hh : let r := d ^ (1/6:ℝ)
          |h-v| ≤ (6 * (r^3*B) + (g - a⁻¹) + 4*Real.sqrt d) / r) :
    |h - (b^2)⁻¹| ≤ (6*B+4*C+4+2*W) * d ^ (1/3:ℝ) := by
  obtain ⟨hg',he⟩ := ratio_est ha hb hc hg
  have hs : d ≤ Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]; exact Real.self_le_rpow_of_le_one hd.le hd1 (by norm_num)
  have hz' : |v - a⁻¹^2| ≤ 2*W * Real.sqrt d := by
    have h0 := zero_lt_one.trans_le ha
    rw [show v-a⁻¹^2 = (v/(a⁻¹^2)-1)*a⁻¹^2 by field_simp, abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (show |a⁻¹^2| ≤ 1 by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha))).trans
    exact hz.trans (by nlinarith only [mul_le_mul_of_nonneg_left (log_coupling_bound hd) hW.le])
  let r := d ^ (1/6:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h3 : r^3 = Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]; unfold r; rw [← Real.rpow_mul_natCast hd.le]; norm_num
  have h2 : d ^ (1/3:ℝ) * r = Real.sqrt d := by
    unfold r; rw [← Real.rpow_add hd, Real.sqrt_eq_rpow]; norm_num
  have h4 : |h-v| ≤ (6*B+2*C+4) * d ^ (1/3:ℝ) := by
    apply hh.trans
    rw [div_le_iff₀ hr, mul_assoc, h2, h3]
    linarith only [hg',mul_le_mul_of_nonneg_left hs hC.le]
  have h5 : Real.sqrt d ≤ d ^ (1/3:ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  apply (abs_sub_le h v _).trans
  apply (add_le_add h4 ((abs_sub_le _ (a⁻¹^2) _).trans (add_le_add hz' he))).trans
  linarith only [mul_le_mul_of_nonneg_left h5 hW.le, mul_le_mul_of_nonneg_left (hs.trans h5) hC.le]

private lemma slope_variance {δ M T c₀ : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    {s t : ℝ≥0} (hs : entryS0 L / 2 ≤ flowTime L s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (htT : flowTime L t ≤ T)
    (hd : flowLambda L t ≤ 1/100)
    (hl : ∀ b, s ≤ b → b ≤ t → flowLambda L b ≤ 2 * flowLambda L t) :
    (∀ b, s ≤ b → b ≤ t → |gRate L b| ≤ 1/2) ∧
    (∀ b, s ≤ b → b ≤ t → eta1 L b ≤ ENNReal.ofReal (2*flowLambda L t)) := by
  suffices h : ∀ b, s ≤ b → b ≤ t → |gRate L b| ≤ 1/2 ∧
      eta1 L b ≤ ENNReal.ofReal (2*flowLambda L t) from
    ⟨fun b h₁ h₂ => (h b h₁ h₂).1,fun b h₁ h₂ => (h b h₁ h₂).2⟩
  intro b h₁ h₂
  have hb := (ENNReal.coe_le_coe.mpr h₂).trans_lt ht
  have hb' : ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb
  have he := hs.trans (Auxiliary269.time_mono h₁ (susceptibility_lt_top hb).ne)
  have hτ := (Auxiliary269.time_mono h₂ (susceptibility_lt_top ht).ne).trans htT
  have h := H.1.2.2.2 b b.coe_nonneg hb' he hτ
  have hpos : 0 < (b:ℝ) := by
    have hh := (H.2 b hb he)
    rcases le_total (flowTime L b) (entryS0 L) with h'|h'
    · linarith [(hh h').2.2.2.1]
    · linarith [(Auxiliary269.lambda_le_of_stopped hL H hb h' hτ).1]
  have hlam := flowLambda_pos hL hpos hb'
  constructor
  · have h₀ : |gRate L b / flowLambda L b| ≤ 4 := by
      exact abs_le.mpr (by constructor <;> linarith only [H.1.2.1,abs_le.mp h.1])
    rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at h₀
    linarith only [h₀,hl b h₁ h₂,hd]
  · have hη := h.2.2.2.1
    rw [Real.toNNReal_coe] at hη
    exact le_trans le_self_add (le_trans le_self_add
      (hη.trans (ENNReal.ofReal_le_ofReal (hl b h₁ h₂))))

private lemma clock_data {δ M T c₀ : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T) :
    EntryHistory L δ (max 2 M) c₀ K K' T ∧ ClockStoppedBounds L δ M (entryS0 L) T := by
  rw [ClockStoppedBounds, max_eq_right H.1.2.2.1]
  have he : entryS0 L / 2 ≤ entryS0 L := by linarith [Auxiliary269.one_le_entryS0 hL]
  refine ⟨H, ⟨H.1.1,H.1.2.1,H.1.2.2.1,fun b hb hb' hlo =>
    H.1.2.2.2 b hb hb' (he.trans hlo)⟩, fun b hb h => ?_⟩
  exact (H.1.2.2.2 b b.coe_nonneg (by simpa using hb) (he.trans h.1) h.2).2.2.2.2

-- The lookback is at most two units of log susceptibility. We use the L¹
-- transport bound and cap at d^(-1/6), with a cubic volume moment on the tail.
private lemma point {δ M T c₀ C W B : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T) (he : 2 ≤ entryS0 L / 2)
    (ht : (β : ℝ≥0∞) < criticalIntensity L) (ht0 : entryS0 L ≤ flowTime L β)
    (htT : flowTime L β ≤ T) (hC : 0 < C) (hW : 0 < W) (hB : 0 < B)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1/100) (hd2 : C * flowLambda L β ≤ 1)
    (hm : (volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 3)).toReal ≤ B)
    (win : ∀ b : ℝ≥0, b ≤ β → flowTime L β - flowTime L b ≤ 2 * Real.log (1/flowLambda L β) →
      flowLambda L b ≤ 2 * flowLambda L β ∧
      |zetaReal L b / (zetaReal L β * Real.exp (-2 * (flowTime L β - flowTime L b))) - 1| ≤
        W * flowLambda L β * Real.log (1/flowLambda L β))
    (future : ∀ s : ℝ≥0, s ≤ β → (∀ b, s ≤ b → b ≤ β → |gRate L b| ≤ 1/2) →
      let J := fun (b : ℝ) => flowG L b * chiReal L b * Real.sqrt (eta1 L b.toNNReal).toReal
      IntervalIntegrable J volume (s : ℝ) (β : ℝ) ∧
      eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s β 0 A).toReal - 1) p.1)
        1 (rootedLaw L s) ≤ ENNReal.ofReal (∫ b in (s : ℝ)..(β : ℝ), J b))
    (hpβ : 0 < 1 - Real.exp (-((β : ℝ)*entryJ L)))
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hn : θ < clockScale L β)
    (hi : Integrable (weight (1 - θ / clockScale L β)) (percolationMeasure L β))
    (hg : |(∫ ω, weight (1 - θ / clockScale L β) ω ∂percolationMeasure L β) / chiReal L β -
      (1+θ)⁻¹| ≤ C * flowLambda L β)
    {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ β)
    (hp : 1 - Real.exp (-((s : ℝ)*entryJ L)) =
      (1 - Real.exp (-((β : ℝ)*entryJ L))) * (1 - θ / clockScale L β))
    (hc : |chiReal L β / chiReal L s - (1+θ)| ≤ C * flowLambda L β) :
    |(∫ ω, normalizedVolume L β (cluster ω 0) * weight (1 - θ / clockScale L β) ω
        ∂percolationMeasure L β) / chiReal L β - ((1+θ)^2)⁻¹| ≤
      (6*B+4*C+4+2*W) * flowLambda L β ^ (1/3:ℝ) := by
  let a := chiReal L β / chiReal L s
  let d := flowLambda L β
  have hs' := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχs := Auxiliary2967.chi_pos_at hs'
  have hχt := Auxiliary2967.chi_pos_at ht
  have ha : 1 ≤ a := (one_le_div hχs).mpr (Auxiliary2967.chi_mono_at hst ht)
  have ha3 : a ≤ 3 := by unfold a; linarith only [abs_le.mp hc,hd2,hθ.2]
  have ha0 := zero_lt_one.trans_le ha
  have hlog : flowTime L β - flowTime L s = Real.log a :=
    (Real.log_div hχt.ne' hχs.ne').symm
  have htime : flowTime L β - flowTime L s ≤ 2 :=
    hlog.trans_le ((Real.log_le_sub_one_of_pos ha0).trans (by linarith))
  have hlong : 1 ≤ Real.log (1/d) := (Real.le_log_iff_exp_le (one_div_pos.mpr hd)).mpr
    (Real.exp_one_lt_d9.le.trans (by rw [le_div_iff₀ hd]; linarith))
  have hw (b : ℝ≥0) (hb : s ≤ b) (hb' : b ≤ β) :=
    win b hb' (by change _ ≤ 2 * Real.log (1/d)
                  linarith only [hlong,htime,Auxiliary269.time_mono hb
                    (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hb').trans_lt ht)).ne])
  obtain ⟨hslope,hη⟩ := slope_variance hL H (s := s) (by linarith only [htime,he,ht0])
    ht htT hd1 (fun b h h' => (hw b h h').1)
  obtain ⟨hJ,herr⟩ := future s hst hslope
  have hD := herr.trans (ENNReal.ofReal_le_ofReal ((integral_variance hst
    (NNReal.coe_pos.mpr hs) ht hd hη hJ).trans (show _ ≤ 4 * Real.sqrt d by
      nlinarith only [mul_le_mul_of_nonneg_left htime (Real.sqrt_nonneg d)])))
  have hq : 1 - θ / clockScale L β ∈ Icc (0:ℝ) 1 := by
    refine ⟨(mul_nonneg_iff_of_pos_left hpβ).mp ?_,
      sub_le_self _ (div_nonneg hθ.1 (hθ.1.trans hn.le))⟩
    rw [← hp]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg s.coe_nonneg (entryJ_pos hL).le)))
  have hdiff := comparison hst ht hq hp hi (r := d^(1/6:ℝ)) (by unfold d; positivity)
    (by positivity) hD ha3 hm
  have hz := (hw s le_rfl hst).2
  rw [hlog, neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log ha0,
    ← sq, ← inv_pow, div_mul_eq_div_div] at hz
  apply scalar hd (by linarith only [hd1]) hC hW hB ha (by linarith [hθ.1]) hc hg hz
  simpa only [a, inv_div] using hdiff

end Auxiliary624

open Auxiliary624 in

set_option linter.unusedVariables false in
/-- The marked-root expectation sums a vertex of the root cluster and divides by susceptibility.
Derivatives at the endpoints of the displayed interval are within derivatives. The shared
predicate is used in its supplied form. -/
theorem open_path_thinned_pivotal_transforms_of_inputs
    (h_clock_thinned_scalar_transform_and_susceptibility : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z ∈ Set.Icc (0 : ℝ) 1,
          let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
          let w (ω : Bond → Bool) :=
            ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
          let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
          z < clockScale L β ∧ 0 < chiReal L β ∧
          Integrable w (percolationMeasure L β) ∧
          |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
          ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
            0 < chiReal L γ ∧
            |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β)
    (h_clock_connection_thinning_inequality : ∀ (L : ℕ) (hL : 1 ≤ L) (γ β : ℝ≥0)
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site),
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    0 < p β ∧ Integrable f (percolationMeasure L β) ∧
    (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
      DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
    IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
    0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r)
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
    let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
    (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
    (∀ f : Set Site → ℝ≥0∞, Measurable f →
      (∀ A : Finset Site, A.Nonempty →
        Ppos βs βt 0 A = 0 ∧
        (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
        ∀ g : Set Site → ℝ≥0∞, Measurable g →
          Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
      (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
        Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
      volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
    (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
      Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
      (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
        ∫ q, f q.1 ∂rootedLaw L βt) ∧
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
      MemLp (fun q => f q.1) p (rootedLaw L βt) →
      (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
        Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
          (seedLaw βs βt)) ∧
      eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
        Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
    (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
      let X := fourierMark θ
      let J := fun b : ℝ =>
        (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
          Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
          (seedLaw βs b)) ∧
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
        ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
    ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
      (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ))
    (j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let χ := chiReal L β
        let lam := flowLambda L β
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * χ / aβ
        let w := fun (θ : ℝ) (ω : Bond → Bool) =>
          ∑' x : cluster ω 0, (1 - θ / nχ) ^ pivotalDist ω 0 x
        let wz := fun (θ : ℝ) (ω : Bond → Bool) =>
          normalizedVolume L β (cluster ω 0) * w θ ω
        let g := fun θ => (∫ ω, w θ ω ∂percolationMeasure L β) / χ
        let h := fun θ => (∫ ω, wz θ ω ∂percolationMeasure L β) / χ
        ContDiffOn ℝ (j : ℕ) g (Icc 0 1) ∧ ContDiffOn ℝ (j : ℕ) h (Icc 0 1) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1,
          Integrable (w θ) (percolationMeasure L β) ∧
          Integrable (wz θ) (percolationMeasure L β) ∧
          |g θ - (1 + θ)⁻¹| ≤ C * lam ∧
          |h θ - ((1 + θ) ^ 2)⁻¹| ≤ C * lam ^ (1 / 3 : ℝ) ∧
          |iteratedDerivWithin j g (Icc 0 1) θ| ≤ Cj ∧
          |iteratedDerivWithin j h (Icc 0 1) θ| ≤ Cj := by
  let p := 2*(j+1)
  obtain ⟨C,hC,Lc,hc⟩ := h_clock_thinned_scalar_transform_and_susceptibility δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_,_,_,_,W,hW,_,_,Lw,hw⟩ := h_stopped_scale_window 2 1 (by norm_num) zero_lt_one
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨B,hB,Lm,hm⟩ := h_stopped_normalized_volume_moments (p+2) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨D,hD⟩ := h_pivotal_volume_moment_bound p (by unfold p; omega)
  obtain ⟨_,_,hf⟩ := h_future_volume_transport (1/2) (by norm_num)
  obtain ⟨Ls,hs⟩ := Auxiliary269.exists_entryJ_small hc₀
    (show 0 < min (1/100:ℝ) (1/C) by positivity)
  obtain ⟨Le,he⟩ := Auxiliary2967.eventually_entry_large 2
  let A := |D| * (2*M)^p * Real.sqrt (1+B)
  have ha : 0 ≤ A := by unfold A p; rw [pow_mul]; positivity
  refine ⟨6*B+4*C+4+2*W,1+(1+B)+A,by positivity,by positivity,
    1+Lc+Lw+Lm+Ls+Le,?_⟩
  intro L hL T H β hβ h0 hT
  have hl : 1 ≤ L := by omega
  have ht := clock_data hl H
  have thin := hc L (by omega) T ht.1 ht.2 β hβ h0 hT
  have hn : 1 < clockScale L β := (thin 1 (right_mem_Icc.mpr zero_le_one)).1
  have hχ := Auxiliary2967.chi_pos_at hβ
  have hθ := hm L (by omega) T H β hβ h0 hT
  have vol (k : ℕ) (hk : k ≤ p+1) :
      volumeBiased L β (fun X => ENNReal.ofReal (normalizedVolume L β X) ^ k) ≤
        ENNReal.ofReal B := by
    obtain ⟨_,h₁,h₂⟩ := hθ (k+1) (by omega) (by omega)
    exact h₂.trans_le (ENNReal.ofReal_le_ofReal h₁)
  have vol' (k : ℕ) (hk : k ≤ p+1) :
      (volumeBiased L β (fun X => ENNReal.ofReal (normalizedVolume L β X) ^ k)).toReal ≤ B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol k hk)).trans_eq (ENNReal.toReal_ofReal hB.le)
  obtain ⟨hb,hlb⟩ := Auxiliary269.lambda_le_of_stopped hl H hβ h0 hT
  have hβp : 0 < β := NNReal.coe_pos.mp (by linarith only [hb])
  have hd := (Auxiliary269.stopped_facts hl hβ hb).2.1
  have hsmall := hlb.trans (hs L (by omega) hl)
  have hd1 := (le_min_iff.mp hsmall).1
  have hd2 : C * flowLambda L β ≤ 1 :=
    (mul_comm _ _).trans_le ((le_div_iff₀ hC).mp (le_min_iff.mp hsmall).2)
  have piv := normalize hl hβ hb hn p H.1.2.2.1 hB (ht.2.2 β hβ ⟨h0,hT⟩) (vol _ le_rfl)
    (hD L hl β hβp ∅ 0 hβ)
  have hmass := mass_int hβ
  have hsm := smooth (j := j) (B := 1+B) hn hχ (Auxiliary257.ae_cluster_finite hβ) hmass piv
  have hg := hsm (fun _ => 1) measurable_const (by
    simp only [one_pow,mul_one,hmass.2,div_self hχ.ne']
    exact ⟨hmass.1,le_add_of_nonneg_right hB.le⟩)
  simp only [one_mul] at hg
  have hh := hsm (fun ω => normalizedVolume L β (cluster ω 0))
    (mass_meas.div_const _) ⟨(moments hβ 2).1, (moments hβ 2).2.trans_le
      ((vol' 2 (by unfold p; omega)).trans (le_add_of_nonneg_left zero_le_one))⟩
  have win := (hw L (by omega) T H).2.1 β hβ h0 hT
  refine ⟨hg.1,hh.1,?_⟩
  intro θ hx
  obtain ⟨hnθ,_,hi,hgθ,s,hsp,hst,hp,_,hcθ⟩ := thin θ hx
  -- Only the positive opening probability is needed from the connection
  
  have hpβ := (h_clock_connection_thinning_inequality L hl s β hsp hst hβ 0).1
  refine ⟨(hg.2 θ hx).1,(hh.2 θ hx).1,
    hgθ.trans (mul_le_mul_of_nonneg_right (by linarith only [hC,hW,hB]) hd.le),?_,
    (hg.2 θ hx).2,(hh.2 θ hx).2⟩
  refine point hl H (he L (by omega)) hβ h0 hT hC hW hB hd hd1 hd2
    (vol' 3 (by unfold p; omega)) ?_ ?_ hpβ hx hnθ hi hgθ hsp hst hp hcθ
  · intro b hb' htime
    have h := win.2.2.2.1 b hb' htime
    exact ⟨h.1,h.2.2.2⟩
  · intro b hb' hsl
    have h := ((hf L hl b β hb' hβ).2.2.2.2.2 hsl).2.2
    exact ⟨h.1,h.2.1⟩

end Z6
