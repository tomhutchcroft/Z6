module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
import Z6.Foundations.TreeGraph
import Z6.Foundations.Rerooting
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-! # Window facts for the early spatial row rate -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2571

theorem H_eq (L : ℕ) : Real.log (1 / entryJ L) = entryR L - 1 := by
  rw [one_div, entryR]; ring

theorem eventually_window (Cb K Cc : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 - K * Real.log (1 / entryJ L) ∧
      Cc * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2 := by
  have h1 : ∀ᶠ L : ℕ in atTop, 32 * (|Cb| + |K| + 1) ≤ entryR L :=
    Auxiliary603.tendsto_entryR.eventually_ge_atTop _
  have h2 : ∀ᶠ L : ℕ in atTop, |Cc| * (entryJ L * entryR L ^ 4) ≤ 1 / 2 := by
    have := (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four |Cc|).eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))
    exact this
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (h1.and h2))
  refine ⟨L₀, (hL₀ L₀ le_rfl).1, fun L hL => ?_⟩
  obtain ⟨hL1, hR, hJ⟩ := hL₀ L hL
  have hR1 : 1 ≤ entryR L := one_le_entryR hL1
  have hj := entryJ_pos hL1
  rw [H_eq]
  have hs : entryS0 L = entryR L ^ 2 := rfl
  constructor
  · rw [hs]
    have a1 : K * (entryR L - 1) ≤ |K| * entryR L := by
      have := le_abs_self K
      nlinarith [abs_nonneg K]
    have a2 : Cb * entryR L ≤ |Cb| * entryR L := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    nlinarith [abs_nonneg Cb, abs_nonneg K]
  · have hH : entryR L - 1 ≤ entryR L ^ 4 := by
      have : entryR L ≤ entryR L ^ 4 := by
        calc entryR L = entryR L ^ 1 := (pow_one _).symm
          _ ≤ entryR L ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
      linarith
    have hH0 : 0 ≤ entryR L - 1 := by linarith
    calc Cc * entryJ L * (entryR L - 1) ≤ |Cc| * entryJ L * (entryR L - 1) := by
          gcongr; exact le_abs_self _
      _ ≤ |Cc| * entryJ L * entryR L ^ 4 := by gcongr
      _ = |Cc| * (entryJ L * entryR L ^ 4) := by ring
      _ ≤ 1 / 2 := hJ

theorem flowV_le_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    flowV L b ≤ 1 := by
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _)
  have htree := volumeMoment_le_tree L b (k := 2) (by decide)
  change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b ^ 3 at htree
  simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
  have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne) htree
  rw [volumeSecondMoment_toReal_eq hb, ENNReal.toReal_pow, ← chiReal_coe] at hm
  apply (div_le_one (sq_pos_of_pos hχ)).2
  apply le_of_mul_le_mul_left (a := chiReal L b) _ hχ
  simpa only [pow_succ, mul_comm] using hm

private theorem volumeBiased_normalizedVolume_pow {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  let Z := ENNReal.ofReal (zetaReal L b) ^ j
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L b (cluster ω 0)) ^ j ∂percolationMeasure L b) =
      volumeMoment L b (j + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  rw [volumeBiased, hint, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hζ j)),
    ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_pow hζ.le, chiReal_coe,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne,
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change volumeMoment L b (j + 1) / Z / susceptibility L b =
    volumeMoment L b (j + 1) / (susceptibility L b * Z)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
  ac_rfl

/-- The `j`-th biased power of the normalized volume is bounded by the tree constant when
`V` is bounded below. -/
theorem hvb_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ)
    {v : ℝ} (hv : 0 < v) (hV : v ≤ flowV L β) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j) ≤
      ENNReal.ofReal (((Nat.doubleFactorial (2 * (j + 1) - 3) : ℕ) : ℝ) / v ^ j) := by
  rw [volumeBiased_normalizedVolume_pow hβ j]
  apply ENNReal.ofReal_le_ofReal
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hVp := flowV_pos hβ'
  have hζ : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  have htree := volumeMoment_le_tree L β (k := j + 1) (by omega)
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top
    (susceptibility_lt_top hβ).ne)) htree
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← chiReal_coe] at hm
  simp only [ENNReal.toReal_natCast] at hm
  have h2 : 2 * (j + 1) - 1 = 1 + 2 * j := by omega
  rw [h2] at hm
  set D : ℝ := ((Nat.doubleFactorial (2 * (j + 1) - 3) : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hζp : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hden : 0 < chiReal L β * zetaReal L β ^ j := by positivity
  rw [div_le_iff₀ hden, hζ]
  have hvj : v ^ j ≤ flowV L β ^ j := pow_le_pow_left₀ hv.le hV j
  have hvjp : 0 < v ^ j := pow_pos hv j
  calc (volumeMoment L β (j + 1)).toReal ≤ D * chiReal L β ^ (1 + 2 * j) := hm
    _ = D / v ^ j * (chiReal L β * (flowV L β * chiReal L β ^ 2) ^ j) * (v ^ j / flowV L β ^ j) := by
        rw [mul_pow, ← pow_mul, pow_add, pow_one]
        field_simp
    _ ≤ D / v ^ j * (chiReal L β * (flowV L β * chiReal L β ^ 2) ^ j) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact hvj
    _ = _ := mul_one _

theorem exists_ref {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {K : ℝ} (hK : 0 ≤ K) (hlow : entryS0 L / 32 - K * Real.log (1 / entryJ L) ≤ flowTime L β)
    (hup : flowTime L β ≤ entryS0 L) :
    ∃ β' : ℝ≥0, (β' : ℝ≥0∞) < criticalIntensity L ∧ β ≤ β' ∧
      entryS0 L / 32 ≤ flowTime L β' ∧ flowTime L β' ≤ entryS0 L ∧
      flowTime L β' - flowTime L β ≤ K * Real.log (1 / entryJ L) := by
  have hs0 : 0 ≤ entryS0 L := sq_nonneg _
  have hH : 0 ≤ Real.log (1 / entryJ L) := by rw [H_eq]; linarith [one_le_entryR hL]
  by_cases h : entryS0 L / 32 ≤ flowTime L β
  · exact ⟨β, hβ, le_rfl, h, hup, by rw [sub_self]; positivity⟩
  · obtain ⟨β₀, hβ₀, ht⟩ := Auxiliary415.exists_start hL (s := entryS0 L / 32) (by positivity)
    have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hle : (β : ℝ) ≤ β₀ := Auxiliary774.le_of_flowTime_le hL hβR β₀.2
      (by rw [ht]; linarith)
    refine ⟨β₀, hβ₀, NNReal.coe_le_coe.1 hle, ht.ge, by rw [ht]; linarith, ?_⟩
    rw [ht]; linarith

theorem lam_mul_S {L : ℕ} {b : ℝ≥0} (hS : 0 < flowS L b) :
    flowLambda L b * flowS L b ^ 3 = continuumC4 * flowV L b ^ 2 := by
  unfold flowLambda
  field_simp

theorem sv_window {L : ℕ} (hL : 1 ≤ L) {β β' : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ' : (β' : ℝ≥0∞) < criticalIntensity L) (hβ0 : 0 < (β : ℝ)) (hβ'0 : 0 < (β' : ℝ))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlam : c * entryJ L ≤ flowLambda L β) (hlam' : flowLambda L β' ≤ C * entryJ L)
    (hV' : c ≤ flowV L β') (hS : flowS L β' ≤ 2 * flowS L β) :
    c * c ^ 2 / (8 * C) ≤ flowV L β ^ 2 ∧
      flowS L β ^ 3 ≤ continuumC4 / (c * entryJ L) := by
  have hR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hR' : ENNReal.ofReal (β' : ℝ) < criticalIntensity L := by simpa using hβ'
  have hSp := flowS_pos hL hβ0 hR
  have hSp' := flowS_pos hL hβ'0 hR'
  have hj := entryJ_pos hL
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have e := lam_mul_S hSp
  have e' := lam_mul_S hSp'
  have hV1 := flowV_le_one hβ
  have hVp := flowV_pos hR
  have h1 : continuumC4 * c ^ 2 ≤ C * entryJ L * (8 * flowS L β ^ 3) := by
    have a1 : continuumC4 * c ^ 2 ≤ continuumC4 * flowV L β' ^ 2 := by gcongr
    have a2 : flowS L β' ^ 3 ≤ (2 * flowS L β) ^ 3 := pow_le_pow_left₀ hSp'.le hS 3
    calc continuumC4 * c ^ 2 ≤ continuumC4 * flowV L β' ^ 2 := a1
      _ = flowLambda L β' * flowS L β' ^ 3 := e'.symm
      _ ≤ C * entryJ L * (2 * flowS L β) ^ 3 := by gcongr
      _ = _ := by ring
  constructor
  · have h2 : c * entryJ L * flowS L β ^ 3 ≤ continuumC4 * flowV L β ^ 2 := by
      rw [← e]; gcongr
    rw [div_le_iff₀ (by positivity)]
    have hS3 : 0 < flowS L β ^ 3 := by positivity
    have h3 : continuumC4 * (c * c ^ 2) ≤ continuumC4 * (flowV L β ^ 2 * (8 * C)) := by
      have : c * (continuumC4 * c ^ 2) ≤ c * (C * entryJ L * (8 * flowS L β ^ 3)) := by gcongr
      have h4 : c * (C * entryJ L * (8 * flowS L β ^ 3)) =
          8 * C * (c * entryJ L * flowS L β ^ 3) := by ring
      have h5 : 8 * C * (c * entryJ L * flowS L β ^ 3) ≤ 8 * C * (continuumC4 * flowV L β ^ 2) := by
        gcongr
      nlinarith
    exact le_of_mul_le_mul_left h3 hC4
  · rw [le_div_iff₀ (by positivity)]
    have hlp : 0 < c * entryJ L := by positivity
    have : flowS L β ^ 3 * (c * entryJ L) ≤ flowLambda L β * flowS L β ^ 3 := by
      rw [mul_comm]; gcongr
    rw [e] at this
    calc flowS L β ^ 3 * (c * entryJ L) ≤ continuumC4 * flowV L β ^ 2 := this
      _ ≤ continuumC4 * 1 := by gcongr; nlinarith
      _ = _ := mul_one _

theorem atom_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p c : ℝ} (hp : 3 < p) (hc : 0 < c)
    (hS3 : flowS L β ^ 3 ≤ continuumC4 / (c * entryJ L))
    (hχ : entryJ L ^ (-(1 / (p - 3))) ≤ chiReal L β) :
    corrLength L β ^ 6 / chiReal L β ^ p ≤ continuumC4 / c := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχp := chiReal_pos hβ'
  have hj := entryJ_pos hL
  have hp3 : 0 < p - 3 := by linarith
  have hxi : corrLength L β ^ 6 = flowS L β ^ 3 * chiReal L β ^ 3 := by
    have h2 : corrLength L β ^ 2 = flowS L β * chiReal L β := by
      rw [corrLength_sq]
      unfold flowS
      field_simp
    calc corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 := by ring
      _ = _ := by rw [h2]; ring
  have hchi : chiReal L β ^ p = chiReal L β ^ 3 * chiReal L β ^ (p - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hχp]
    congr 1
    push_cast
    ring
  have hq : entryJ L ^ (-1 : ℝ) ≤ chiReal L β ^ (p - 3) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hj.le _) hχ hp3.le
    rwa [← Real.rpow_mul hj.le, show -(1 / (p - 3)) * (p - 3) = -1 by field_simp] at this
  rw [Real.rpow_neg_one] at hq
  have hqp : 0 < chiReal L β ^ (p - 3) := Real.rpow_pos_of_pos hχp _
  have hS0 : 0 ≤ flowS L β ^ 3 := by
    have := flowS_nonneg L β
    positivity
  have hcan : flowS L β ^ 3 * chiReal L β ^ 3 / (chiReal L β ^ 3 * chiReal L β ^ (p - 3)) =
      flowS L β ^ 3 / chiReal L β ^ (p - 3) := by field_simp
  rw [hxi, hchi, hcan]
  calc flowS L β ^ 3 / chiReal L β ^ (p - 3)
      ≤ flowS L β ^ 3 * entryJ L := by
        rw [div_eq_mul_inv]
        gcongr
        simpa using inv_anti₀ (inv_pos.2 hj) hq
    _ ≤ continuumC4 / (c * entryJ L) * entryJ L := by gcongr
    _ = continuumC4 / c := by field_simp

theorem chi_lookback {L : ℕ} (hL : 1 ≤ L) {β β' : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ' : (β' : ℝ≥0∞) < criticalIntensity L) {K A : ℝ}
    (hK : flowTime L β' - flowTime L β ≤ K * Real.log (1 / entryJ L))
    (hχ' : entryJ L ^ (-(A + K)) ≤ chiReal L β') :
    entryJ L ^ (-A) ≤ chiReal L β := by
  have hR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hR' : ENNReal.ofReal (β' : ℝ) < criticalIntensity L := by simpa using hβ'
  have hj := entryJ_pos hL
  have e1 : chiReal L β = Real.exp (flowTime L β) := (exp_flowTime hR).symm
  have e2 : chiReal L β' = Real.exp (flowTime L β') := (exp_flowTime hR').symm
  have h3 : Real.exp (-(K * Real.log (1 / entryJ L))) = entryJ L ^ K := by
    rw [Real.rpow_def_of_pos hj, one_div, Real.log_inv]
    congr 1; ring
  have h4 : chiReal L β' * Real.exp (-(K * Real.log (1 / entryJ L))) ≤ chiReal L β := by
    rw [e1, e2, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  calc entryJ L ^ (-A) = entryJ L ^ (-(A + K)) * entryJ L ^ K := by
        rw [← Real.rpow_add hj]; congr 1; ring
    _ ≤ chiReal L β' * entryJ L ^ K := by gcongr
    _ = _ := by rw [← h3]
    _ ≤ _ := h4

end Auxiliary2571
end Z6
