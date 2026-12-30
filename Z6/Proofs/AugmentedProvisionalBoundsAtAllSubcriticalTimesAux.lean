module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.FlowGFlowVBounds
import Z6.External.WeakLp
import Z6.Proofs.EntryFirstMergerLoss
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import all Z6.Proofs.EntryWalkInitialBounds
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux

/-! # Entry bound on B -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace AugmentedProvisionalBoundsAtAllSubcriticalTimesAlt

section

open Auxiliary536 Auxiliary517 Set

open intervalIntegral in
theorem aux12_power_mass_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    {M K u : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hmass : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M)
    (htail : ∀ t > 0, μ {x | t < f x ^ (3 / 2 : ℝ)} ≤ ENNReal.ofReal (K / t)) :
    ∫⁻ x, ENNReal.ofReal (f x ^ (3 / 2 : ℝ)) ∂μ ≤
      ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ) + K * Real.log (1 / u)) := by
  let F := fun x => f x ^ (3 / 2 : ℝ)
  have hF₀ (x : X) : 0 ≤ F x := Real.rpow_nonneg (hf₀ x) _
  have hF₁ (x : X) : F x ≤ 1 := Real.rpow_le_one (hf₀ x) (hf₁ x) (by norm_num)
  have hF : Measurable F := hf.pow_const _
  have hlo (t : ℝ) (ht : 0 < t) :
      μ {x | t < F x} ≤ ENNReal.ofReal (M * t ^ (-(2 / 3) : ℝ)) := by
    let s := t ^ (2 / 3 : ℝ)
    let S := {x | t < F x}
    have hs : 0 < s := Real.rpow_pos_of_pos ht _
    have hS : MeasurableSet S := measurableSet_lt measurable_const hF
    have hpoint (x : X) (hx : x ∈ S) : s ≤ f x := by
      have he : s < F x ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow ht.le hx (by norm_num)
      dsimp [F] at he
      rw [← Real.rpow_mul (hf₀ x), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at he
      exact he.le
    have h : ENNReal.ofReal s * μ S ≤ ENNReal.ofReal M := by
      rw [← lintegral_indicator_const hS]
      exact (lintegral_mono fun x => by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (hpoint x hx)
        · rw [Set.indicator_of_notMem hx]
          exact bot_le).trans hmass
    have he : (ENNReal.ofReal s) ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
    have hd : μ S ≤ ENNReal.ofReal M / ENNReal.ofReal s :=
      (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact h)
    rwa [← ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv, ← Real.rpow_neg ht.le] at hd
  have hhigh : ∫⁻ t in Ioi (1 : ℝ), μ {x | t < F x} = 0 := by
    apply setLIntegral_eq_zero measurableSet_Ioi
    intro t ht
    have h : {x | t < F x} = ∅ := by
      ext x
      simp [not_lt_of_ge ((hF₁ x).trans ht.le)]
    simp [h]
  change (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ _
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hF₀) hF.aemeasurable]
  have hlowInt : ∫⁻ t in Ioc (0 : ℝ) u, ENNReal.ofReal (M * t ^ (-(2 / 3) : ℝ)) =
      ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ)) := by
    have hi := (intervalIntegrable_rpow' (a := 0) (b := u) (r := -(2 / 3 : ℝ))
      (by norm_num)).const_mul M
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        exact mul_nonneg hM (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
    ring_nf
  have htopInt : ∫⁻ t in Ioc u (1 : ℝ), ENNReal.ofReal (K / t) =
      ENNReal.ofReal (K * Real.log (1 / u)) := by
    have hi : IntervalIntegrable (fun t : ℝ => K * t⁻¹) volume u 1 :=
      ((continuousOn_inv₀.mono fun t ht =>
        (hu.trans_le ((uIcc_of_le hu₁ ▸ ht : t ∈ Icc u 1).1)).ne').intervalIntegrable).const_mul K
    simp_rw [div_eq_mul_inv]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        mul_nonneg hK (inv_nonneg.mpr (hu.trans ht.1).le)),
      ← intervalIntegral.integral_of_le hu₁, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hu one_pos]
    rw [one_mul, one_div]
  calc
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) u, μ {x | t < F x}) + ∫⁻ t in Ioi u, μ {x | t < F x} := by
      rw [← Ioc_union_Ioi_eq_Ioi hu.le]
      exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ)) +
        (ENNReal.ofReal (K * Real.log (1 / u)) + 0) := by
      refine add_le_add ((setLIntegral_mono' measurableSet_Ioc fun t ht => hlo t ht.1).trans_eq hlowInt) ?_
      calc
        _ ≤ (∫⁻ t in Ioc u (1 : ℝ), μ {x | t < F x}) + ∫⁻ t in Ioi (1 : ℝ), μ {x | t < F x} := by
          rw [← Ioc_union_Ioi_eq_Ioi hu₁]
          exact lintegral_union_le _ _ _
        _ ≤ _ := add_le_add ((setLIntegral_mono' measurableSet_Ioc fun t ht => htail t (hu.trans ht.1)).trans_eq htopInt)
          hhigh.le
    _ = _ := by rw [add_zero, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hK (Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hu₁))))]

-- The coupling here is at most d², with j ≤ d. Keep the logarithmic cost at R².
theorem aux12_entry_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (b : ℝ))
    (ht : flowTime L b ≤ entryS0 L) (hV : 1 / 16 ≤ flowV L b)
    {d : ℝ} (hjd : entryJ L ≤ d) (hlam : flowLambda L b ≤ d ^ 2) {C : ℝ}
    (hw : latticeWeakNorm L b (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)) ≤ ENNReal.ofReal C) :
    (∑' x, smoothed L b x ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal ((3 + 6 * weakConstant C) * (d * entryR L ^ 2)) := by
  let p := smoothed L b
  let χ := chiReal L b
  let ξ := corrLength L b
  let S := flowS L b
  let V := flowV L b
  let j := entryJ L
  let K := max 1 C
  let F (x : Site536) := ∑' y, interaction L y * normalizedTwoPoint L b (x - y)
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have hχ1 : 1 ≤ χ := one_le_chiReal (by simpa using hb)
  have hS : 0 < S := flowS_pos hL hb₀ (by simpa using hb)
  have hξsq : 0 < xiSqReal L b := ((div_pos_iff.mp hS).resolve_right (fun h => not_lt_of_gt hχ h.2)).1
  have hξ : 0 < ξ := Real.sqrt_pos.2 hξsq
  have hξ2 : ξ ^ 2 = S * χ := by
    unfold ξ corrLength S flowS
    rw [Real.sq_sqrt hξsq.le, div_mul_cancel₀ _ hχ.ne']
  have hV₀ : 0 < V := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hV
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hj := entryJ_pos hL
  have hj1 := (Auxiliary521.entryJ_lt_one hL).le
  have hK : 0 ≤ K := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hKP : 0 ≤ weakConstant C := by unfold weakConstant; positivity
  have hd := hj.trans_le hjd
  have hscale : S ^ (-(3 / 2) : ℝ) ≤ (16 / Real.sqrt continuumC4) * d := by
    have h := Real.sqrt_le_sqrt hlam
    rw [Real.sqrt_sq hd.le] at h
    have hS3 : Real.sqrt (S ^ 3) = S ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hS.le]
      norm_num
    have he : Real.sqrt (flowLambda L b) =
        Real.sqrt continuumC4 * V * S ^ (-(3 / 2) : ℝ) := by
      change Real.sqrt (continuumC4 * (V ^ 2 / S ^ 3)) = _
      rw [Real.sqrt_mul hc4.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hV₀.le, hS3,
        Real.rpow_neg hS.le, div_eq_mul_inv, mul_assoc]
    rw [he] at h
    have ht := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hS.le (-(3 / 2)))
    rw [show (16 / Real.sqrt continuumC4) * d = d / (Real.sqrt continuumC4 * (1 / 16)) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg continuumC4)]
  obtain ⟨hp₁, hmass, hp⟩ := smoothed_data hL hb
  have hTail (t : ℝ) (ht₀ : 0 < t) :
      Measure.count {x | t < (p x).toReal ^ (3 / 2 : ℝ)} ≤ ENNReal.ofReal (weakConstant C * d / t) := by
    let a := ξ ^ 6
    let m := Real.toNNReal a⁻¹ • (Measure.count : Measure Site536)
    have : SigmaFinite m := MeasureTheory.SMul.sigmaFinite _
    let u := (a / χ) * t ^ (2 / 3 : ℝ)
    have ha : 0 < a := by positivity
    have hu : 0 < u := by positivity
    have hk : weakK m (3 / 2) (fun x => a * F x) ≤ ENNReal.ofReal K :=
      (Auxiliary24.weakK_le_weakN (by norm_num) (measurable_of_countable _)).trans
        (hw.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have heq : {x | u < |a * F x|} = {x | t < (p x).toReal ^ (3 / 2 : ℝ)} := by
      ext x
      change (u < |a * F x|) ↔ t < (p x).toReal ^ (3 / 2 : ℝ)
      have hf : 0 ≤ F x := (mul_nonneg_iff_of_pos_left hχ).mp
        (hp x ▸ ENNReal.toReal_nonneg (a := p x))
      rw [abs_of_nonneg (mul_nonneg ha.le hf)]
      have hpx : (p x).toReal = χ * F x := hp x
      have hx : a * F x = (a / χ) * (p x).toReal := by rw [hpx]; field_simp
      rw [hx]
      change (a / χ) * t ^ (2 / 3 : ℝ) < (a / χ) * (p x).toReal ↔ _
      rw [mul_lt_mul_iff_of_pos_left (div_pos ha hχ), ← Real.rpow_lt_rpow_iff
        (Real.rpow_nonneg ht₀.le _) ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) < 3 / 2),
        ← Real.rpow_mul ht₀.le, show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hh := Auxiliary24.meas_lt_le_of_weakK (by norm_num : (0 : ℝ) < 3 / 2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk) hu
    rw [heq, smul_apply, Measure.nnreal_smul_coe_apply] at hh
    have hKbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
    rw [ENNReal.toReal_ofReal hK] at hKbound
    have hh' := hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hKbound (by norm_num)) (Real.rpow_nonneg hu.le _)))
    have hh'' := mul_le_mul_right hh' (ENNReal.ofReal a)
    change ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * _) ≤ _ at hh''
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
      one_mul, ← ENNReal.ofReal_mul ha.le] at hh''
    refine hh''.trans (ENNReal.ofReal_le_ofReal ?_)
    have haS : a * (a / χ) ^ (-(3 / 2) : ℝ) = S ^ (-(3 / 2) : ℝ) := by
      change ξ ^ 6 * (ξ ^ 6 / χ) ^ (-(3 / 2) : ℝ) = _
      rw [← div_eq_iff hχ.ne'] at hξ2
      rw [← hξ2, Real.div_rpow (by positivity) hχ.le, Real.div_rpow (by positivity) hχ.le,
        ← Real.rpow_natCast_mul hξ.le, ← Real.rpow_natCast_mul hξ.le,
        ← mul_div_assoc, ← Real.rpow_natCast ξ 6, ← Real.rpow_add hξ]
      norm_num
    rw [show u = (a / χ) * t ^ (2 / 3 : ℝ) from rfl, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul ht₀.le, show (2 / 3 * -(3 / 2) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, show a * (K ^ (3 / 2 : ℝ) * ((a / χ) ^ (-(3 / 2) : ℝ) * t⁻¹)) =
        K ^ (3 / 2 : ℝ) * (a * (a / χ) ^ (-(3 / 2) : ℝ)) * t⁻¹ by ring, haS]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hK _)).trans_eq (by unfold weakConstant; ring))
      (inv_nonneg.mpr ht₀.le)
  let u := (j / χ) ^ 3
  have hu : 0 < u := by positivity
  have hu₁ : u ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hχ).mpr (hj1.trans hχ1))
  have hmassR : ∫⁻ x, ENNReal.ofReal ((p x).toReal) ∂(Measure.count : Measure Site536) ≤
      ENNReal.ofReal χ := by
    rw [lintegral_count]
    have heq (x : Site536) : ENNReal.ofReal (p x).toReal = p x :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp₁ x))
    simp_rw [heq]
    rw [hmass, show χ = _ from chiReal_coe L b, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hMoment := aux12_power_mass_bound Measure.count (fun x => (p x).toReal) (measurable_of_countable _)
    (fun _ => ENNReal.toReal_nonneg) (fun x => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hp₁ x))
    hχ.le (mul_nonneg hKP hd.le) hu hu₁ hmassR hTail
  rw [lintegral_count] at hMoment
  have heq (x : Site536) : ENNReal.ofReal ((p x).toReal ^ (3 / 2 : ℝ)) = p x ^ (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := p x))
      (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp₁ x))]
  simp_rw [heq] at hMoment
  refine hMoment.trans (ENNReal.ofReal_le_ofReal ?_)
  have hroot : u ^ (1 / 3 : ℝ) = j / χ := by
    dsimp [u]
    rw [← Real.rpow_natCast_mul (by positivity), show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hlog : Real.log (1 / u) ≤ 6 * entryR L ^ 2 := by
    rw [one_div, Real.log_inv]
    dsimp [u]
    rw [Real.log_pow, Real.log_div hj.ne' hχ.ne']
    have hR := one_le_entryR hL
    have hpw : entryR L ≤ entryR L ^ 2 := by nlinarith
    have htime : Real.log χ ≤ entryR L ^ 2 := ht
    have hjR : Real.log j = 1 - entryR L := by rw [entryR, Real.log_inv]; ring
    rw [hjR]
    push_cast
    linarith only [hpw, htime, hR]
  have hR2 : 1 ≤ entryR L ^ 2 := one_le_pow₀ (one_le_entryR hL)
  rw [hroot]
  calc
    _ = 3 * j + weakConstant C * d * Real.log (1 / u) := by field_simp [hχ.ne']
    _ ≤ 3 * (d * entryR L ^ 2) + weakConstant C * d * (6 * entryR L ^ 2) :=
      add_le_add (by linarith only [hjd, mul_le_mul_of_nonneg_left hR2 hd.le, mul_one d])
        (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by ring

-- Use a larger subcritical intensity for domination, even above the walk interval.
theorem aux12_deficit_le_triangle {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {A : ℝ} (hA : 0 ≤ A)
    (htri : let τ := twoPoint L β
      ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) 0 ≤ ENNReal.ofReal A) :
    1 - flowG L β ≤ A := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hfin : (∑' z, kTwo L c z) ≠ ⊤ := by
    rw [kTwo_mass hL]
    exact ENNReal.pow_ne_top (susceptibility_lt_top hc).ne
  have hxle (x : ℝ) (hx : x ∈ Icc 0 (c : ℝ)) : x.toNNReal ≤ c := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx.1]
    exact hx.2
  have hp (x : ℝ) (hx : x ∈ Icc 0 (c : ℝ)) (z : Site536) :
      DifferentiableWithinAt ℝ (pt L z) (Ici 0) x ∧
      derivWithin (pt L z) (Ici 0) x ≤ (kTwo L x.toNNReal z).toReal := by
    have hh := entry_first_merger_loss ((ENNReal.coe_le_coe.mpr (hxle x hx)).trans_lt hc) z
    have h := And.intro hh.1 (sub_nonneg.mp hh.2.2.2.1)
    rw [Real.coe_toNNReal _ hx.1] at h
    exact h
  have hsum : ∀ x ∈ Icc 0 (c : ℝ), HasSum (fun z => pt L z x) (chiReal L x) := by
    intro x hx
    have hs := summable_twoPoint_toReal ((ENNReal.coe_le_coe.mpr (hxle x hx)).trans_lt hc)
    rw [chiReal, ← tsum_twoPoint, ENNReal.tsum_toReal_eq (twoPoint_ne_top _ _)]
    exact hs.hasSum
  obtain ⟨hs, hd⟩ := sum_deriv β.coe_nonneg (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc))
    (ENNReal.summable_toReal hfin) hsum (fun z x hx => (hp x hx z).1) (by
      intro z x hx
      rw [Real.norm_of_nonneg ((pt_mono L z).monotoneOn _).derivWithin_nonneg]
      have hm : twoPoint L x.toNNReal ≤ twoPoint L c := twoPoint_mono_intensity L (hxle x hx)
      exact (hp x hx z).2.trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top hfin (le_tsum _ z)) (Auxiliary517.conv_mono le_rfl (Auxiliary517.conv_mono hm hm) z)))
  exact (mass_loss hL hb hs hd (htri.trans_lt ENNReal.ofReal_lt_top)
    (fun z => (entry_first_merger_loss hb z).2.2.2)).2.trans
      (ENNReal.toReal_le_of_le_ofReal hA htri)

/-- Uniform entry bound from the weak norm, without a separate entry-limit premise. -/
theorem aux12_entry_B {Bbar c₀ : ℝ} (hB : 1 < Bbar) (hc : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (Cb Cweak : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ {δ M K K' T}, EntryHistory L δ M c₀ K K' T →
      EntryWeakThreeHalves Cb Cweak L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        flowB L β ≤ Bbar := by
  let d (L : ℕ) := Real.sqrt (c₀⁻¹ * entryJ L)
  let m (L : ℕ) := (3 + 6 * weakConstant Cweak) * (d L * entryR L ^ 2)
  have hlim : Tendsto (fun L => d L * entryR L ^ 2) atTop (𝓝 0) := by
    have h := (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four c₀⁻¹).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun L => ?_
    rw [← mul_assoc, show entryR L ^ 4 = (entryR L ^ 2) ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (3 + 6 * weakConstant Cweak)
  have herr : Tendsto (fun L => 27 * m L ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hm
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero]
      using h.const_mul 27
  have hB₀ := zero_lt_one.trans hB
  have hgap : 0 < 1 - 1 / Bbar := sub_pos.mpr ((div_lt_one hB₀).mpr hB)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, tendsto_log_rangeCount.eventually_ge_atTop Cb,
    hm.eventually (ge_mem_nhds zero_lt_one), herr.eventually (ge_mem_nhds hgap)]
    with L hL hCb hm₁ he
  intro δ M K K' T hE hw β hβ ht
  have hs : 0 ≤ entryS0 L := sq_nonneg _
  obtain ⟨hg, -, hlam, hlo, hhi, -⟩ := hE.2 β hβ (by linarith) ht.le
  have hcoarse : Cb * entryR L ≤ flowTime L β := by
    rw [ht, entryS0, sq]
    exact mul_le_mul_of_nonneg_right (by rw [entryR_eq]; linarith)
      (zero_le_one.trans (one_le_entryR hL))
  have hv := (flowG_flowV_bounds hL hβ).2.2
  have hg₀ : 0 < flowG L β := by linarith
  have hV : 1 / 16 ≤ flowV L β := by
    have h := (le_div_iff₀ hg₀).mp (beta_le_flowB hL hβ)
    have h' := (mul_le_mul hlo hg (by norm_num) β.coe_nonneg).trans h
    nlinarith [Real.sq_sqrt hv.1.le]
  have hj := entryJ_pos hL
  have hd : d L ^ 2 = c₀⁻¹ * entryJ L := Real.sq_sqrt (by positivity)
  have hjd : entryJ L ≤ d L := by
    have h₁ : 1 ≤ c₀⁻¹ := (one_le_inv₀ hc).mpr hc₁
    have h₂ := le_mul_of_one_le_left hj.le h₁
    have h₃ := Auxiliary521.entryJ_lt_one hL
    have h₄ : 0 ≤ d L := Real.sqrt_nonneg _
    nlinarith
  have hmass := aux12_entry_mass hL hβ (by linarith) ht.le hV hjd (hlam.trans_eq hd.symm)
    (hw β hβ hcoarse ht.le)
  have hm₀ : 0 ≤ m L := by unfold m weakConstant d; positivity
  have hdel := deletion_error_le hL hβ (by linarith) hm₀ hm₁ hmass
  have hdef : 1 - flowG L β ≤ 27 * m L ^ (2 / 3 : ℝ) := by
    apply aux12_deficit_le_triangle hL hβ (by positivity)
    exact (le_iSup _ 0).trans (le_add_right le_rfl |>.trans hdel)
  have hlow : 1 / Bbar ≤ flowG L β := by linarith only [he, hdef]
  exact (div_le_iff₀ hg₀).mpr ((Real.sqrt_le_one.mpr hv.2).trans
    ((div_le_iff₀' hB₀).mp hlow))

end

end AugmentedProvisionalBoundsAtAllSubcriticalTimesAlt

end Z6
