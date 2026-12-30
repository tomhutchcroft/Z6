module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FlowGFlowVBounds
import Z6.Common.SeededGeneratorOffset
import Z6.Common.SeededScore
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.FutureVolumeTerminalSeedFlux
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Terminal derivative of the normalized future volume -/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1187

open Auxiliary52 (Site Sample seedLaw later mass)

private theorem measurable_mass_later {A : Finset Site} (hA : A.Nonempty) :
    Measurable (fun q => mass (later A q)) := by
  obtain ⟨a, ha⟩ := hA
  have h (q : Sample) : later A q = cluster (seedConfig A q.1 q.2) a :=
    Auxiliary57.later_eq_cluster A q.1 q.2 ha
  simp_rw [h]
  exact Bridge.measurable_coe_encard.comp
    ((Bridge.measurable_cluster a).comp (Auxiliary57.measurable_seedConfig A))

private theorem lintegral_mass_later_lt_top {L : ℕ} (hL : 1 ≤ L) {s c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∫⁻ q, mass (later A q) ∂seedLaw L s c) < ⊤ := by
  have h := Auxiliary57.lintegral_later_mark_eq_exterior L s c A (fun _ => 1)
  simp only [ENNReal.tsum_set_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  change (∫⁻ q, mass (later A q) ∂seedLaw L s c) = _ at h
  rw [h]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ?_⟩
  simpa only [mul_comm] using Auxiliary57.exterior_total_lt_top (b := s) hL hc A

private theorem normalized_volume_eq {L : ℕ} (hL : 1 ≤ L) {s c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    (seedSpatialMoment L s c 0 A).toReal =
      chiReal L s / (chiReal L c * A.card) *
        ∫ q, (mass (later A q)).toReal ∂seedLaw L s c := by
  have hm := measurable_mass_later hA
  have hs := lintegral_mass_later_lt_top (s := s) hL hc A
  rw [← Auxiliary52.posOp_one L s c hA, integral_toReal hm.aemeasurable (ae_lt_top hm hs.ne)]
  simp only [Auxiliary52.posOp, Pi.one_apply, mul_one, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_natCast, chiReal_coe]

private theorem expected_volume_at_start (L : ℕ) (s : ℝ≥0) {A : Finset Site}
    (hA : A.Nonempty) :
    (∫ q, (mass (later A q)).toReal ∂seedLaw L s s) = (A.card : ℝ) := by
  have hmass : (∫⁻ q, mass (later A q) ∂seedLaw L s s) = (A.card : ℝ≥0∞) := by
    simpa [Auxiliary52.later, Auxiliary52.seedLaw, ENNReal.tsum_set_one] using
      Auxiliary57.lintegral_later_mark_eq_exterior L s s A (fun _ => 1)
  have hm := measurable_mass_later hA
  have hfin : (∫⁻ q, mass (later A q) ∂seedLaw L s s) ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.natCast_ne_top _
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin), hmass, ENNReal.toReal_natCast]

private theorem chi_deriv {L : ℕ} (hL : 1 ≤ L) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (chiReal L) (flowG L c * chiReal L c ^ 2) (Ici 0) (c : ℝ) := by
  have hχ : 0 < chiReal L c := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)
  apply (attachment_normalization hL hc).2.1.differentiableWithinAt.hasDerivWithinAt.congr_deriv
  rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]

private theorem flowG_intervalIntegrable {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (flowG L) volume (s : ℝ) (t : ℝ) := by
  -- Every intensity in the integration domain is strictly positive, even when s is zero.
  have hst' : (s : ℝ) ≤ t := hst
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst']
  have hsub (x : ℝ) (hx : x ∈ Ioc (s : ℝ) (t : ℝ)) :
      ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using ht)
  have hpos (x : ℝ) (hx : x ∈ Ioc (s : ℝ) (t : ℝ)) : 0 < x :=
    s.coe_nonneg.trans_lt hx.1
  have hG : ContinuousOn (flowG L) (Ioc (s : ℝ) (t : ℝ)) := by
    have ha := Auxiliary269.analyticOnNhd_chiReal L
    have hmem x (hx : x ∈ Ioc (s : ℝ) (t : ℝ)) :
        0 < x ∧ ENNReal.ofReal x < criticalIntensity L := ⟨hpos x hx, hsub x hx⟩
    have hd : ContinuousOn (deriv (chiReal L)) (Ioc (s : ℝ) (t : ℝ)) :=
      fun x hx => ((ha.deriv x (hmem x hx)).continuousAt).continuousWithinAt
    have hχ : ContinuousOn (chiReal L) (Ioc (s : ℝ) (t : ℝ)) :=
      fun x hx => ((ha x (hmem x hx)).continuousAt).continuousWithinAt
    exact (hd.div (hχ.pow 2) (fun x hx => pow_ne_zero _ (chiReal_pos (hsub x hx)).ne')).congr
      (fun x hx => flowG_eq_deriv L (hpos x hx))
  refine (integrable_const (1 : ℝ)).mono' (hG.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  obtain ⟨hg, hg', _⟩ := flowG_flowV_bounds hL (β := x.toNNReal) (hsub x hx)
  rw [Real.coe_toNNReal _ (hpos x hx).le] at hg hg'
  rwa [Real.norm_of_nonneg hg.le]

end Auxiliary1187

open Auxiliary1187
open Common.SeededGenerator (seededScore_hasDerivWithinAt_of_inputs merger_generator_deriv_offset)

/-- Time integrals are in the intensity coordinate with Jacobian Gχ. The terminal derivative is from
the right at t = s. -/
theorem future_volume_terminal_derivative
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
  let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
    (chiReal L b / (chiReal L c * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
  let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
  ∀ A : Finset Site, A.Nonempty →
    Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
      (seedLaw βs βt) ∧
    HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
      (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
    let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
    IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
    D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b := by
  intro Site seedLaw later D P err A hA
  let F (B : Set Site) : ℝ := ((B.encard : ℝ≥0∞)).toReal
  let E (x : ℝ) := ∫ q, F (later A q) ∂seedLaw βs x.toNNReal
  let flux (x : ℝ) :=
    ∫ q, ∑' B : {B : Set Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ later A q},
      (mergeRate L (later A q) B).toReal * (F (later A q ∪ B) - F (later A q))
      ∂seedLaw βs x.toNNReal
  let J (x : ℝ) := flowG L x * chiReal L x * P βs x.toNNReal (err x.toNNReal) A
  let k : ℝ := chiReal L βs / A.card
  have ht' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβt
  have hsc {x : ℝ} (hx : x ≤ (βt : ℝ)) :
      ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx).trans_lt ht'
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  obtain ⟨_, hscore⟩ := seededScore_hasDerivWithinAt_of_inputs.{0}
    (fun Λ _ _ J o forced _ f β => merger_generator_deriv_offset (Λ := Λ) J o forced f β)
    hL 1 le_rfl A hA βs hst hβt
  have hF (B : Set Site) : ‖F B‖ ≤ ((B.encard : ℝ≥0∞)).toReal ^ 1 := by
    rw [pow_one, Real.norm_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ F B)]
  obtain ⟨hderivE, _, hfluxCont, _⟩ := hscore F hF
  have hE (c : ℝ≥0) (hsc : βs ≤ c) (hct : c ≤ βt) :
      HasDerivWithinAt E (flux c) (Ici (βs : ℝ)) (c : ℝ) := hderivE c hsc hct
  have hFlux : ContinuousOn flux (Icc (βs : ℝ) (βt : ℝ)) := hfluxCont
  have hD (x : ℝ) (hx : 0 ≤ x) (hc : ENNReal.ofReal x < criticalIntensity L) :
      D βs x.toNNReal A = k * (E x / chiReal L x) := by
    have h := normalized_volume_eq (s := βs) hL hc hA
    rw [Real.coe_toNNReal _ hx] at h
    change D βs x.toNNReal A = chiReal L βs / (chiReal L x * A.card) * E x at h
    rw [h]
    dsimp only [k]
    field_simp
  have hpoint (c : ℝ≥0) (hsc : βs ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) :
      Integrable (fun q => F (later A q) • err c (later A q)) (seedLaw βs c) ∧
        J c = k * (flux c / chiReal L c - flowG L c * E c) := by
    obtain ⟨hm, hf⟩ := FutureVolumeTerminalDerivative.seed_flux_eq hL hsc hc A hA
    have hs := lintegral_mass_later_lt_top (s := βs) hL hc A
    have hi : Integrable (fun q => F (later A q)) (seedLaw βs c) :=
      integrable_toReal_of_lintegral_ne_top (measurable_mass_later hA).aemeasurable hs.ne
    have he (q) : F (later A q) • err c (later A q) =
        F (later A q) * finLift (attachRate L c 1) (later A q) - F (later A q) := by
      by_cases hfin : (later A q).Finite
      · obtain ⟨B, hB⟩ := hfin.exists_finset_coe
        rw [← hB]
        simp only [smul_eq_mul, err, finLift_coe, mul_sub, mul_one]
      · have htop : (later A q).encard = ⊤ := Set.encard_eq_top_iff.mpr hfin
        simp [F, htop]
    refine ⟨(hm.sub hi).congr (ae_of_all _ fun q => (he q).symm), ?_⟩
    have hf' : flux c = flowG L c * chiReal L c *
        ∫ q, F (later A q) * finLift (attachRate L c 1) (later A q) ∂seedLaw βs c := by
      simpa only [flux, Real.toNNReal_coe] using hf
    have hχ : chiReal L c ≠ 0 :=
      (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)).ne'
    simp only [J, P, Real.toNNReal_coe]
    change flowG L c * chiReal L c * (chiReal L βs / (chiReal L c * A.card) *
      ∫ q, F (later A q) • err c (later A q) ∂seedLaw βs c) = _
    simp_rw [he]
    rw [hf', integral_sub hm hi]
    simp only [k, E, Real.toNNReal_coe]
    field_simp
    ring
  have hderiv (c : ℝ≥0) (hsc : βs ≤ c) (hct : c ≤ βt) :
      HasDerivWithinAt (fun x : ℝ => D βs x.toNNReal A) (J c) (Ici (βs : ℝ)) (c : ℝ) := by
    have hc := (ENNReal.coe_le_coe.mpr hct).trans_lt hβt
    have hc' : ENNReal.ofReal (c : ℝ) < criticalIntensity L := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hc
    have hχ := (chiReal_pos hc').ne'
    have hdχ := (chi_deriv hL hc).mono (Ici_subset_Ici.mpr βs.coe_nonneg)
    have hd := ((hE c hsc hct).div hdχ hχ).const_mul k
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq_of_mem ?_ hsc
    · rw [(hpoint c hsc hc).2]
      field_simp
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((ENNReal.continuous_ofReal.continuousAt.tendsto).eventually
          (gt_mem_nhds hc'))] with x hx hx'
      exact hD x (βs.coe_nonneg.trans hx) hx'
  have hst' : (βs : ℝ) ≤ βt := hst
  have hI (x : ℝ) (hx : x ∈ Icc (βs : ℝ) (βt : ℝ)) :
      0 ≤ x ∧ βs ≤ x.toNNReal ∧ x.toNNReal ≤ βt := by
    exact ⟨βs.coe_nonneg.trans hx.1, by simpa using Real.toNNReal_le_toNNReal hx.1,
      by simpa using Real.toNNReal_le_toNNReal hx.2⟩
  have hEcont : ContinuousOn E (Icc (βs : ℝ) (βt : ℝ)) := by
    intro x hx
    obtain ⟨hx0, hxs, hxt⟩ := hI x hx
    have h := (hE x.toNNReal hxs hxt).continuousWithinAt
    rw [Real.coe_toNNReal _ hx0] at h
    exact h.mono Icc_subset_Ici_self
  have hχcont : ContinuousOn (chiReal L) (Icc (βs : ℝ) (βt : ℝ)) := by
    intro x hx
    have h := (chi_deriv hL (hsc hx.2)).continuousWithinAt
    rw [Real.coe_toNNReal _ (hI x hx).1] at h
    exact h.mono (fun y hy => βs.coe_nonneg.trans hy.1)
  have hJ : IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) := by
    have hratio : IntervalIntegrable (fun x => flux x / chiReal L x) volume (βs : ℝ) (βt : ℝ) :=
      ContinuousOn.intervalIntegrable_of_Icc hst'
        (hFlux.div hχcont (fun x hx => (chiReal_pos (hsc hx.2)).ne'))
    have hprod := (flowG_intervalIntegrable hL hst hβt).mul_continuousOn
      (by simpa only [uIcc_of_le hst'] using hEcont)
    refine ((hratio.sub hprod).const_mul k).congr ?_
    rw [uIoc_of_le hst']
    intro x hx
    obtain ⟨hx0, hxs, _⟩ := hI x (Ioc_subset_Icc_self hx)
    have h := (hpoint x.toNNReal hxs (hsc hx.2)).2
    rwa [Real.coe_toNNReal _ hx0, eq_comm] at h
  have hstart : D βs βs A = 1 := by
    have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
    have hχ : chiReal L βs ≠ 0 :=
      (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hs)).ne'
    change (seedSpatialMoment L βs βs 0 A).toReal = 1
    rw [normalized_volume_eq hL hs hA, expected_volume_at_start L βs hA]
    field_simp
  refine ⟨(hpoint βt hst hβt).1, ?_, hJ, ?_⟩
  · simpa only [J, Real.toNNReal_coe] using hderiv βt hst le_rfl
  · have hcont : ContinuousOn (fun x : ℝ => D βs x.toNNReal A)
        (Icc (βs : ℝ) (βt : ℝ)) := by
      intro x hx
      obtain ⟨hx0, hxs, hxt⟩ := hI x hx
      have h := (hderiv x.toNNReal hxs hxt).continuousWithinAt
      rw [Real.coe_toNNReal _ hx0] at h
      exact h.mono Icc_subset_Ici_self
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst' hcont
      (fun x hx => by
        obtain ⟨hx0, hxs, hxt⟩ := hI x (Ioo_subset_Icc_self hx)
        have hd := hderiv x.toNNReal hxs hxt
        rw [Real.coe_toNNReal _ hx0] at hd
        exact hd.mono fun _ hy => hx.1.le.trans hy.le) hJ
    simpa only [Real.toNNReal_coe, hstart] using hint.symm

end Z6
