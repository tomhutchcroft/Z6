module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Common.SeededScore
import Z6.Proofs.SingleMarkSeedFluxSq
import Z6.Common.SeededGeneratorOffset
public import Z6.Defs.Sec5
public import Z6.Assembly.MarkedAttachmentMeans
public import Z6.Foundations.Rerooting
public import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
public import Z6.Evolution.FutureVolumePairMomentUpperAux
public import Z6.Assembly.MomentGenerator
import Z6.Proofs.ShellSeedGrowthLowerBoundAux

/-!
# Terminal derivative of the second seeded volume moment
base:moments
-/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1189
open Auxiliary52 (Site Sample mass later seedLaw)
noncomputable section

abbrev U (L : ℕ) (s t : ℝ≥0) (A : Finset Site) :=
  susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L t) ^ 1) *
    ∫⁻ q, mass (later A q) ^ (1 + 1) ∂seedLaw L s t

abbrev D (L : ℕ) (s t : ℝ≥0) (A : Finset Site) := (seedSpatialMoment L s t 0 A).toReal
abbrev err (L : ℕ) (t : ℝ≥0) := finLift (fun A => attachRate L t 2 A - 1 +
    2 * normalizedVolume L t (A : Set Site) * (attachRate L t 1 A - 1))
abbrev F (K : Set Site) := (mass K).toReal
abbrev P (L : ℕ) (s t : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) :=
  (chiReal L s / (chiReal L t * A.card)) *
    ∫ q, F (later A q) * f (later A q) ∂seedLaw L s t
abbrev G (L : ℕ) (t : ℝ≥0) (K : Set Site) :=
  F K * (2 * F K * finLift (attachRate L t 1) K + zetaReal L t * finLift (attachRate L t 2) K)

variable {L : ℕ} {s t : ℝ≥0}

theorem scale_derivative (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    let J := flowG L t * chiReal L t
    HasDerivWithinAt (fun b => chiReal L b * zetaReal L b)
      ((chiReal L t * zetaReal L t) * ((3 + vRate L t) * J)) (Ici 0) t ∧
    HasDerivWithinAt (flowTime L) J (Ici 0) t := by
  intro J
  have hb : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hm := moment_generator hL ht
  have hg := (Auxiliary2967.flow_bounds hL ht hm.2.1).1
  have hp := chiReal_pos hb
  have hJ : J ≠ 0 := (mul_pos hg hp).ne'
  have hc : HasDerivWithinAt (chiReal L) (chiReal L t * J) (Ici 0) t := by
    convert Auxiliary2967.chi_deriv_of_pos hg hp using 1
    unfold J
    ring
  refine ⟨?_, (hc.log hp.ne').congr_deriv (by rw [mul_div_cancel_left₀ _ hp.ne'])⟩
  have hlog : HasDerivWithinAt (fun b => Real.log (flowV L b)) (vRate L t * J) (Ici 0) t := by
    convert hm.2.2.2.2.1.hasDerivWithinAt using 1
    rw [vRate, timeDeriv_eq _ t.coe_nonneg hb]
    exact div_mul_cancel₀ _ hJ
  have hV : HasDerivWithinAt (flowV L) (flowV L t * (vRate L t * J)) (Ici 0) t := by
    have hd := hlog.exp
    rw [Real.exp_log (flowV_pos hb)] at hd
    apply hd.congr_of_eventuallyEq_of_mem _ t.coe_nonneg
    have hnear := (ENNReal.continuous_ofReal.tendsto (t : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear] with b h
    exact (Real.exp_log (flowV_pos h)).symm
  have hd := hV.mul (hc.fun_pow 3)
  have he : (fun b => chiReal L b * zetaReal L b) =ᶠ[𝓝[Ici 0] (t : ℝ)]
      (fun b => flowV L b * chiReal L b ^ 3) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hb)] with b h
    unfold flowV
    field_simp
  apply (hd.congr_of_eventuallyEq_of_mem he t.coe_nonneg).congr_deriv
  simp only [flowV, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

theorem mass_moment (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (s : ℝ≥0) (A : Finset Site) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∫⁻ q, mass (later A q) ^ m ∂seedLaw L s t) < ⊤ ∧
    Integrable (fun q => F (later A q) ^ m) (seedLaw L s t) ∧
    (∫ q, F (later A q) ^ m ∂seedLaw L s t) =
      (∫⁻ q, mass (later A q) ^ m ∂seedLaw L s t).toReal := by
  have hf : (∫⁻ q, mass (later A q) ^ m ∂seedLaw L s t) < ⊤ :=
    Auxiliary1007.lintegral_later_pow_lt_top L ht s A m hm
  have hmeas : Measurable fun q => mass (later A q) ^ m :=
    (Bridge.measurable_coe_encard.comp (Auxiliary64.measurable_single A)).pow_const m
  refine ⟨hf, ?_, ?_⟩
  · simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hf.ne
  · simpa only [ENNReal.toReal_pow] using integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hf.ne)

theorem real_U (ht : (t : ℝ≥0∞) < criticalIntensity L) (s : ℝ≥0) (A : Finset Site) :
    (U L s t A).toReal = (chiReal L s / A.card) *
      (∫ q, F (later A q) ^ 2 ∂seedLaw L s t) / (chiReal L t * zetaReal L t) := by
  rw [(mass_moment ht s A 2 (Or.inr rfl)).2.2]
  simp only [U, pow_one, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (zero_le_one.trans (Auxiliary2967.zeta_one_at ht)), chiReal_coe, one_add_one_eq_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem real_D (ht : (t : ℝ≥0∞) < criticalIntensity L) (s : ℝ≥0)
    (A : Finset Site) (hA : A.Nonempty) :
    D L s t A = (chiReal L s / (chiReal L t * A.card)) *
      ∫ q, F (later A q) ∂seedLaw L s t := by
  have h := (mass_moment ht s A 1 (Or.inl rfl)).2.2
  simp only [pow_one] at h
  rw [D, ← Auxiliary52.posOp_one L s t hA, h]
  simp only [Auxiliary52.posOp, Pi.one_apply, mul_one, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_natCast, chiReal_coe]

private theorem err_eq (ht : (t : ℝ≥0∞) < criticalIntensity L) (K : Set Site) :
    F K * err L t K = G L t K / zetaReal L t - F K - 2 / zetaReal L t * F K ^ 2 := by
  have hz : 0 < zetaReal L t := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  by_cases hf : K.Finite
  · rw [← hf.coe_toFinset, G, err, finLift_coe, finLift_coe, finLift_coe]
    unfold normalizedVolume F mass
    field_simp
    ring
  · simp [G, F, mass, show K.encard = ⊤ from not_ne_iff.mp (mt Set.encard_ne_top_iff.mp hf)]

theorem flux_derivative (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (hA : A.Nonempty) :
    Integrable (fun q => G L t (later A q)) (seedLaw L s t) ∧
    HasDerivWithinAt (fun b : ℝ => ∫ q, F (later A q) ^ 2 ∂seedLaw L s b.toNNReal)
      (flowG L t * chiReal L t * ∫ q, G L t (later A q) ∂seedLaw L s t) (Ici (s : ℝ)) t := by
  obtain ⟨hi, he⟩ := StoppedSingleFutureVolumeMarkEvolution.seed_flux_sq_eq hL hst ht A hA
  dsimp only at he
  refine ⟨hi, ?_⟩
  open Common.SeededGenerator in
    obtain ⟨_, hd⟩ := seededScore_hasDerivWithinAt_of_inputs.{0}
      (fun _ _ _ J o forced _ f β => merger_generator_deriv_offset J o forced f β)
      hL 2 (by decide) A hA s hst ht
  have h := (hd (fun K => F K ^ 2) (fun K => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])).1 t hst le_rfl
  simp only [Real.toNNReal_coe] at h
  exact h.congr_deriv he

private theorem err_integral (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (hi : Integrable (fun q => G L t (later A q)) (seedLaw L s t)) :
    Integrable (fun q => F (later A q) * err L t (later A q)) (seedLaw L s t) ∧
    (∫ q, F (later A q) * err L t (later A q) ∂seedLaw L s t) =
      (∫ q, G L t (later A q) ∂seedLaw L s t) / zetaReal L t -
      (∫ q, F (later A q) ∂seedLaw L s t) -
      2 / zetaReal L t * (∫ q, F (later A q) ^ 2 ∂seedLaw L s t) := by
  have h1 := (mass_moment ht s A 1 (Or.inl rfl)).2.1
  simp only [pow_one] at h1
  have h2 := ((mass_moment ht s A 2 (Or.inr rfl)).2.1).const_mul (2 / zetaReal L t)
  have h3 := (hi.div_const (zetaReal L t)).sub h1
  simp_rw [err_eq ht]
  refine ⟨h3.sub h2, ?_⟩
  erw [integral_sub h3 h2, integral_sub (hi.div_const _) h1, integral_div, integral_const_mul]

private theorem algebra (a b x z r e g m v : ℝ) (hx : 0 < x) (hz : 0 < z) :
    (a / b * (r * g) * (x * z) - a / b * e * (x * z * ((3 + v) * r))) / (x * z) ^ 2 =
      r * (a / (x * b) * m + a / (x * b) * (g / z - m - 2 / z * e) -
        (1 + v) * (a / b * e / (x * z))) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

theorem derivative (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (hA : A.Nonempty) :
    U L s t A < ⊤ ∧
    Integrable (fun q => F (later A q) * err L t (later A q)) (seedLaw L s t) ∧
    HasDerivWithinAt (fun b : ℝ => (U L s b.toNNReal A).toReal)
      (flowG L t * chiReal L t * (D L s t A + P L s t (err L t) A -
        (1 + vRate L t) * (U L s t A).toReal)) (Ici (s : ℝ)) t := by
  have hz : 0 < zetaReal L t := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hx := Auxiliary2967.chi_pos_at ht
  obtain ⟨hi, hd⟩ := flux_derivative hL hst ht A hA
  obtain ⟨he, heq⟩ := err_integral ht A hi
  refine ⟨ENNReal.mul_lt_top (ENNReal.div_lt_top
    (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hst).trans_lt ht)).ne ?_)
    (mass_moment ht s A 2 (Or.inr rfl)).1, he, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
      (Nat.cast_ne_zero.mpr hA.card_pos.ne')) (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')
  have hd' := (hd.const_mul (chiReal L s / A.card)).div
    ((scale_derivative hL ht).1.mono (Ici_subset_Ici.mpr s.coe_nonneg)) (mul_pos hx hz).ne'
  apply HasDerivWithinAt.congr_of_eventuallyEq_of_mem _ _ (NNReal.coe_le_coe.mpr hst)
    (f := fun b : ℝ => (chiReal L s / A.card) *
      (∫ q, F (later A q) ^ 2 ∂seedLaw L s b.toNNReal) / (chiReal L b * zetaReal L b))
  · apply hd'.congr_deriv
    rw [real_U ht, real_D ht s A hA, P, heq, Real.toNNReal_coe]
    exact algebra _ _ _ _ _ _ _ _ _ hx hz
  · have hb : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
    have hnear := (ENNReal.continuous_ofReal.tendsto (t : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with b h hb'
    rw [real_U (t := b.toNNReal) h, Real.coe_toNNReal _ (s.coe_nonneg.trans hb')]

abbrev N (L : ℕ) (s : ℝ≥0) (f : Finset Site → ℝ) :=
  eLpNorm (fun q => finLift f q.1) 1 (rootedLaw L s)

theorem vb_sum (hs : (s : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) :
    volumeBiased L s f = ∑' A : Finset Site, Auxiliary52.wgt L s A * f A := by
  rw [volumeBiased_eq_tsum hs, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro A
  simp only [Auxiliary52.wgt, Auxiliary52.rootShape, Measure.map_apply (Bridge.measurable_cluster _)
    (measurableSet_singleton _), Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
  ac_rfl

theorem norm_sum (L : ℕ) (s : ℝ≥0) (f : Finset Site → ℝ) :
    N L s f = ∑' A, Auxiliary52.wgt L s A * ENNReal.ofReal |f A| := by
  rw [N, eLpNorm_one_eq_lintegral_eNorm]
  have h : Measurable fun C => ‖finLift f C‖ₑ := (Auxiliary52.meas_finLift f).eNorm
  rw [← lintegral_map h measurable_fst, ← Auxiliary52.marginal, Auxiliary52.marginal_atoms, lintegral_sum_measure]
  apply tsum_congr
  intro A
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, finLift_coe, Real.eNorm_eq_ofReal_abs]
  exact ((Auxiliary52.meas_finLift f).comp measurable_fst).aestronglyMeasurable

theorem norm_le_vb (hs : (s : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ)
    (g : Set Site → ℝ≥0∞) (h : ∀ A : Finset Site, ENNReal.ofReal |f A| ≤ g A) :
    N L s f ≤ volumeBiased L s g := by
  rw [norm_sum, vb_sum hs]
  exact tsum_le_tsum fun A => mul_le_mul_right (h A) _

theorem transport (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ) (hf : Measurable f) :
    N L s (P L s t f) ≤ volumeBiased L t (fun K => ENNReal.ofReal |f K|) := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  rw [← Auxiliary52.pos_mean L hst ht _ hf.abs.ennreal_ofReal]
  apply norm_le_vb hs
  intro A
  rw [finLift_coe, Auxiliary52.posOp, P, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  have he : chiReal L s / (chiReal L t * A.card) =
      (susceptibility L s / (susceptibility L t * A.card)).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, chiReal_coe, chiReal_coe]
  rw [he, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul' ENNReal.ofReal_toReal_le ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro q
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (show 0 ≤ F (later A q) from ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

theorem initial (hs : (s : ℝ≥0∞) < criticalIntensity L) :
    N L s (fun A => (U L s s A).toReal - 1) ≤ ENNReal.ofReal 2 := by
  have hz : 0 < zetaReal L s := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at hs)
  have he (A : Finset Site) : (U L s s A).toReal = P L s s (normalizedVolume L s) A := by
    have hp : (fun q => F (later A q) * normalizedVolume L s (later A q)) =
        fun q => F (later A q) ^ 2 / zetaReal L s := by
      funext q
      rw [sq, mul_div_assoc]
      rfl
    rw [real_U hs, P, hp, integral_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hZ : N L s (P L s s (normalizedVolume L s)) ≤ 1 := by
    refine (transport le_rfl hs _ (Bridge.measurable_coe_encard.ennreal_toReal.div_const _)).trans ?_
    have h := Auxiliary2967.volumeBiased_normalizedVolume_pow hs 1
    have hnn (K : Set Site) : 0 ≤ normalizedVolume L s K := div_nonneg ENNReal.toReal_nonneg hz.le
    have hne := (mul_pos (Auxiliary2967.chi_pos_at hs) hz).ne'
    simp only [pow_one, one_add_one_eq_two, volumeMoment_two, volumeSecondMoment_toReal_eq hs,
      div_self hne, ENNReal.ofReal_one] at h
    change volumeBiased L s (fun K => ENNReal.ofReal |normalizedVolume L s K|) ≤ 1
    simp_rw [abs_of_nonneg (hnn _)]
    exact h.le
  have hone := Auxiliary2967.vb_one hs
  rw [vb_sum hs] at hone
  rw [norm_sum] at hZ ⊢
  have hadd : ENNReal.ofReal 2 = 1 + 1 := by norm_num
  rw [hadd]
  refine le_trans ?_ (add_le_add hZ hone.le)
  rw [← tsum_add]
  apply tsum_le_tsum
  intro A
  dsimp only
  rw [← mul_add, he]
  apply mul_le_mul_right
  simpa only [abs_one, ENNReal.ofReal_add (abs_nonneg _) zero_le_one, ENNReal.ofReal_one]
    using ENNReal.ofReal_le_ofReal (abs_sub (P L s s (normalizedVolume L s) A) 1)

private theorem young (x y z v r : ℝ) (hr : 0 < r) (hv : |v| ≤ 14 * r) :
    |y - 1 + 2 * z * (x - 1)| ≤ 6 * r * (1 + z ^ 2) +
      r⁻¹ * ((x - 1)^2 + (y - (1 + v/3))^2) := by
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_add r (6 * r * _), ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul]
  have hv' := mul_le_mul_of_nonneg_left hv hr.le
  have hv1 := mul_le_mul_of_nonneg_left (le_abs_self v) hr.le
  have hv2 := mul_le_mul_of_nonneg_left (neg_le_abs v) hr.le
  rw [← abs_of_pos hr, ← abs_mul]
  rw [abs_of_pos hr]
  apply abs_le.mpr
  constructor
  · nlinarith only [hv', hv2, sq_nonneg r, sq_nonneg (r + (y - (1 + v/3))),
      sq_nonneg (r*z + (x - 1)), sq_nonneg (r*z), sq_nonneg (y - (1 + v/3))]
  · nlinarith only [hv', hv1, sq_nonneg r, sq_nonneg (r - (y - (1 + v/3))),
      sq_nonneg (r*z - (x - 1)), sq_nonneg (r*z), sq_nonneg (y - (1 + v/3))]

theorem error_bound (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {r B : ℝ} (hr : 0 < r) (hv : |vRate L t| ≤ 14 * r)
    (heta : eta1 L t + eta2 L t ≤ ENNReal.ofReal (2 * r ^ 2))
    (hz : (volumeMoment L t 3).toReal / (chiReal L t * zetaReal L t ^ 2) ≤ B) :
    N L s (P L s t (err L t)) ≤ ENNReal.ofReal ((6 * (1 + B) + 2) * r) := by
  have hzeta : 0 < zetaReal L t := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hB : 0 ≤ B := (div_nonneg ENNReal.toReal_nonneg
    (mul_pos (Auxiliary2967.chi_pos_at ht) (sq_pos_of_pos hzeta)).le).trans hz
  let g := fun K => (1 : ℝ≥0∞) + ENNReal.ofReal (normalizedVolume L t K) ^ 2
  let X := finLift fun A => ENNReal.ofReal ((attachRate L t 1 A -
    volumeBiasedReal L t (finLift (attachRate L t 1))) ^ 2)
  let Y := finLift fun A => ENNReal.ofReal (centredD2 L t A ^ 2)
  have hg : volumeBiased L t g ≤ ENNReal.ofReal (1 + B) := by
    rw [Auxiliary2967.vb_add ht (fun _ => 1) (fun K => ENNReal.ofReal (normalizedVolume L t K) ^ 2),
      Auxiliary2967.volumeBiased_normalizedVolume_pow ht, Auxiliary2967.vb_one ht, ENNReal.ofReal_add zero_le_one hB,
      ENNReal.ofReal_one]
    exact add_le_add_right (ENNReal.ofReal_le_ofReal hz) _
  have he : volumeBiased L t (fun K => X K + Y K) ≤ ENNReal.ofReal (2 * r^2) := by
    rw [Auxiliary2967.vb_add ht]
    exact heta
  refine (transport hst ht _ (Auxiliary52.meas_finLift _)).trans ?_
  refine (Auxiliary2967.vb_linear_bound ht _ g (fun K => X K + Y K)
    (ENNReal.ofReal (6*r)) (ENNReal.ofReal r⁻¹)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ?_).trans ?_
  · intro A _
    obtain ⟨_, h2, h1⟩ := marked_attachment_means hL ht
    dsimp only [err, g, X, Y]
    rw [finLift_coe, finLift_coe, finLift_coe, h1, centredD2, h2]
    have hn : 0 ≤ normalizedVolume L t A := div_nonneg ENNReal.toReal_nonneg hzeta.le
    have h := ENNReal.ofReal_le_ofReal (young (attachRate L t 1 A) (attachRate L t 2 A)
      (normalizedVolume L t A) _ r hr hv)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_pow hn,
      ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    exact h
  · refine (add_le_add (mul_le_mul_right hg _) (mul_le_mul_right he _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp)

theorem time_mono (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    flowTime L s ≤ flowTime L t :=
  Real.log_le_log (Auxiliary2967.chi_pos_at ((ENNReal.coe_le_coe.mpr hst).trans_lt ht))
    (Auxiliary2967.chi_mono_at hst ht)

theorem jacobian_pos (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L t * chiReal L t :=
  mul_pos (Auxiliary2967.flow_bounds hL ht (moment_generator hL ht).2.1).1 (Auxiliary2967.chi_pos_at ht)

theorem intensity_mem {x : ℝ} (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
    s ≤ x.toNNReal ∧ x.toNNReal ≤ t ∧ (x.toNNReal : ℝ) = x := by
  have he := Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)
  exact ⟨NNReal.coe_le_coe.mp (he.symm ▸ hx.1), NNReal.coe_le_coe.mp (he.symm ▸ hx.2), he⟩

theorem slopes (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (ht0 : 1/2 ≤ (t : ℝ))
    (ha : entryS0 L / 2 ≤ flowTime L t) (hb : flowTime L t ≤ T)
    {r : ℝ} (hr : 0 < r) (hr' : r^2 ≤ 1/100) (hl : flowLambda L t ≤ 2*r^2) :
    |gRate L t| ≤ 1/2 ∧ |vRate L t| ≤ 1/2 ∧ |vRate L t| ≤ 14*r ∧
    eta1 L t + eta2 L t ≤ ENNReal.ofReal (2*r^2) := by
  have h := H.1.2.2.2 (t : ℝ) t.2 (by simpa using ht) ha hb
  have hp := flowLambda_pos hL (show 0 < (t : ℝ) by linarith) (by simpa using ht)
  have hd : δ ≤ 1e-5 := H.1.2.1
  have hg : |gRate L t / flowLambda L t| ≤ 7 := by
    have := abs_le.mp h.1
    exact abs_le.mpr (by constructor <;> linarith)
  have hv : |vRate L t / flowLambda L t| ≤ 7 := by
    have := abs_le.mp h.2.1
    exact abs_le.mpr (by constructor <;> linarith)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at hg hv
  refine ⟨by linarith, by linarith, by nlinarith [sq_nonneg (r-1)], ?_⟩
  have he := h.2.2.2.1
  simp only [Real.toNNReal_coe] at he
  exact (le_add_right le_rfl).trans (he.trans (ENNReal.ofReal_le_ofReal hl))

abbrev dIntegrand (L : ℕ) (x : ℝ) :=
  flowG L x * chiReal L x * Real.sqrt (eta1 L x.toNNReal).toReal

theorem D_bound (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {r h : ℝ} (hr : 0 < r) (hh : flowTime L t - flowTime L s ≤ h)
    (he : ∀ u : ℝ≥0, s ≤ u → u ≤ t → eta1 L u ≤ ENNReal.ofReal (2*r^2))
    (hi : IntervalIntegrable (dIntegrand L) volume (s : ℝ) (t : ℝ))
    (hd : N L s (fun A => D L s t A - 1) ≤
      ENNReal.ofReal (∫ x in (s : ℝ)..(t : ℝ), dIntegrand L x)) :
    N L s (fun A => D L s t A - 1) ≤ ENNReal.ofReal (2*h*r) := by
  have hab : (s : ℝ) ≤ t := hst
  let g := fun x => flowTime L x * (2*r)
  let g' := fun x => flowG L x * chiReal L x * (2*r)
  have hg (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivWithinAt g (g' x) (Ici (s : ℝ)) x := by
    obtain ⟨_, hxt, heq⟩ := intensity_mem hx
    have dh := (scale_derivative hL ((ENNReal.coe_le_coe.mpr hxt).trans_lt ht)).2
    rw [heq] at dh
    exact (dh.mul_const _).mono (Ici_subset_Ici.mpr s.coe_nonneg)
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (g := g) (g' := g') (fun x hx => ((hg x hx).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun x hx => (hg x (Ioo_subset_Icc_self hx)).mono
      (fun _ hy => hx.1.le.trans (le_of_lt hy)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi) ?_) ?_
  · intro x hx
    obtain ⟨hsx, hxt, heq⟩ := intensity_mem (Ioo_subset_Icc_self hx)
    have hp := jacobian_pos hL ((ENNReal.coe_le_coe.mpr hxt).trans_lt ht)
    rw [heq] at hp
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he _ hsx hxt)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    nlinarith
  · dsimp only [g]
    nlinarith [mul_le_mul_of_nonneg_right hh hr.le]

end
end Auxiliary1189
end Z6
