module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.RootedLaw
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedMixedEndPairForcingBound

/-!
# Bounded attachment tests
Decompose the two marks along the Fourier mark, and estimate the orthogonal block by the boundary
pairing and the compressed operator norm.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary437

open Auxiliary265

private abbrev Mark := Set (Fin 6 → ℤ) → ℂ

section Contact

open Auxiliary93
open scoped Pointwise

private theorem cov_finset {θ : UnitAddTorus (Fin 6)} {f : Mark}
    (hf : IsCovariant θ f) : Cov θ f := by
  intro A z
  rw [← Auxiliary257.finset_vadd_eq_image, Finset.coe_vadd_finset]
  exact hf _ A.finite_toSet z

private theorem cov_set {θ : UnitAddTorus (Fin 6)} {f : Mark}
    (hf : Cov θ f) : IsCovariant θ f := by
  intro A hA z
  obtain ⟨B, rfl⟩ := hA.exists_finset_coe
  simpa only [← Auxiliary257.finset_vadd_eq_image, Finset.coe_vadd_finset] using hf B z

private theorem contact_covariant {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Mark) (hgc : IsCovariant θ g) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    IsCovariant θ (contactOperator L β g) :=
  cov_set (contact_cov hL hβ g (cov_finset hgc) (energy_finite hβ g hg))

private theorem contact_pair_row {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Mark) (hgc : Cov θ g) (hf : energy L β f < ⊤) (hg : energy L β g < ⊤) :
    clusterInner L β f (contactOperator L β g) =
      (∑' A, (rootProb L β A).toReal * (conj (f A) * row L β g A)) /
        ((flowG L β * chiReal L β : ℝ) : ℂ) / (chiReal L β : ℂ) := by
  unfold clusterInner
  rw [(weighted_data hβ (fun A => conj (f A) * contactOperator L β g A)
    (mass_prod_finite f _ hf (contact_energy hL hβ g hgc hg))).2]
  congr 1
  rw [← tsum_div_eq]
  refine tsum_congr fun A => ?_
  rw [(contact_at hL hβ g hgc hg A).2.2, rootedMass]
  obtain rfl | ha := A.eq_empty_or_nonempty
  · rw [rootProb, rootProb_eq]
    simp
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  have hd : ((flowG L β * chiReal L β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Auxiliary243.flowG_pos hL hβ) (chi_pos hβ)).ne'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast] at *
  field_simp [hd, hn]

private theorem inner_conj (L : ℕ) (β : ℝ≥0) (f g : Mark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  rw [clusterInner, ← Auxiliary45.volumeBiasedComplex_conj, clusterInner]
  congr 1
  funext ω K
  rw [map_mul, starRingEnd_self_apply, mul_comm]

private theorem contact_symm {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Mark) (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) < ⊤) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    clusterInner L β f (contactOperator L β g) =
      clusterInner L β (contactOperator L β f) g := by
  have he := energy_finite hβ f hf
  have he' := energy_finite hβ g hg
  rw [← inner_conj L β g (contactOperator L β f),
    contact_pair_row hL hβ f g (cov_finset hgc) he he',
    contact_pair_row hL hβ g f (cov_finset hfc) he' he,
    edge_flip hL hβ f g (cov_finset hfc) (cov_finset hgc) he he',
    map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2
  exact tsum_congr fun C => by simp only [map_mul, Complex.conj_ofReal, mul_comm (conj (g C)), starRingEnd_self_apply]

private theorem cov_mul {θ : UnitAddTorus (Fin 6)} (a : ℂ) {f : Mark}
    (hf : IsCovariant θ f) : IsCovariant θ (fun A => a * f A) := by
  intro A hA z
  dsimp only
  rw [hf A hA z]
  ring

private theorem contact_mul (L : ℕ) (β : ℝ≥0) (a : ℂ) (f : Mark) :
    contactOperator L β (fun A => a * f A) =
      fun A => a * contactOperator L β f A := by
  funext A
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    simp only [contactOperator, finLift_coe]
    simp_rw [show ∀ x y : ℂ, x * (a * y) = a * (x * y) by intros; ring,
      tsum_mul_left, integral_const_mul]
    ring
  · simp [contactOperator, finLift, hA]

end Contact

variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)} {f g : Set (Fin 6 → ℤ) → ℂ}

private theorem contact_fin (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤) : nsq L β (contactOperator L β f) < ⊤ := by
  have ht := Auxiliary93.contact_energy hL hβ f (cov_finset hc) (Auxiliary93.energy_finite hβ f hf)
  rw [nsq, volumeBiased, Auxiliary93.root_mass_lintegral hβ (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2)]
  exact ENNReal.div_lt_top ht.ne (susceptibility_ne_zero' L β)

private noncomputable abbrev n (L : ℕ) (β : ℝ≥0) (f : Mark) :=
  Real.sqrt (nsq L β f).toReal

private noncomputable abbrev Q (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (f : Mark) :=
  f - markProjection L β θ f

private theorem cs (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    ‖clusterInner L β f g‖ ≤ n L β f * n L β g := by
  simpa only [n, Real.sqrt_eq_rpow] using norm_inner_le hβ hf.ne hg.ne

private theorem self (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    ‖clusterInner L β f f‖ = (nsq L β f).toReal := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  have e : clusterInner L β f f = ((nsq L β f).toReal : ℂ) := by
    change _ = ((volumeBiased L β (fun K => ‖f K‖ₑ ^ 2)).toReal : ℂ)
    rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
    congr 1
    funext _ A
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [e, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

private theorem mul_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℂ) (hf : nsq L β f < ⊤) : nsq L β (fun A => a * f A) < ⊤ := by
  rw [nsq_const_mul hβ]
  exact ENNReal.mul_lt_top (by finiteness) hf

private theorem sub_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) : nsq L β (f - g) < ⊤ := by
  rw [show f - g = fun A => f A + (-1 : ℂ) * g A by ext1; simp [sub_eq_add_neg]]
  exact (nsq_add_le hβ _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hf, ENNReal.mul_lt_top (by simp) (mul_fin hβ _ hg)⟩)

private theorem sub_right (hβ : (β : ℝ≥0∞) < criticalIntensity L) {w : Mark}
    (hw : nsq L β w < ⊤) (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    clusterInner L β w (f - g) = clusterInner L β w f - clusterInner L β w g := by
  rw [show f - g = fun A => f A + (-1 : ℂ) * g A by ext1; simp [sub_eq_add_neg],
    inner_add_right hβ hw.ne hf.ne (mul_fin hβ _ hg).ne, inner_const_mul_right,
    neg_one_mul, sub_eq_add_neg]

private theorem proj_eq (hφ : 0 < phi L β θ) (f : Mark) :
    markProjection L β θ f = fun A =>
      (clusterInner L β (fourierMark θ) f / (phi L β θ : ℂ)) * fourierMark θ A := by
  funext A
  rw [markProjection, normalizedMark_eq, inner_const_mul_left, Complex.conj_ofReal]
  have he : (((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ) ^ 2 = (phi L β θ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hφ.le, Complex.ofReal_inv]
  rw [div_eq_mul_inv, ← he]
  ring

private theorem x_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    nsq L β (fourierMark θ) < ⊤ := (nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top

private theorem proj_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (f : Mark) : nsq L β (markProjection L β θ f) < ⊤ := by
  rw [proj_eq hφ]
  exact mul_fin hβ _ (x_fin hβ θ)

private theorem proj_cov (hφ : 0 < phi L β θ) (f : Mark) :
    IsCovariant θ (markProjection L β θ f) := by
  rw [proj_eq hφ]
  exact cov_mul _ (isCovariant_fourierMark θ)

private theorem q_cov (hφ : 0 < phi L β θ) (hc : IsCovariant θ f) :
    IsCovariant θ (Q L β θ f) := by
  intro A ha z
  simp only [Q, Pi.sub_apply, hc A ha z, proj_cov hφ f A ha z, mul_sub]

private theorem q_orth (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (hf : nsq L β f < ⊤) : clusterInner L β (fourierMark θ) (Q L β θ f) = 0 := by
  rw [Q, sub_right hβ (x_fin hβ θ) hf (proj_fin hβ hφ f), proj_eq hφ,
    inner_const_mul_right, inner_fourierMark_self hβ, div_mul_cancel₀ _ (by exact_mod_cast hφ.ne'),
    sub_self]

private theorem q_pair (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) :
    clusterInner L β f (Q L β θ g) = clusterInner L β f g := by
  rw [Q, sub_right hβ hf hg (proj_fin hβ hφ g), proj_eq hφ, inner_const_mul_right,
    ← inner_conj L β (fourierMark θ) f, ho, map_zero, mul_zero, sub_zero]

private theorem q_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (hf : nsq L β f < ⊤) : n L β (Q L β θ f) ≤ n L β f := by
  have hq := sub_fin hβ hf (proj_fin hβ hφ f)
  have he := cs hβ hq hf
  rw [← q_pair hβ hφ hq hf (q_orth hβ hφ hf), self hβ] at he
  have hs : n L β (Q L β θ f) ^ 2 = (nsq L β (Q L β θ f)).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  nlinarith [show 0 ≤ n L β f from Real.sqrt_nonneg _]

private theorem bounded_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : ∃ F : ℝ, ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F) :
    nsq L β f < ⊤ := by
  obtain ⟨F, hF⟩ := hf
  let b := ENNReal.ofReal F ^ 2
  have hb : volumeBiased L β (fun _ => b * 1) < ⊤ := by
    rw [volumeBiased_const_mul hβ, volumeBiased_one hβ, mul_one]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ hb
  unfold nsq volumeBiased
  refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
  filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hω
  have h := hF hω.toFinset (hω.toFinset_nonempty.mpr ⟨0, mem_cluster_self ω 0⟩)
  rw [Set.Finite.coe_toFinset] at h
  simp only [mul_one]
  exact mul_le_mul_right (pow_le_pow_left' (by
    rw [← show ENNReal.ofReal ‖f (cluster ω 0)‖ = (‖f (cluster ω 0)‖₊ : ℝ≥0∞) from ofReal_norm _]
    exact ENNReal.ofReal_le_ofReal h) 2) _

private theorem rooted_pair (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    Integrable (fun q => conj (f q.1) * g q.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw _ _ _).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simp_rw [eNorm_mul, ← ofReal_norm (x := conj _), Complex.norm_conj, ofReal_norm]
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖f A‖ₑ * ‖g A‖ₑ), volumeBiased]
  refine ENNReal.div_lt_top (ne_top_of_le_ne_top ?_ (lintegral_cs hβ
    (fun K => ‖f K‖ₑ) (fun K => ‖g K‖ₑ))) (susceptibility_ne_zero' L β)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg.ne)) (susceptibility_lt_top hβ).ne

private theorem flip (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    conj (clusterInner L β f (contactOperator L β g)) =
      clusterInner L β g (contactOperator L β f) := by
  rw [inner_conj, contact_symm hL hβ g f hgc hfc hg hf]

private theorem parallel_term (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (f g : Mark) {s : ℂ}
    (hs : s = clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ))) :
    clusterInner L β (markProjection L β θ f) (contactOperator L β (markProjection L β θ g)) =
      ((s.re / phi L β θ ^ 2 : ℝ) : ℂ) * clusterInner L β f (fourierMark θ) *
        clusterInner L β (fourierMark θ) g := by
  have he : conj s = s := by
    rw [hs, flip hL hβ (isCovariant_fourierMark θ) (isCovariant_fourierMark θ)
      (x_fin hβ θ) (x_fin hβ θ)]
  have hr : (s.re : ℂ) = s := by rw [Complex.re_eq_add_conj, he]; ring
  rw [proj_eq hφ, proj_eq hφ, contact_mul, inner_const_mul_left, inner_const_mul_right,
    map_div₀, inner_conj, Complex.conj_ofReal, ← hs, Complex.ofReal_div,
    Complex.ofReal_pow, hr]
  ring

private theorem n_nonneg (L : ℕ) (β : ℝ≥0) (f : Mark) : 0 ≤ n L β f := Real.sqrt_nonneg _

private theorem cross_term (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c : ℝ} (hc : 0 < c) (hφ : c ≤ phi L β θ)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) (hL : 1 ≤ L) :
    ‖clusterInner L β (Q L β θ f) (contactOperator L β (markProjection L β θ g))‖ ≤
      1 / Real.sqrt c * Real.sqrt (markVariance L β θ).toReal * n L β f * n L β g := by
  have hp := hc.trans_le hφ
  have hx := x_fin hβ θ
  have ht := contact_fin hL hβ (isCovariant_fourierMark θ) hx
  have hq := sub_fin hβ hf (proj_fin hβ hp f)
  have hm := mul_fin hβ (markRayleigh L β θ) hx
  have hr := cs hβ hq (sub_fin hβ ht hm)
  rw [sub_right hβ hq ht hm, inner_const_mul_right, ← inner_conj L β (fourierMark θ),
    q_orth hβ hp hf, map_zero, mul_zero, sub_zero] at hr
  have ha := cs hβ hx hg
  have hx' : n L β (fourierMark θ) = Real.sqrt (phi L β θ) := by
    rw [n, (nsq_fourierMark hβ θ).1, ENNReal.toReal_ofReal hp.le]
  rw [hx'] at ha
  have hcoef : ‖clusterInner L β (fourierMark θ) g / (phi L β θ : ℂ)‖ ≤
      1 / Real.sqrt c * n L β g := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
    refine (div_le_div_of_nonneg_right ha hp.le).trans ?_
    rw [show Real.sqrt (phi L β θ) * n L β g / phi L β θ =
        1 / Real.sqrt (phi L β θ) * n L β g by
      field_simp
      rw [Real.sq_sqrt hp.le, mul_comm]]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr hc) (Real.sqrt_le_sqrt hφ)) (n_nonneg _ _ _)
  rw [proj_eq hp, contact_mul, inner_const_mul_right, norm_mul]
  refine (mul_le_mul hcoef hr (norm_nonneg _) (mul_nonneg (by positivity)
    (n_nonneg _ _ _))).trans ?_
  change _ * (n L β (Q L β θ f) * Real.sqrt (markVariance L β θ).toReal) ≤ _
  rw [show 1 / Real.sqrt c * Real.sqrt (markVariance L β θ).toReal * n L β f * n L β g =
    1 / Real.sqrt c * n L β g * (n L β f * Real.sqrt (markVariance L β θ).toReal) by ring]
  have := n_nonneg L β g
  gcongr
  exact q_le hβ hp hf

private noncomputable abbrev B (L : ℕ) (β : ℝ≥0) :=
  markedBlock L β (fun _ _ _ _ => 1)

private noncomputable abbrev compressed (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :=
  F22.clusterOperatorNorm L β θ (fun f => Q L β θ (B L β (Q L β θ f)))

private theorem size_eq (hf : nsq L β f < ⊤) :
    nsq L β f ^ (1 / 2 : ℝ) = ENNReal.ofReal (n L β f) := by
  rw [n, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num), ENNReal.ofReal_toReal hf.ne]

private theorem proj_zero (hφ : 0 < phi L β θ)
    (ho : clusterInner L β (fourierMark θ) f = 0) : markProjection L β θ f = 0 := by
  rw [proj_eq hφ, ho]
  ext1
  simp

private theorem block_unit (hφ : 0 < phi L β θ)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) (hu : n L β f ≤ 1) :
    nsq L β (B L β f) ^ (1 / 2 : ℝ) ≤ F22.operatorProfileError L β θ := by
  let u : clusterHilbert L β θ := ⟨f, hc, hf⟩
  have hb : nsq L β f ^ (1 / 2 : ℝ) ≤ 1 := by rwa [size_eq hf, ENNReal.ofReal_le_one]
  unfold F22.operatorProfileError F22.clusterOperatorNorm
  refine le_iSup_of_le u (le_iSup_of_le hb ?_)
  change _ ≤ nsq L β (B L β f - _ • markProjection L β θ f) ^ (1 / 2 : ℝ)
  rw [proj_zero hφ ho, smul_zero, sub_zero]

private theorem block_fin (hφ : 0 < phi L β θ)
    (he : F22.operatorProfileError L β θ < ⊤)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) (hu : n L β f ≤ 1) :
    nsq L β (B L β f) < ⊤ := by
  have h := (block_unit hφ hc hf ho hu).trans_lt he
  by_contra! hh
  rw [top_le_iff.mp hh, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

-- The profile correction vanishes on the range of Q. The outer Q is contractive.
private theorem compressed_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (he : F22.operatorProfileError L β θ < ⊤) :
    compressed L β θ ≤ F22.operatorProfileError L β θ := by
  refine iSup_le fun u => iSup_le fun hu => ?_
  obtain ⟨f, hc, hf⟩ := u
  change nsq L β f < ⊤ at hf
  change nsq L β f ^ (1 / 2 : ℝ) ≤ 1 at hu
  rw [size_eq hf, ENNReal.ofReal_le_one] at hu
  have hq := sub_fin hβ hf (proj_fin hβ hφ f)
  have hunit := (q_le hβ hφ hf).trans hu
  have hb := block_fin hφ he (q_cov hφ hc) hq (q_orth hβ hφ hf) hunit
  refine le_trans ?_ (block_unit hφ (q_cov hφ hc) hq (q_orth hβ hφ hf) hunit)
  change nsq L β (Q L β θ (B L β (Q L β θ f))) ^ (1 / 2 : ℝ) ≤ _
  rw [size_eq (sub_fin hβ hb (proj_fin hβ hφ _)), size_eq hb]
  exact ENNReal.ofReal_le_ofReal (q_le hβ hφ hb)

private theorem unit_pair (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (he : F22.operatorProfileError L β θ < ⊤)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) (hu : n L β f = 1) :
    ‖clusterInner L β f (B L β f)‖ ≤ (compressed L β θ).toReal := by
  have hb := block_fin hφ he hc hf ho hu.le
  have hq := sub_fin hβ hb (proj_fin hβ hφ (B L β f))
  rw [← q_pair hβ hφ hf hb ho]
  refine (cs hβ hf hq).trans ?_
  rw [hu, one_mul]
  have hop := (compressed_le hβ hφ he).trans_lt he
  apply (ENNReal.ofReal_le_iff_le_toReal hop.ne).mp
  rw [← size_eq hq]
  have hunit : nsq L β f ^ (1 / 2 : ℝ) ≤ 1 := by rw [size_eq hf, hu, ENNReal.ofReal_one]
  refine le_iSup_of_le (⟨f, hc, hf⟩ : clusterHilbert L β θ) (le_iSup_of_le hunit ?_)
  change _ ≤ nsq L β (Q L β θ (B L β (Q L β θ f))) ^ (1 / 2 : ℝ)
  rw [show Q L β θ f = f by rw [Q, proj_zero hφ ho, sub_zero]]

-- A null mark has zero pairing even without normalization.
private theorem block_pair (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hφ : 0 < phi L β θ)
    (he : F22.operatorProfileError L β θ < ⊤)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) :
    nsq L β (B L β f) < ⊤ ∧
    ‖clusterInner L β f (B L β f)‖ ≤ (compressed L β θ).toReal * n L β f ^ 2 := by
  rcases (n_nonneg L β f).eq_or_lt with hz | hp
  · have hf0 : nsq L β f = 0 := by
      rw [← ENNReal.ofReal_toReal hf.ne, ← Real.sq_sqrt ENNReal.toReal_nonneg,
        ← show 0 = Real.sqrt (nsq L β f).toReal from hz]
      simp
    refine ⟨block_fin hφ he hc hf ho (hz.symm.le.trans zero_le_one), ?_⟩
    rw [inner_eq_zero_of_nsq_zero hβ _ hf0, norm_zero]
    positivity
  let a := n L β f
  let u : Mark := fun A => ((a⁻¹ : ℝ) : ℂ) * f A
  have huf := mul_fin hβ ((a⁻¹ : ℝ) : ℂ) hf
  have huo : clusterInner L β (fourierMark θ) u = 0 := by
    unfold u
    rw [inner_const_mul_right, ho, mul_zero]
  have hu : n L β u = 1 := by
    have hs : (nsq L β f).toReal = a ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
    have ha : 0 < a := hp
    simp only [u, n, nsq_const_mul hβ, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      hs]
    rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, Real.sqrt_one]
  have hb := block_fin hφ he (cov_mul _ hc) huf huo hu.le
  have hi := unit_pair hβ hφ he (cov_mul _ hc) huf huo hu
  have hu' : f = fun A => (a : ℂ) * u A := by
    funext A
    dsimp only [u]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_mul]
  change _ ∧ _ ≤ _ * a ^ 2
  rw [hu', B, markedBlock_const_mul, inner_const_mul_left, inner_const_mul_right,
    Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine ⟨mul_fin hβ _ hb, ?_⟩
  rw [← mul_assoc, ← sq, mul_comm (a ^ 2)]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

private theorem contact_sq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (he : F22.operatorProfileError L β θ < ⊤)
    (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (ho : clusterInner L β (fourierMark θ) f = 0) {H : ℝ}
    (hb : boundaryMass L β < ⊤)
    (hd : ‖clusterInner L β f (contactOperator L β (contactOperator L β f) - B L β f)‖ ≤
      (boundaryMass L β).toReal * H * H) :
    nsq L β (contactOperator L β f) ≤
      compressed L β θ * ENNReal.ofReal (n L β f ^ 2) +
        boundaryMass L β * ENNReal.ofReal (H ^ 2) := by
  have ht := contact_fin hL hβ hc hf
  have htc := contact_covariant hL hβ f hc hf
  obtain ⟨hbf, hi⟩ := block_pair hβ hφ he hc hf ho
  rw [sub_right hβ hf (contact_fin hL hβ htc ht) hbf,
    contact_symm hL hβ f _ hc htc hf ht] at hd
  have hop := (compressed_le hβ hφ he).trans_lt he
  rw [← ENNReal.toReal_le_toReal ht.ne (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top hop.ne ENNReal.ofReal_ne_top,
         ENNReal.mul_ne_top hb.ne ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top hop.ne ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hb.ne ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
    ← self hβ, add_comm, sq H, ← mul_assoc]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hd hi)

private theorem split_right (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    clusterInner L β f (contactOperator L β (Q L β θ g)) =
      clusterInner L β f (contactOperator L β g) -
        clusterInner L β f (contactOperator L β (markProjection L β θ g)) := by
  have hp := proj_fin hβ hφ g
  rw [contact_symm hL hβ f _ hfc (q_cov hφ hgc) hf (sub_fin hβ hg hp),
    Q, sub_right hβ (contact_fin hL hβ hfc hf) hg hp, contact_symm hL hβ f g hfc hgc hf hg,
    contact_symm hL hβ f _ hfc (proj_cov hφ g) hf hp]

private theorem split_left (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    clusterInner L β (Q L β θ f) g =
      clusterInner L β f g - clusterInner L β (markProjection L β θ f) g := by
  rw [← inner_conj, Q, sub_right hβ hg hf (proj_fin hβ hφ f), map_sub, inner_conj, inner_conj]

private theorem decompose (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : nsq L β f < ⊤) (hg : nsq L β g < ⊤) :
    clusterInner L β f (contactOperator L β g) -
        clusterInner L β (markProjection L β θ f) (contactOperator L β (markProjection L β θ g)) =
      clusterInner L β (markProjection L β θ f) (contactOperator L β (Q L β θ g)) +
      clusterInner L β (Q L β θ f) (contactOperator L β (markProjection L β θ g)) +
      clusterInner L β (Q L β θ f) (contactOperator L β (Q L β θ g)) := by
  rw [split_left hβ hφ hf (contact_fin hL hβ (q_cov hφ hgc)
      (sub_fin hβ hg (proj_fin hβ hφ g))),
    split_left hβ hφ hf (contact_fin hL hβ (proj_cov hφ g) (proj_fin hβ hφ g)),
    split_right hL hβ hφ hfc hgc hf hg]
  ring

private theorem norm_from_sq {x A D d b H : ℝ} {op ε : ℝ≥0∞}
    (hA : 0 < A) (hD : 0 < D) (hd : 0 ≤ d) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hx : ENNReal.ofReal (x ^ 2) ≤ op * ENNReal.ofReal (b ^ 2) + ε * ENNReal.ofReal (H ^ 2))
    (hop : op ≤ ENNReal.ofReal (A * d ^ (1 / 288 : ℝ)))
    (he : ε ≤ ENNReal.ofReal (D * d ^ (3 / 5 : ℝ))) :
    x ≤ Real.sqrt A * d ^ (1 / 576 : ℝ) * b + Real.sqrt D * d ^ (3 / 10 : ℝ) * H := by
  have h := hx.trans (add_le_add (mul_le_mul_left hop _) (mul_le_mul_left he _))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hs : (Real.sqrt A * d ^ (1 / 576 : ℝ) * b) ^ 2 = A * d ^ (1 / 288 : ℝ) * b ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, ← Real.rpow_mul_natCast hd]
    norm_num
  have ht : (Real.sqrt D * d ^ (3 / 10 : ℝ) * H) ^ 2 = D * d ^ (3 / 5 : ℝ) * H ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD.le, ← Real.rpow_mul_natCast hd]
    norm_num
  rw [← hs, ← ht] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq]
  exact h.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))

private theorem combine {A D d c v x y a b H t : ℝ} {p q r : ℂ}
    (hd : 0 ≤ d) (hc : 0 < c) (hv : v ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hp : ‖p‖ ≤ 1 / Real.sqrt c * Real.sqrt v * x * y)
    (hq : ‖q‖ ≤ 1 / Real.sqrt c * Real.sqrt v * x * y)
    (hr : ‖r‖ ≤ a * t)
    (ht : t ≤ Real.sqrt A * d ^ (1 / 576 : ℝ) * b + Real.sqrt D * d ^ (3 / 10 : ℝ) * H) :
    ‖p + q + r‖ ≤ (2 + Real.sqrt A + Real.sqrt D) *
      (Real.sqrt d / Real.sqrt c * x * y + d ^ (1 / 576 : ℝ) * a * b +
        d ^ (3 / 10 : ℝ) * a * H) := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hp hq)) (hr.trans (mul_le_mul_of_nonneg_left ht ha))) |>.trans ?_
  calc
    _ ≤ 1 / Real.sqrt c * Real.sqrt d * x * y + 1 / Real.sqrt c * Real.sqrt d * x * y +
        a * (Real.sqrt A * d ^ (1 / 576 : ℝ) * b + Real.sqrt D * d ^ (3 / 10 : ℝ) * H) := by
      gcongr
    _ = 2 * (Real.sqrt d / Real.sqrt c * x * y) +
        Real.sqrt A * (d ^ (1 / 576 : ℝ) * a * b) +
        Real.sqrt D * (d ^ (3 / 10 : ℝ) * a * H) := by ring
    _ ≤ _ := by
      rw [mul_add (2 + _ + _), mul_add (2 + _ + _)]
      gcongr <;> linarith [Real.sqrt_nonneg A, Real.sqrt_nonneg D]

private theorem mem_parts (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (hc : IsCovariant θ f) (hf : nsq L β f < ⊤)
    (hg : g ∈ [f, markProjection L β θ f, Q L β θ f]) :
    IsCovariant θ g ∧ nsq L β g < ⊤ := by
  have hp := proj_fin hβ hφ f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨hc, hf⟩
  · exact ⟨proj_cov hφ _, hp⟩
  · exact ⟨q_cov hφ hc, sub_fin hβ hf hp⟩

private theorem variance_bound {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L β) (ht : flowTime L β ≤ T) (θ : UnitAddTorus (Fin 6)) :
    (markVariance L β θ).toReal ≤ flowLambda L β := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd := Auxiliary274.flowLambda_nonneg L β (chiReal_pos hb)
  have h := (hist.1.2.2.2 β β.coe_nonneg hb hs ht).2.2.2.1
  rw [Real.toNNReal_coe] at h
  have hv := (le_iSup (markVariance L β) θ).trans ((le_add_self).trans h)
  simpa only [ENNReal.toReal_ofReal hd] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv

end Auxiliary437

open Auxiliary437 Auxiliary265

set_option linter.unusedVariables false in
theorem bounded_attachment_form_components_of_inputs
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
    (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    (h_primitive_boundary_mass_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
    boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let d := flowLambda L β
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let X := fourierMark θ
    let inner := clusterInner L β
    let cov := IsCovariant θ
    let projMark := markProjection L β θ
    let ortho (f : Set (Fin 6 → ℤ) → ℂ) := f - projMark f
    let n (f : Set (Fin 6 → ℤ) → ℂ) := Real.sqrt ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal)
    let bounded (f : Set (Fin 6 → ℤ) → ℂ) (F : ℝ) := ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g → (∃ F, bounded f F) → (∃ H, bounded g H) →
    let T := contactOperator L β
    let Ak := (markVariance L β θ).toReal
    let cross := C / Real.sqrt c * Real.sqrt Ak * n f * n g
    (∀ f' ∈ [f, projMark f, ortho f], ∀ g' ∈ [g, projMark g, ortho g],
      Integrable (fun q => conj (f' q.1) * T g' q.1) (rootedLaw L β)) ∧
    inner (projMark f) (T (projMark g)) = (a β : ℂ) * inner f X * inner X g ∧
    ‖inner (projMark f) (T (ortho g))‖ ≤ cross ∧ ‖inner (ortho f) (T (projMark g))‖ ≤ cross ∧
    (∀ H₀ ≥ (0 : ℝ), bounded (ortho g) H₀ →
      volumeBiased L β (fun A => ‖T (ortho g) A‖ₑ ^ 2) ≤
        op β θ (both β θ) * ENNReal.ofReal (n (ortho g) ^ 2) +
        boundaryMass L β * ENNReal.ofReal (H₀ ^ 2) ∧
      ‖inner f (T g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C *
        (Real.sqrt d / Real.sqrt c * n f * n g + d ^ (1 / 576 : ℝ) * n (ortho f) * n (ortho g) +
          d ^ (3 / 10 : ℝ) * n (ortho f) * H₀)) := by
  obtain ⟨A, hA, LA, hwide⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨D, hD, LD, hmass⟩ := h_primitive_boundary_mass_estimates δ M c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs Klook Cop
  refine ⟨2 + Real.sqrt A + Real.sqrt D, by positivity, max 1 (max LA LD), ?_⟩
  intro L hL T hist hop hcy β hβ hs ht
  obtain ⟨hL, hLA, hLD⟩ := (max_le_iff.mp hL).imp_right max_le_iff.mp
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have h : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  have hd := Auxiliary274.flowLambda_nonneg L β (chiReal_pos (by simpa using hβ))
  dsimp only
  intro θ c hc hφ hk
  have hp := hc.trans_le hφ
  have herr := hwide L hLA T hist hop hcy β hβ hs ht θ hk
  have he := herr.trans_lt ENNReal.ofReal_lt_top
  have hb := (hmass L hLD T hist hop β hβ hs' ht).1
  -- The joining-pair identity supplies summability and the parallel coefficient.
  obtain ⟨hσ, hω, _⟩ := h_sigma_transform_eq_rayleigh L β hβ θ
  refine ⟨?_, ?_⟩
  · apply Summable.of_norm
    simpa only [smul_eq_mul, norm_mul, Complex.norm_real, Auxiliary257.norm_mFourier_eq_one, mul_one]
      using hσ.norm
  intro f g hfc hgc hfb hgb
  have hf := bounded_fin hβ hfb
  have hg := bounded_fin hβ hgb
  have hqg := sub_fin hβ hg (proj_fin hβ hp g)
  have hqgc := q_cov hp hgc
  have hpar := parallel_term hL hβ hp f g hω
  have hq := cross_term hβ hc hφ hf hg hL
  have hq' := cross_term hβ hc hφ hg hf hL
  rw [← flip hL hβ (proj_cov hp f) hqgc (proj_fin hβ hp f) hqg,
    Complex.norm_conj, mul_right_comm _ (n L β g) (n L β f)] at hq'
  have hcross : 1 / Real.sqrt c * Real.sqrt (markVariance L β θ).toReal * n L β f * n L β g ≤
      (2 + Real.sqrt A + Real.sqrt D) / Real.sqrt c * Real.sqrt (markVariance L β θ).toReal *
        n L β f * n L β g := by
    have := n_nonneg L β f
    have := n_nonneg L β g
    gcongr
    linarith [Real.sqrt_nonneg A, Real.sqrt_nonneg D]
  rw [Real.toNNReal_coe]
  refine ⟨?_, hpar, hq'.trans hcross, hq.trans hcross, ?_⟩
  · intro f' hf' g' hg'
    have hfg := mem_parts hβ hp hgc hg hg'
    exact rooted_pair hβ (mem_parts hβ hp hfc hf hf').2 (contact_fin hL hβ hfg.1 hfg.2)
  intro H hH hbound
  -- Test the boundary pairing on the orthogonal component in both slots.
  obtain ⟨_, _, hbf, hpair⟩ := h_bounded_marks_boundary_pairing L hL β hβ θ
    (Q L β θ g) (Q L β θ g) ⟨H, hH⟩ ⟨H, hH⟩ hqgc hqgc hbound hbound
  have hsq := contact_sq hL hβ hp he hqgc hqg (q_orth hβ hp hg) (H := H) hbf hpair
  refine ⟨hsq, ?_⟩
  have htq := contact_fin hL hβ hqgc hqg
  have hsq' : ENNReal.ofReal (n L β (contactOperator L β (Q L β θ g)) ^ 2) =
      nsq L β (contactOperator L β (Q L β θ g)) := by
    rw [n, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htq.ne]
  -- Take square roots of the wide-ball and primitive boundary estimates.
  have hnorm := norm_from_sq hA hD hd (n_nonneg _ _ _) hH (hsq'.le.trans hsq)
    ((compressed_le hβ hp he).trans herr) hb
  rw [← hpar, decompose hL hβ hp hfc hgc hf hg]
  exact combine hd hc (variance_bound hist hβ hs' ht θ) (n_nonneg _ _ _) (n_nonneg _ _ _)
    (n_nonneg _ _ _) (n_nonneg _ _ _) hH hq' hq
    (cs hβ (sub_fin hβ hf (proj_fin hβ hp f)) htq) hnorm

end Z6

end
