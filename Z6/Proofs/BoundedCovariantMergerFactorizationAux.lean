module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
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
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity

/-! # Bounded covariant merger factorization -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary812

open Auxiliary265

abbrev Mark := Set (Fin 6 → ℤ) → ℂ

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

private theorem nsq_le_of_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Mark} {B : ℝ≥0}
    (hf : ∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ B) : nsq L β f ≤ (B : ℝ≥0∞) ^ 2 := by
  have h1 : volumeBiased L β (fun _ => (B : ℝ≥0∞) ^ 2) = (B : ℝ≥0∞) ^ 2 := by
    have := volumeBiased_const_mul hβ ((B : ℝ≥0∞) ^ 2) (fun _ => 1)
    simpa [volumeBiased_one hβ] using this
  rw [← h1]
  unfold nsq
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
  gcongr with A
  have h2 : ‖f A‖₊ ≤ B := by
    rw [← NNReal.coe_le_coe]
    exact hf A
  exact h2

private theorem n_le_of_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Mark} {B : ℝ≥0}
    (hf : ∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ B) : n L β f ≤ B := by
  have h := ENNReal.toReal_mono (by finiteness) (nsq_le_of_bound hβ hf)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal] at h
  unfold n
  rw [Real.sqrt_le_iff]
  exact ⟨B.coe_nonneg, h⟩

private theorem nsq_eq_ofReal_n (hf : nsq L β f < ⊤) :
    nsq L β f = ENNReal.ofReal (n L β f ^ 2) := by
  unfold n
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.ne]

private theorem sqrt_sq_mul (a N : ℝ≥0∞) : (a ^ 2 * N) ^ (1 / 2 : ℝ) = a * N ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem block_bound {ε1 : ℝ} (hε1 : 0 ≤ ε1) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hop : F22.operatorProfileError L β θ ≤ ENNReal.ofReal ε1)
    (hφ : 0 < phi L β θ) {u : Mark} (hc : IsCovariant θ u) (hu : nsq L β u < ⊤)
    (ho : clusterInner L β (fourierMark θ) u = 0) {s : ℝ} (hs : 0 < s) (hns : n L β u ≤ s) :
    nsq L β (markedBlock L β (fun _ _ _ _ => 1) u) < ⊤ ∧
      n L β (markedBlock L β (fun _ _ _ _ => 1) u) ≤ ε1 * s := by
  set v : Mark := fun K => ((s⁻¹ : ℝ) : ℂ) * u K with hv
  have hvc : IsCovariant θ v := cov_mul _ hc
  have hvfin : nsq L β v < ⊤ := mul_fin hβ _ hu
  have hproj : markProjection L β θ v = 0 := by
    rw [proj_eq hφ, show clusterInner L β (fourierMark θ) v = 0 by
      rw [hv, inner_const_mul_right, ho, mul_zero]]
    funext A; simp
  have hFv : (markedBlock L β (fun _ _ _ _ => 1) v -
      (F22.psiAtFrequency L β θ ^ 2) • markProjection L β θ v) =
      fun K => ((s⁻¹ : ℝ) : ℂ) * markedBlock L β (fun _ _ _ _ => 1) u K := by
    rw [hproj, smul_zero, sub_zero, hv, markedBlock_const_mul]
  have hnu : nsq L β u ≤ ENNReal.ofReal (s ^ 2) := by
    rw [nsq_eq_ofReal_n hu]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hnv : nsq L β v ≤ 1 := by
    rw [hv, nsq_const_mul hβ]
    have e : ((‖((s⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s⁻¹ := by
      rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg (by positivity)]
      exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [e]
    calc ENNReal.ofReal s⁻¹ ^ 2 * nsq L β u ≤ ENNReal.ofReal s⁻¹ ^ 2 * ENNReal.ofReal (s ^ 2) := by
          gcongr
      _ = 1 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        rw [← mul_pow, inv_mul_cancel₀ hs.ne']; simp
  have hsize : (volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ 1 :=
    ENNReal.rpow_le_one hnv (by norm_num)
  have hle : (volumeBiased L β (fun A => ‖(markedBlock L β (fun _ _ _ _ => 1) v -
      (F22.psiAtFrequency L β θ ^ 2) • markProjection L β θ v) A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤
      F22.operatorProfileError L β θ :=
    le_iSup₂_of_le (f := fun (f : clusterHilbert L β θ) (_ : _ ≤ 1) => _) ⟨v, hvc, hvfin⟩ hsize le_rfl
  rw [hFv] at hle
  change (nsq L β (fun K => ((s⁻¹ : ℝ) : ℂ) * markedBlock L β (fun _ _ _ _ => 1) u K)) ^
    (1 / 2 : ℝ) ≤ _ at hle
  have e : ((‖((s⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s⁻¹ := by
    rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg (by positivity)]
    exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [nsq_const_mul hβ, e, sqrt_sq_mul] at hle
  have h3 := hle.trans hop
  have ha0 : ENNReal.ofReal s⁻¹ ≠ 0 := by simpa using hs
  rw [ENNReal.mul_le_iff_le_inv ha0 ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hs), inv_inv, ← ENNReal.ofReal_mul hs.le] at h3
  have hfin : nsq L β (markedBlock L β (fun _ _ _ _ => 1) u) < ⊤ := by
    have h4 : (nsq L β (markedBlock L β (fun _ _ _ _ => 1) u)) ^ (1 / 2 : ℝ) < ⊤ :=
      h3.trans_lt ENNReal.ofReal_lt_top
    by_contra h5
    rw [not_lt, top_le_iff] at h5
    rw [h5, ENNReal.top_rpow_of_pos (by norm_num)] at h4
    exact lt_irrefl _ h4
  refine ⟨hfin, ?_⟩
  have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg hs.le hε1)] at h6
  unfold n
  rw [Real.sqrt_eq_rpow]
  linarith

/-- Statement of the boundary pairing for one test, used in the core estimate. -/
def BoundaryPairing (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : Prop :=
  ∀ u : Mark, IsCovariant θ u → ∀ F : ℝ≥0, (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖u A‖ ≤ F) →
    boundaryMass L β < ⊤ ∧
    ‖clusterInner L β u (contactOperator L β (contactOperator L β u) -
      markedBlock L β (fun _ _ _ _ => 1) u)‖ ≤ (boundaryMass L β).toReal * F * F

theorem boundaryPairing_intro {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    (h : ∀ u : Mark, IsCovariant θ u → ∀ F : ℝ≥0,
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖u A‖ ≤ F) →
      boundaryMass L β < ⊤ ∧
      ‖clusterInner L β u (contactOperator L β (contactOperator L β u) -
        markedBlock L β (fun _ _ _ _ => 1) u)‖ ≤ (boundaryMass L β).toReal * F * F) :
    BoundaryPairing L β θ := h

private theorem tq_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ε1 m0 φ0 : ℝ} (hε1 : 0 ≤ ε1)
    (hop : F22.operatorProfileError L β θ ≤ ENNReal.ofReal ε1)
    (hbp : BoundaryPairing L β θ) (hm : (boundaryMass L β).toReal ≤ m0)
    (hφ : 0 < phi L β θ) {Bg : ℝ≥0} (hφ0 : 0 < φ0) (hφl : φ0 ≤ phi L β θ)
    (hgc : IsCovariant θ g) (hg : ∀ A : Finset (Fin 6 → ℤ), ‖g A‖ ≤ Bg) :
    IsCovariant θ (contactOperator L β (Q L β θ g)) ∧ nsq L β (contactOperator L β (Q L β θ g)) < ⊤ ∧
    n L β (contactOperator L β (Q L β θ g)) ≤
      Real.sqrt (ε1 * Bg * (Bg + 1) + m0 * (Bg + Bg / φ0) ^ 2) := by
  have hgfin : nsq L β g < ⊤ := (nsq_le_of_bound hβ hg).trans_lt (by finiteness)
  have hqfin : nsq L β (Q L β θ g) < ⊤ := sub_fin hβ hgfin (proj_fin hβ hφ g)
  have hqc : IsCovariant θ (Q L β θ g) := q_cov hφ hgc
  have hTqc := contact_covariant hL hβ _ hqc hqfin
  have hTqfin := contact_fin hL hβ hqc hqfin
  refine ⟨hTqc, hTqfin, ?_⟩
  set q := Q L β θ g with hq
  have hTTc := contact_covariant hL hβ _ hTqc hTqfin
  have hTTfin := contact_fin hL hβ hTqc hTqfin
  have horth : clusterInner L β (fourierMark θ) q = 0 := q_orth hβ hφ hgfin
  -- bound on the sup norm of q
  have hc : ‖clusterInner L β (fourierMark θ) g / (phi L β θ : ℂ)‖ ≤ Bg / φ0 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    have h1 := cs hβ (x_fin hβ θ) hgfin
    have h2 : n L β (fourierMark θ) ≤ 1 := by
      unfold n
      rw [Real.sqrt_le_one]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (nsq_fourierMark_le_one hβ θ (L := L))
      simpa using this
    have h3 := n_le_of_bound hβ hg
    calc _ ≤ (1 * Bg) / phi L β θ := by
          gcongr
          exact h1.trans (by gcongr)
      _ ≤ Bg / φ0 := by
          rw [one_mul]; gcongr
  have hF : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖q A‖ ≤ ((Bg + Bg / φ0 : ℝ).toNNReal : ℝ≥0) := by
    intro A _
    have : q A = g A - (clusterInner L β (fourierMark θ) g / (phi L β θ : ℂ)) * fourierMark θ A := by
      simp only [hq, Q, Pi.sub_apply, proj_eq hφ]
    rw [this, Real.coe_toNNReal _ (by positivity)]
    calc _ ≤ ‖g A‖ + ‖clusterInner L β (fourierMark θ) g / (phi L β θ : ℂ)‖ * ‖fourierMark θ A‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ Bg + Bg / φ0 * 1 := by
          gcongr
          · exact hg A
          · exact norm_fourierMark_le θ _
      _ = _ := by ring
  obtain ⟨_, hpair⟩ := hbp q hqc _ hF
  set F2 : ℝ := Bg + Bg / φ0 with hF2
  -- block part
  have hs : (0 : ℝ) < Bg + 1 := by positivity
  have hqn : n L β q ≤ Bg := (q_le hβ hφ hgfin).trans (n_le_of_bound hβ hg)
  obtain ⟨hBfin, hBn⟩ := block_bound hε1 hβ hop hφ hqc hqfin horth hs (hqn.trans (by linarith))
  have hdeltafin : nsq L β (contactOperator L β (contactOperator L β q) -
      markedBlock L β (fun _ _ _ _ => 1) q) < ⊤ := sub_fin hβ hTTfin hBfin
  have hsplit : clusterInner L β q (contactOperator L β (contactOperator L β q)) =
      clusterInner L β q (markedBlock L β (fun _ _ _ _ => 1) q) +
      clusterInner L β q (contactOperator L β (contactOperator L β q) -
        markedBlock L β (fun _ _ _ _ => 1) q) := by
    rw [sub_right hβ hqfin hTTfin hBfin]
    ring
  have hF2nn : (0 : ℝ) ≤ F2 := by positivity
  rw [Real.coe_toNNReal _ hF2nn] at hpair
  have hsy := contact_symm hL hβ q (contactOperator L β q) hqc hTqc hqfin hTqfin
  have h1 : n L β (contactOperator L β q) ^ 2 ≤ Bg * (ε1 * (Bg + 1)) + m0 * F2 ^ 2 := by
    have e1 : n L β (contactOperator L β q) ^ 2 =
        ‖clusterInner L β (contactOperator L β q) (contactOperator L β q)‖ := by
      rw [self hβ]
      unfold n
      rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [e1, ← hsy, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ n L β q * n L β (markedBlock L β (fun _ _ _ _ => 1) q) := cs hβ hqfin hBfin
        _ ≤ Bg * (ε1 * (Bg + 1)) := by
          gcongr
    · refine hpair.trans ?_
      have : (boundaryMass L β).toReal * F2 * F2 ≤ m0 * F2 * F2 := by gcongr
      nlinarith [this]
  have hm0 : 0 ≤ m0 := le_trans ENNReal.toReal_nonneg hm
  calc n L β (contactOperator L β q) = Real.sqrt (n L β (contactOperator L β q) ^ 2) :=
        (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [h1])

private theorem n_mark_le_one (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    n L β (fourierMark θ) ≤ 1 := by
  unfold n
  rw [Real.sqrt_le_one]
  have := ENNReal.toReal_mono ENNReal.one_ne_top (nsq_fourierMark_le_one hβ θ (L := L))
  simpa using this

theorem core (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ε1 m0 φ0 ρ a0 : ℝ} (hε1 : 0 ≤ ε1)
    (hop : F22.operatorProfileError L β θ ≤ ENNReal.ofReal ε1)
    (hbp : BoundaryPairing L β θ) (hm : (boundaryMass L β).toReal ≤ m0)
    (hφ0 : 0 < φ0) (hφl : φ0 ≤ phi L β θ)
    (hr : ‖markRayleigh L β θ - (phi L β θ : ℂ)‖ ≤ ρ)
    (hAfin : markVariance L β θ < ⊤) (hA : (markVariance L β θ).toReal ≤ a0)
    {Bf Bg : ℝ≥0} (hgc : IsCovariant θ g)
    (hf : ∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ Bf) (hg : ∀ A : Finset (Fin 6 → ℤ), ‖g A‖ ≤ Bg) :
    ‖clusterInner L β f (contactOperator L β g) -
        clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ ≤
      Bg / φ0 * Bf * (ρ + Real.sqrt a0) +
        Bf * Real.sqrt (ε1 * Bg * (Bg + 1) + m0 * (Bg + Bg / φ0) ^ 2) := by
  have hφ : 0 < phi L β θ := hφ0.trans_le hφl
  have hφc : (phi L β θ : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hgfin : nsq L β g < ⊤ := (nsq_le_of_bound hβ hg).trans_lt (by finiteness)
  have hffin : nsq L β f < ⊤ := (nsq_le_of_bound hβ hf).trans_lt (by finiteness)
  obtain ⟨hTqc, hTqfin, hTqn⟩ := tq_bound (g := g) hL hβ hε1 hop hbp hm hφ hφ0 hφl hgc hg
  have hqfin : nsq L β (Q L β θ g) < ⊤ := sub_fin hβ hgfin (proj_fin hβ hφ g)
  have hqc : IsCovariant θ (Q L β θ g) := q_cov hφ hgc
  have hXc := isCovariant_fourierMark θ
  have hXfin := x_fin hβ θ
  have hTXfin := contact_fin hL hβ hXc hXfin
  have hNfin : nsq L β (markResidual L β θ) < ⊤ := hAfin
  set c : ℂ := clusterInner L β (fourierMark θ) g / (phi L β θ : ℂ) with hc
  set r : ℂ := markRayleigh L β θ with hr'
  have hcX : nsq L β (fun A => c * fourierMark θ A) < ⊤ := mul_fin hβ _ hXfin
  have hgeq : g = fun A => c * fourierMark θ A + Q L β θ g A := by
    funext A
    simp only [Q, Pi.sub_apply, proj_eq hφ]
    ring
  have hTg : contactOperator L β g = fun A => c * contactOperator L β (fourierMark θ) A +
      contactOperator L β (Q L β θ g) A := by
    conv_lhs => rw [hgeq]
    rw [Auxiliary140.contact_add hL hβ _ _ (cov_mul c hXc) hqc hcX hqfin, contact_mul]
  have hTX : contactOperator L β (fourierMark θ) =
      fun A => r * fourierMark θ A + markResidual L β θ A := by
    funext A
    simp only [markResidual, hr']
    ring
  have hinner1 : clusterInner L β f (contactOperator L β g) =
      c * (r * clusterInner L β f (fourierMark θ) + clusterInner L β f (markResidual L β θ)) +
        clusterInner L β f (contactOperator L β (Q L β θ g)) := by
    rw [hTg, inner_add_right hβ hffin.ne (mul_fin hβ _ hTXfin).ne hTqfin.ne,
      inner_const_mul_right]
    congr 2
    conv_lhs => rw [hTX]
    rw [inner_add_right hβ hffin.ne (mul_fin hβ _ hXfin).ne hNfin.ne, inner_const_mul_right]
  have hXg : clusterInner L β (fourierMark θ) g = c * (phi L β θ : ℂ) := by
    rw [hc]; field_simp
  have halg : clusterInner L β f (contactOperator L β g) -
        clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g =
      c * (r - (phi L β θ : ℂ)) * clusterInner L β f (fourierMark θ) +
        c * clusterInner L β f (markResidual L β θ) +
        clusterInner L β f (contactOperator L β (Q L β θ g)) := by
    rw [hinner1, hXg]; ring
  -- norm bounds
  have hc_le : ‖c‖ ≤ Bg / φ0 := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    have h1 := cs hβ hXfin hgfin
    have h3 := n_le_of_bound hβ hg
    have h2 := n_mark_le_one hβ θ
    calc _ ≤ (1 * Bg) / phi L β θ := by
          gcongr
          exact h1.trans (by gcongr)
      _ ≤ Bg / φ0 := by
          rw [one_mul]; gcongr
  have hnf : n L β f ≤ Bf := n_le_of_bound hβ hf
  have hfX : ‖clusterInner L β f (fourierMark θ)‖ ≤ Bf := by
    calc _ ≤ n L β f * n L β (fourierMark θ) := cs hβ hffin hXfin
      _ ≤ Bf * 1 := by gcongr; exact n_mark_le_one hβ θ
      _ = Bf := mul_one _
  have hfN : ‖clusterInner L β f (markResidual L β θ)‖ ≤ Bf * Real.sqrt a0 := by
    calc _ ≤ n L β f * n L β (markResidual L β θ) := cs hβ hffin hNfin
      _ ≤ Bf * Real.sqrt a0 := by
          gcongr
          unfold n
          exact Real.sqrt_le_sqrt hA
  have hfT : ‖clusterInner L β f (contactOperator L β (Q L β θ g))‖ ≤
      Bf * Real.sqrt (ε1 * Bg * (Bg + 1) + m0 * (Bg + Bg / φ0) ^ 2) :=
    (cs hβ hffin hTqfin).trans (by gcongr)
  rw [halg]
  have hBf0 : (0 : ℝ) ≤ Bf := Bf.coe_nonneg
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hr
  calc _ ≤ ‖c * (r - (phi L β θ : ℂ)) * clusterInner L β f (fourierMark θ)‖ +
        ‖c * clusterInner L β f (markResidual L β θ)‖ +
        ‖clusterInner L β f (contactOperator L β (Q L β θ g))‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (Bg / φ0 * ρ * Bf) + (Bg / φ0 * (Bf * Real.sqrt a0)) +
        Bf * Real.sqrt (ε1 * Bg * (Bg + 1) + m0 * (Bg + Bg / φ0) ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul]
        gcongr
    _ = _ := by ring

/-! ### Scalar helpers -/

private theorem chiReal_zero' (L : ℕ) : chiReal L 0 = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

theorem pos_of_flowTime_pos' {L : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (h : 0 < flowTime L b) :
    0 < b := by
  rcases hb0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, flowTime, chiReal_zero', Real.log_one] at h
    exact absurd h (lt_irrefl _)

theorem psi_single (s : ℝ) (hs : 0 ≤ s) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) s)) = 1 / (1 + s ^ 2 / 12) := by
  have : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) s) : EuclideanSpace ℝ (Fin 6))‖ = s := by
    rw [EuclideanSpace.norm_eq]
    simp [Pi.single_apply, Real.sqrt_sq hs]
  rw [profilePsi, this]

private theorem mul_log_le (d : ℝ) (hd : 0 < d) : d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have h1 : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hd.le]
    ring
  have h2 : Real.log (1 / Real.sqrt d) ≤ 1 / Real.sqrt d - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdd : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd.le).symm
  rw [h1]
  set t := Real.sqrt d
  calc d * (2 * Real.log (1 / t)) ≤ d * (2 * (1 / t - 1)) := by gcongr
    _ = 2 * t - 2 * d := by
        rw [hdd]; field_simp
    _ ≤ 2 * t := by linarith

theorem rpow_cond (Rm d : ℝ) (hRm : 0 < Rm) (hd : 0 < d) (h : d ≤ (4 / Rm) ^ 128) :
    Rm ≤ 4 * d ^ (-(1 / 128 : ℝ)) := by
  have h1 : d ^ (1 / 128 : ℝ) ≤ 4 / Rm := by
    calc d ^ (1 / 128 : ℝ) ≤ ((4 / Rm) ^ 128) ^ (1 / 128 : ℝ) :=
          Real.rpow_le_rpow hd.le h (by norm_num)
      _ = 4 / Rm := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  rw [Real.rpow_neg hd.le]
  have hp : 0 < d ^ (1 / 128 : ℝ) := Real.rpow_pos_of_pos hd _
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  have := mul_le_mul_of_nonneg_left h1 hRm.le
  rw [mul_div_cancel₀ _ hRm.ne'] at this
  linarith

theorem rayleigh_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    volumeBiasedComplex L β (fun _ K => conj (fourierMark θ K) *
        contactOperator L β (fourierMark θ) K) =
      ((volumeBiasedComplex L β (fun _ K => conj (fourierMark θ K) *
        contactOperator L β (fourierMark θ) K)).re : ℂ) := by
  have hXc := isCovariant_fourierMark θ
  have hXfin := x_fin hβ θ
  have hsy := contact_symm hL hβ (fourierMark θ) (fourierMark θ) hXc hXc hXfin hXfin
  have hcj := inner_conj L β (fourierMark θ) (contactOperator L β (fourierMark θ))
  rw [← hsy] at hcj
  change conj (clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ))) =
    clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) at hcj
  exact ((Complex.conj_eq_iff_re).1 hcj).symm

theorem exists_small (C₁ C₂ Rm Bf Bg φ0 ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 ≤ y → y < x →
      Bg / φ0 * Bf * (2 * C₂ * Rm * Real.sqrt y + Real.sqrt y) +
        Bf * Real.sqrt (y * Bg * (Bg + 1) + C₁ * y ^ (3 / 5 : ℝ) * (Bg + Bg / φ0) ^ 2) < ε := by
  set Φ : ℝ → ℝ := fun y => Bg / φ0 * Bf * (2 * C₂ * Rm * Real.sqrt y + Real.sqrt y) +
        Bf * Real.sqrt (y * Bg * (Bg + 1) + C₁ * y ^ (3 / 5 : ℝ) * (Bg + Bg / φ0) ^ 2) with hΦ
  have hc : ContinuousAt Φ 0 := by
    have h1 : Continuous fun y : ℝ => y ^ (3 / 5 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have : Continuous Φ := by
      rw [hΦ]
      fun_prop
    exact this.continuousAt
  have h0 : Φ 0 = 0 := by simp [hΦ]
  obtain ⟨x, hx, hxx⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨x, hx, fun y hy0 hy => ?_⟩
  have := hxx (x := y) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0]; exact hy)
  rw [Real.dist_eq, h0, sub_zero] at this
  exact (le_abs_self _).trans_lt this

theorem rayleigh_real_bound (φ w d C₂ Rθ Rm ε' : ℝ) (_hφ : 0 < φ) (hφC : φ ≤ C₂)
    (hC₂ : 0 < C₂) (hRθ : 1 ≤ Rθ) (hRm : Rθ ≤ Rm) (hd : 0 < d) (hdε : d < ε')
    (h : |w / φ ^ 2 - 1| ≤ C₂ * Rθ ^ 4 * d * Real.log (1 / d)) :
    φ * |w / φ ^ 2 - 1| ≤ 2 * (C₂ ^ 2 * Rm ^ 3) * Rm * Real.sqrt ε' := by
  have h1 := mul_log_le d hd
  have h2 : Real.sqrt d ≤ Real.sqrt ε' := Real.sqrt_le_sqrt hdε.le
  have hRm0 : 0 ≤ Rm := by linarith only [hRθ, hRm]
  have h3 : Rθ ^ 4 ≤ Rm ^ 4 := pow_le_pow_left₀ (by linarith only [hRθ]) hRm 4
  have h4 : C₂ * Rθ ^ 4 * d * Real.log (1 / d) ≤ C₂ * Rm ^ 4 * (2 * Real.sqrt ε') := by
    calc C₂ * Rθ ^ 4 * d * Real.log (1 / d) = C₂ * Rθ ^ 4 * (d * Real.log (1 / d)) := by ring
      _ ≤ C₂ * Rθ ^ 4 * (2 * Real.sqrt d) := by gcongr
      _ ≤ C₂ * Rm ^ 4 * (2 * Real.sqrt ε') := by gcongr
  calc φ * |w / φ ^ 2 - 1| ≤ C₂ * (C₂ * Rm ^ 4 * (2 * Real.sqrt ε')) := by
        gcongr
        exact h.trans h4
    _ = 2 * (C₂ ^ 2 * Rm ^ 3) * Rm * Real.sqrt ε' := by ring

end Auxiliary812

end Z6
