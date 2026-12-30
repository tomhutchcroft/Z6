module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram

import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.FourierVarianceThresholds

/-! # Early alternating operator square bound -/

public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary621

private abbrev Site := Fin 6 → ℤ
private abbrev Torus := UnitAddTorus (Fin 6)
private abbrev Kernel := Site → ℝ≥0∞

open Auxiliary523 in
private theorem conv_symm {f g : Kernel} (hf : ∀ x, f (-x) = f x)
    (hg : ∀ x, g (-x) = g x) (z : Site) : (f ⋆ᵣ₊ g) (-z) = (f ⋆ᵣ₊ g) z := by
  rw [conv_eq, conv_eq, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun x => ?_
  change f (-x) * g (-z - -x) = f x * g (z - x)
  rw [show -z - -x = -(z - x) by abel, hf, hg]

private theorem conv_comm (f g : Kernel) : f ⋆ᵣ₊ g = g ⋆ᵣ₊ f := by
  funext z
  rw [Auxiliary523.conv_eq', Auxiliary523.conv_eq]
  exact tsum_congr fun _ => mul_comm _ _

private noncomputable def coeff (f : Kernel) (x : Site) : ℂ := (f x).toReal
private noncomputable def hat (f : Kernel) (θ : Torus) : ℂ :=
  ∑' x, coeff f x * mFourier x θ

private theorem coeff_summable {f : Kernel} (hf : ∑' x, f x ≠ ⊤) :
    Summable fun x => ‖coeff f x‖ :=
  Auxiliary214.summable_norm_ofReal (ENNReal.summable_toReal hf) fun _ => ENNReal.toReal_nonneg

private theorem conv_finite {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) : ∑' x, (f ⋆ᵣ₊ g) x ≠ ⊤ := by
  rw [Auxiliary523.tsum_conv]
  exact ENNReal.mul_ne_top hf hg

private theorem coeff_conv {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) (z : Site) :
    coeff (f ⋆ᵣ₊ g) z = ∑' x, coeff f x * coeff g (z - x) := by
  have fin (k : Kernel) (hk : ∑' x, k x ≠ ⊤) (x : Site) : k x ≠ ⊤ :=
    ne_top_of_le_ne_top hk (le_tsum _ x)
  simp only [coeff, Auxiliary523.conv_eq, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (fin f hf x) (fin g hg (z - x))),
    ENNReal.toReal_mul, Complex.ofReal_tsum, Complex.ofReal_mul]

private theorem hat_conv {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) (θ : Torus) :
    hat (f ⋆ᵣ₊ g) θ = hat f θ * hat g θ := by
  unfold hat
  simp_rw [coeff_conv hf hg]
  exact (Auxiliary22.mul_series _ _ (coeff_summable hf) (coeff_summable hg) θ).symm

private theorem hat_continuous {f : Kernel} (hf : ∑' x, f x ≠ ⊤) : Continuous (hat f) := by
  unfold hat
  simpa only [smul_eq_mul] using Auxiliary214.continuous_hat _ (coeff_summable hf)

private theorem hat_square {f : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (he : ∀ x, f (-x) = f x) :
    (∫⁻ θ : Torus, ‖hat f θ‖ₑ ^ 2) ≤ (f ⋆ᵣ₊ f) 0 := by
  unfold hat
  refine le_trans (b := ∑' x, ‖coeff f x‖ₑ ^ 2) ?_ ?_
  · simpa only [smul_eq_mul] using Auxiliary214.hy_forward _ (coeff_summable hf)
  · rw [Auxiliary523.conv_eq]
    refine tsum_le_tsum fun x => ?_
    simp only [zero_sub, he, coeff, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hf (le_tsum _ x))]
    rw [pow_two]

private theorem tsum_sum_enn {ι κ : Type*} (S : Finset ι) (f : ι → κ → ℝ≥0∞) :
    (∑' x, ∑ a ∈ S, f a x) = ∑ a ∈ S, ∑' x, f a x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha, tsum_add, ih]

private noncomputable def contact (L : ℕ) (β : ℝ≥0) (A D : Finset Site) (z : Site) : ℝ≥0∞ :=
  ∑' u, ∑' v, ENNReal.ofReal (attachWeight L A u) *
    twoPointOff L β (A ∪ D.image (· + z)) u v *
    ENNReal.ofReal (attachWeight L (D.image (· + z)) v)

private noncomputable def full (H : Kernel) (A D : Finset Site) (z : Site) : ℝ≥0∞ :=
  ∑ a ∈ A, ∑ d ∈ D, H (z + d - a)

private theorem contact_le_full (L : ℕ) (β : ℝ≥0) (A D : Finset Site) (z : Site) :
    contact L β A D z ≤ full (Auxiliary523.JE L ⋆ᵣ₊ (Auxiliary523.JE L ⋆ᵣ₊ twoPoint L β)) A D z := by
  classical
  let J := Auxiliary523.JE L
  have hA (u : Site) : ENNReal.ofReal (attachWeight L A u) = ∑ a ∈ A, J (u - a) := by
    exact ENNReal.ofReal_sum_of_nonneg fun a _ => Bridge.interaction_nonneg L (u - a)
  have hD (v : Site) : ENNReal.ofReal (attachWeight L (D.image (· + z)) v) =
      ∑ d ∈ D, J (v - (d + z)) := by
    unfold attachWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Bridge.interaction_nonneg L (v - a))]
    exact Finset.sum_image (fun a _ b _ h => add_right_cancel h)
  unfold contact full
  refine (tsum_le_tsum fun u => tsum_le_tsum fun v =>
    mul_le_mul' (mul_le_mul' le_rfl (Auxiliary227.twoPointOff_le_twoPoint L β _ u v)) le_rfl).trans_eq ?_
  simp_rw [hA, hD, Finset.sum_mul, Finset.mul_sum, tsum_sum_enn]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Auxiliary523.conv_eq, ← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left, ← (Equiv.subLeft (d + z)).tsum_eq]
  refine tsum_congr fun y => ?_
  change J (x + a - a) * twoPoint L β (d + z - y - (x + a)) *
    J (d + z - y - (d + z)) = _
  rw [add_sub_cancel_right, sub_sub_cancel_left, show d + z - y - (x + a) = z + d - a - x - y by abel]
  simp only [J, Auxiliary523.JE, Bridge.interaction_neg]
  ac_rfl

private theorem full_finite {H : Kernel} (hH : ∑' z, H z ≠ ⊤) (A D : Finset Site) :
    ∑' z, full H A D z ≠ ⊤ := by
  unfold full
  simp_rw [tsum_sum_enn]
  refine ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun d _ => ?_
  have eq : (∑' z, H (z + d - a)) = ∑' z, H z := by
    refine (tsum_congr fun z => ?_).trans ((Equiv.addRight (d - a)).tsum_eq H)
    change H (z + d - a) = H (z + (d - a))
    congr 1
    abel
  rwa [eq]

private theorem hat_full {H : Kernel} (hH : ∑' z, H z ≠ ⊤)
    (A D : Finset Site) (θ : Torus) :
    hat (full H A D) θ =
      hat H θ * (∑ a ∈ A, mFourier a θ) * conj (∑ d ∈ D, mFourier d θ) := by
  classical
  have hs (a d : Site) : Summable fun z => coeff H (z + d - a) * mFourier z θ := by
    apply Summable.of_norm_bounded
      ((Equiv.addRight (d - a)).summable_iff.mpr (coeff_summable hH))
    intro z
    rw [norm_mul]
    rw [show z + d - a = z + (d - a) by abel]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Auxiliary257.norm_mFourier_eq_one θ z).le)
  have hshift (a d : Site) :
      (∑' z, coeff H (z + d - a) * mFourier z θ) =
        hat H θ * (mFourier a θ * conj (mFourier d θ)) := by
    rw [← (Equiv.addRight (a - d)).tsum_eq]
    unfold hat
    rw [← tsum_mul_right]
    refine tsum_congr fun z => ?_
    change coeff H (z + (a - d) + d - a) * mFourier (z + (a - d)) θ = _
    rw [show z + (a - d) + d - a = z by abel, mFourier_add, sub_eq_add_neg a d,
      mFourier_add, mFourier_neg]
    ring
  unfold hat coeff full
  simp_rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
      ne_top_of_le_ne_top hH (le_tsum _ _)),
    ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top hH (le_tsum _ _)),
    Complex.ofReal_sum, Finset.sum_mul]
  change (∑' z, ∑ a ∈ A, ∑ d ∈ D, coeff H (z + d - a) * mFourier z θ) = _
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun d _ => hs a d)]
  simp_rw [Summable.tsum_finsetSum (fun d _ => hs _ d), hshift]
  simp only [hat, coeff, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private noncomputable def weight (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
    ((A : Set Site).encard : ℝ≥0∞) / susceptibility L β

private theorem average_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    volumeBiased L β (finLift F) = ∑' A, weight L β A * F A := by
  rw [volumeBiased_eq_tsum hβ, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [finLift_coe, weight, div_eq_mul_inv]
  ac_rfl

private theorem integral_average {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {μ : Measure Torus}
    (F : Finset Site → Torus → ℝ≥0∞) (hm : ∀ A, Measurable (F A)) :
    (∫⁻ θ, volumeBiased L β (finLift fun A => F A θ) ∂μ) =
      volumeBiased L β (finLift fun A => ∫⁻ θ, F A θ ∂μ) := by
  simp_rw [average_eq hβ]
  rw [lintegral_tsum (fun A => ((hm A).const_mul _).aemeasurable)]
  exact tsum_congr fun A => lintegral_const_mul _ (hm A)

private theorem average_measurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → Torus → ℝ≥0∞) (hm : ∀ A, Measurable (F A)) :
    Measurable (fun θ => volumeBiased L β (finLift fun A => F A θ)) := by
  simp_rw [average_eq hβ]
  exact Measurable.tsum fun A => (hm A).const_mul _

private theorem average_mono {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F G : Finset Site → ℝ≥0∞}
    (h : ∀ A, F A ≤ G A) : volumeBiased L β (finLift F) ≤ volumeBiased L β (finLift G) := by
  rw [average_eq hβ, average_eq hβ]
  exact tsum_le_tsum fun A => mul_le_mul' le_rfl (h A)

private theorem average_const_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℝ≥0∞) (F : Finset Site → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => c * F A) = c * volumeBiased L β (finLift F) := by
  rw [average_eq hβ, average_eq hβ, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ac_rfl

private theorem average_mark {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Torus) :
    volumeBiased L β (finLift fun A => ‖fourierMark θ (A : Set Site)‖ₑ ^ 2) =
      ENNReal.ofReal (phi L β θ) := by
  let f (A : Set Site) := ‖fourierMark θ A‖ₑ ^ 2
  have he : volumeBiased L β (finLift fun A => f (A : Set Site)) = volumeBiased L β f := by
    rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
    simp only [finLift_coe]
  change volumeBiased L β (finLift fun A => f (A : Set Site)) = _
  rw [he]
  have hfin : volumeBiased L β f ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← Auxiliary265.volumeBiased_one hβ]
    refine Auxiliary265.volumeBiased_mono' fun A => ?_
    rw [show (1 : ℝ≥0∞) = 1 ^ (2 : ℕ) by simp]
    apply pow_le_pow_left'
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ A)
  have hm := (fourier_mark_norm hβ θ).symm.trans
    (Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun A => ‖fourierMark θ A‖ ^ 2) (fun _ => sq_nonneg _))
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hm
  rw [hm, ENNReal.ofReal_toReal hfin]

private theorem integral_contact_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (A D : Finset Site) (r : ℂ) :
    (∫⁻ θ, ‖hat (contact L β A D) θ / r‖ₑ ^ 2 ∂nuMeasure L β) ≤
      ∫⁻ θ, ‖hat (full (Auxiliary523.JE L ⋆ᵣ₊ (Auxiliary523.JE L ⋆ᵣ₊ twoPoint L β)) A D) θ / r‖ₑ ^ 2 ∂nuMeasure L β := by
  let J := Auxiliary523.JE L
  have hJ : ∑' z, J z ≠ ⊤ := by rw [Auxiliary523.tsum_JE hL]; exact ENNReal.one_ne_top
  have hτ : ∑' z, twoPoint L β z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hβ).ne
  let H := J ⋆ᵣ₊ (J ⋆ᵣ₊ twoPoint L β)
  have hF := full_finite (conv_finite hJ (conv_finite hJ hτ)) A D
  have hc := ne_top_of_le_ne_top hF (tsum_le_tsum (contact_le_full L β A D))
  let c (f : Kernel) (z : Site) := r⁻¹ * coeff f z
  have hs (f : Kernel) (hf : ∑' z, f z ≠ ⊤) : Summable fun z => ‖c f z‖ := by
    simpa only [c, norm_mul] using (coeff_summable hf).mul_left ‖r⁻¹‖
  have hr (f : Kernel) (θ : Torus) :
      hat f θ / r = ∑' z, c f z • mFourier z θ := by
    unfold hat
    simp only [c, smul_eq_mul, mul_assoc, tsum_mul_left, div_eq_inv_mul]
  -- The coefficientwise comparison is valid after Parseval.
  simp_rw [hr]
  rw [nuMeasure, lintegral_smul_measure, lintegral_smul_measure]
  apply mul_le_mul' le_rfl
  refine (Auxiliary214.hy_forward _ (hs _ hc)).trans ((tsum_le_tsum fun z => ?_).trans
    (Auxiliary214.hy_dual _ (hs _ hF)))
  have hle := contact_le_full L β A D z
  have hfinite := ne_top_of_le_ne_top hF (le_tsum (full H A D) z)
  simp only [c, coeff, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  gcongr

private theorem hat_tau {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Torus) :
    hat (twoPoint L β) θ = ((chiReal L β * phi L β θ : ℝ) : ℂ) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [Complex.ofReal_mul, ← phiHat_eq_ofReal_phi]
  unfold phiHat hat
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [coeff, normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]

private theorem interaction_return {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (B : ℝ≥0∞)
    (hB : (⨆ z, (Auxiliary523.JE L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) ≤ B) :
    let F := Auxiliary523.JE L ⋆ᵣ₊ (Auxiliary523.JE L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))
    (F ⋆ᵣ₊ F) 0 ≤ B := by
  intro F
  let J := Auxiliary523.JE L
  let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
  have hEq : F ⋆ᵣ₊ F = J ⋆ᵣ₊ (J ⋆ᵣ₊ (J ⋆ᵣ₊ (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)))) := by
    let : Std.Associative (α := Kernel) (· ⋆ᵣ₊ ·) := ⟨Auxiliary523.conv_assoc⟩
    let : Std.Commutative (α := Kernel) (· ⋆ᵣ₊ ·) := ⟨conv_comm⟩
    change (J ⋆ᵣ₊ (J ⋆ᵣ₊ τ₂)) ⋆ᵣ₊ (J ⋆ᵣ₊ (J ⋆ᵣ₊ τ₂)) = _
    ac_rfl
  have smooth {f : Kernel} (h : ∀ x, f x ≤ B) (x : Site) : (J ⋆ᵣ₊ f) x ≤ B := by
    rw [Auxiliary523.conv_eq, ← one_mul B, ← Auxiliary523.tsum_JE hL, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun y => mul_le_mul' le_rfl (h _)
  rw [hEq]
  exact smooth (fun x => smooth (fun y => smooth (fun z => (le_iSup
    (fun z => (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) z).trans hB) y) x) 0

private theorem hs_bound {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (B : ℝ≥0∞)
    (hB : (⨆ z, (Auxiliary523.JE L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) ≤ B) :
    (∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
      ‖(∑' z : Site, mFourier z θ *
        markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        ∂nuMeasure L β) ≤
    ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 4 * chiReal L β ^ 4)) * B := by
  let J := Auxiliary523.JE L
  let τ := twoPoint L β
  let H := J ⋆ᵣ₊ (J ⋆ᵣ₊ τ)
  let F := J ⋆ᵣ₊ (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
  let R : ℝ := flowG L β ^ 2 * chiReal L β
  let r (A D : Finset Site) : ℂ := ((R * A.card * D.card : ℝ) : ℂ)
  let V (A D : Finset Site) (θ : Torus) := ‖hat (contact L β A D) θ / r A D‖ₑ ^ 2
  let W (A D : Finset Site) (θ : Torus) := ‖hat (full H A D) θ / r A D‖ₑ ^ 2
  let M (A : Finset Site) (θ : Torus) := ‖fourierMark θ (A : Set Site)‖ₑ ^ 2
  have hJ : ∑' z, J z ≠ ⊤ := by rw [Auxiliary523.tsum_JE hL]; exact ENNReal.one_ne_top
  have hτ : ∑' z, τ z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hβ).ne
  have hH : ∑' z, H z ≠ ⊤ := conv_finite hJ (conv_finite hJ hτ)
  have hF : ∑' z, F z ≠ ⊤ := conv_finite hJ (conv_finite hJ (conv_finite hτ hτ))
  have hV (A D : Finset Site) : Measurable (V A D) := by
    exact ((hat_continuous (ne_top_of_le_ne_top (full_finite hH A D)
      (tsum_le_tsum (contact_le_full L β A D)))).div_const _).eNorm.measurable.pow_const _
  have hW (A D : Finset Site) : Measurable (W A D) := by
    exact ((hat_continuous (full_finite hH A D)).div_const _).eNorm.measurable.pow_const _
  have hWeq (A D : Finset Site) (θ : Torus) :
      W A D θ = (‖hat H θ / (R : ℂ)‖ₑ ^ 2 * M A θ) * M D θ := by
    unfold W M r
    rw [hat_full hH, Auxiliary214.fourierMark_coe, Auxiliary214.fourierMark_coe]
    rw [show hat H θ * (∑ a ∈ A, mFourier a θ) * conj (∑ d ∈ D, mFourier d θ) /
        ((R * A.card * D.card : ℝ) : ℂ) =
        hat H θ / (R : ℂ) * (((A.card : ℝ) : ℂ)⁻¹ * ∑ a ∈ A, mFourier a θ) *
          conj (((D.card : ℝ) : ℂ)⁻¹ * ∑ d ∈ D, mFourier d θ) by
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, div_eq_mul_inv,
        mul_inv_rev]
      push_cast
      ring]
    have hn (u : ℂ) : ‖conj u‖ₑ = ‖u‖ₑ := by
      rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    simp only [eNorm_mul, hn, mul_pow]
  -- Exchange the two shape averages with the frequency integral.
  have hvw :
      (∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          V A D θ)) ∂nuMeasure L β) ≤
        ∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          W A D θ)) ∂nuMeasure L β := by
    rw [integral_average hβ _ (fun A => average_measurable hβ _ (hV A)),
      integral_average hβ _ (fun A => average_measurable hβ _ (hW A))]
    apply average_mono hβ
    intro A
    rw [integral_average hβ _ (hV A), integral_average hβ _ (hW A)]
    exact average_mono hβ fun D => integral_contact_le hβ hL A D (r A D)
  have hfθ (θ : Torus) : hat F θ = hat H θ * hat τ θ := by
    rw [show F = H ⋆ᵣ₊ τ by simp only [F, H, Auxiliary523.conv_assoc], hat_conv hH hτ]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hP (θ : Torus) : 0 ≤ phi L β θ := (Auxiliary265.nsq_fourierMark hβ θ).2
  let S := flowG L β ^ 2 * chiReal L β ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  -- The independent shape averages supply two factors of the normalized transform.
  have hpoint (θ : Torus) :
      volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => W A D θ)) =
        ENNReal.ofReal (S⁻¹ ^ 2) * ‖hat F θ‖ₑ ^ 2 := by
    simp_rw [hWeq, average_const_mul hβ]
    have hM : volumeBiased L β (finLift fun A => M A θ) = ENNReal.ofReal (phi L β θ) :=
      average_mark hβ θ
    rw [show (fun A : Finset Site => ‖hat H θ / (R : ℂ)‖ₑ ^ 2 * M A θ *
        volumeBiased L β (finLift fun D => M D θ)) =
        (fun A => (‖hat H θ / (R : ℂ)‖ₑ ^ 2 *
          volumeBiased L β (finLift fun D => M D θ)) * M A θ) by
      funext A
      ac_rfl, average_const_mul hβ, hM]
    have hm :
        ‖hat H θ / (R : ℂ)‖ₑ * ENNReal.ofReal (phi L β θ) =
          ENNReal.ofReal S⁻¹ * ‖hat F θ‖ₑ := by
      rw [hfθ, hat_tau hβ, ← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg
        (by dsimp [R]; positivity), eNorm_mul, ← ofReal_norm (x := ((chiReal L β * phi L β θ : ℝ) : ℂ)),
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hχ.le (hP θ)), ← ofReal_norm (x := hat H θ)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [R, S]
      field_simp
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hS.le), ← mul_pow, ← hm, mul_pow]
    simp only [pow_two]
    ac_rfl
  have hsymJ (z : Site) : J (-z) = J z := by
    simp only [J, Auxiliary523.JE, Bridge.interaction_neg]
  have hsymτ (z : Site) : τ (-z) = τ z := twoPoint_neg L β z
  have hsymF (z : Site) : F (-z) = F z := conv_symm hsymJ
    (conv_symm hsymJ (conv_symm hsymτ hsymτ)) z
  refine le_trans (b := ∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β
    (finLift fun D => W A D θ)) ∂nuMeasure L β) ?_ ?_
  · convert hvw using 5
    simp only [V, hat, coeff, contact, r, R, Auxiliary257.markedContactKernel_one, mul_comm]
  · simp_rw [hpoint]
    rw [lintegral_const_mul _ ((hat_continuous hF).eNorm.measurable.pow_const (2 : ℕ)),
      nuMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have eq : S⁻¹ ^ 2 * corrLength L β ^ 6 =
        corrLength L β ^ 6 / (flowG L β ^ 4 * chiReal L β ^ 4) := by
      dsimp [S]
      ring
    rw [eq]
    exact mul_le_mul' le_rfl ((hat_square hF hsymF).trans (interaction_return hL B hB))

end Auxiliary621

/-- The early-window input supplies the convolution estimate and the scale bounds. -/
theorem entry_coarse_alternating_hilbert_schmidt_integral_of_inputs_v3
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_global_operator_norm_and_square_integral :
    ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4)) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal C := by
  have _ := h_global_operator_norm_and_square_integral
  obtain ⟨Cb, C, c, hCb, hC, _, L₀, hL₀, hc, hunif, _, _⟩ := h_entry_coarse_early_regime
  obtain ⟨N, hN, hu⟩ := hunif 1 (by norm_num)
  obtain ⟨_, k, K, hk, hK, hp⟩ := entry_parameters
  refine ⟨Cb, 128 * C * K, hCb, by positivity, N, by omega, ?_⟩
  intro L hL β hβ hlo hhi
  have hL1 : 1 ≤ L := by omega
  have h := hc L (by omega)
  have hg := h.1 β hβ hlo hhi
  have hG : 0 < flowG L β := by linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreturn⟩ := h.2.2.2 β hβ hlo hhi
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hq : 0 < entryQJ L := lt_of_lt_of_le (by positivity) (hp L hL1).1
  have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
  have hclose := hu L hL β hβ hlo hhi
  have hS : flowS L β ≤ 2 * entryQJ L := by
    apply (div_le_iff₀ hq).mp
    linarith [le_abs_self (flowS L β / entryQJ L - 1), abs_nonneg (flowG L β - 1),
      abs_nonneg (flowV L β - 1)]
  have hsEq : flowS L β = corrLength L β ^ 2 / chiReal L β := by rw [corrLength_sq, flowS]
  have hs0 : 0 ≤ flowS L β := by rw [hsEq]; positivity
  have hcube : entryJ L * flowS L β ^ 3 ≤ 8 * K := by
    calc
      _ ≤ entryJ L * (2 * entryQJ L) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hS _) hj
      _ = 8 * (entryJ L * entryQJ L ^ 3) := by ring
      _ ≤ _ := by gcongr; exact (hp L hL1).2.2.2
  have hG4 : (1 / 16 : ℝ) ≤ flowG L β ^ 4 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hg 4 using 1
    norm_num
  refine (Auxiliary621.hs_bound hL1 hβ hG _ hreturn).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * (entryJ L * flowS L β ^ 3) / flowG L β ^ 4 := by
      rw [hsEq]
      field_simp
    _ ≤ 128 * C * K := by
      apply (div_le_iff₀ (pow_pos hG _)).mpr
      calc
        _ ≤ C * (8 * K) := mul_le_mul_of_nonneg_left hcube hC.le
        _ = (128 * C * K) * (1 / 16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hG4 (by positivity)

end Z6
