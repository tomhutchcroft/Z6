module

public import Mathlib
public import Z6.Proofs.AlternatingOpenPathMassUpperAux
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.VolumeForcingIdentityAux

/-! # Positive volume kernel and endpoint estimates -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2989.AlternatingVolumeBlockEndpointForm

open Auxiliary1208 (Site Shape prob)
open Auxiliary2985.AlternatingOpenPathMassUpper

variable {L : ℕ} {β : ℝ≥0}

theorem avg_eq (h : Valid L β) (f : Finset Site → ℝ≥0∞) :
    avg L β f = ∑' A : Shape, prob L β A * f A.1 := by
  simpa only [finLift_coe] using ((vb h (finLift f)).symm.trans
    (Auxiliary1208.volume_sum h.hb (finLift f)))

private theorem kernel_vol (h : Valid L β) (A H : Finset Site) :
    (markedContactKernel L β (fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)) A H).re =
      zetaReal L β * (Kp L β 1 A H).toReal := by
  have hz (E : Set Site) : (((E.encard : ℝ≥0∞).toReal : ℝ) : ℂ) =
      (zetaReal L β : ℂ) * (normalizedVolume L β E : ℂ) := by
    rw [← Complex.ofReal_mul, normalizedVolume, mul_div_cancel₀ _ (zp h).ne']
  have he : markedContactKernel L β (fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)) A H =
      (zetaReal L β : ℂ) *
        markedContactKernel L β (fun _ E _ _ => (normalizedVolume L β E : ℂ)^1) A H := by
    unfold markedContactKernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [pow_one, hz, mul_left_comm _ (zetaReal L β : ℂ), mul_assoc, tsum_mul_left]
  rw [he, kernel h, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem volume_series (h : Valid L β) (A H : Finset Site) :
    (let k (z : Site) := (markedContactKernel L β (fun _ E _ _ =>
        ((E.encard : ℝ≥0∞).toReal : ℂ)) A (z +ᵥ H)).re
     Summable k ∧ (∀ z, 0 ≤ k z) ∧
       (∑' z, k z) / (den L β A H * zetaReal L β) = (U L β 1 A H).toReal) := by
  dsimp only
  simp_rw [kernel_vol h]
  have hs : (∑' z : Site, Kp L β 1 A (z +ᵥ H)) < ⊤ :=
    (Auxiliary1207.K_sum h.hl h.hb 1 A H).trans_lt
      (ENNReal.mul_lt_top (Auxiliary1207.mass_finite h.hl h.hb 1 A) (by simp))
  refine ⟨(ENNReal.summable_toReal hs.ne).mul_left _, fun _ =>
    mul_nonneg (zp h).le ENNReal.toReal_nonneg, ?_⟩
  rw [tsum_mul_left, U, ENNReal.toReal_div, ENNReal.toReal_ofReal]
  · rw [ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top hs.ne (le_tsum _ z))]
    rw [mul_comm (den L β A H), div_mul_eq_div_div, mul_comm (zetaReal L β), mul_div_cancel_right₀ _ (zp h).ne']
  · unfold den
    positivity [gp h, cp h]

theorem symmetric (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    U L β 1 A H = U L β 1 H A := by
  unfold U
  congr 1
  · rw [← (Equiv.neg Site).tsum_eq (fun x => Kp L β 1 H (x +ᵥ A))]
    refine tsum_congr fun x => ?_
    change Kp L β 1 A (x +ᵥ H) = Kp L β 1 H (-x +ᵥ A)
    rw [swapK, ← Auxiliary170.image_eq_vadd, ← Auxiliary170.image_eq_vadd]
    have hx : (H.image (· + x)).image (· + -x) = H := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun a _ => add_neg_cancel_right a x) |>.trans Finset.image_id
    have he := Auxiliary170.Kpos_shift L β 1 (fun _ => 1) (H.image (· + x)) A (-x)
    rw [hx] at he
    exact he.symm
  · unfold den
    ring_nf

theorem row_sum (h : Valid L β) (A : Shape) :
    (∑' H : Shape, prob L β H * U L β 1 A.1 H.1) = B L β 1 1 A.1 := by
  rw [translateB h inv_one, avg_eq h]
  simp

theorem vb_real_eq (h : Valid L β) (f : Finset Site → ℝ) (hf : ∀ A, 0 ≤ f A) :
    volumeBiasedReal L β (finLift f) = (∑' A : Shape, prob L β A * ENNReal.ofReal (f A.1)).toReal := by
  rw [Auxiliary49.volumeBiasedReal_eq_toReal h.hb, Auxiliary1208.volume_sum h.hb]
  · simp only [finLift_coe]
  · intro A
    unfold finLift
    split
    · exact hf _
    · exact le_rfl

/-- The square of a positive kernel is bounded using the row integral where the
attachment rate is at most two, and the squared rate deviation elsewhere. -/
private theorem kernel_square {k g d e : ℝ≥0∞} (hk : k ≤ g * d) (hd : d ≤ 1 + e) :
    k ^ 2 ≤ 2 * g * k + 4 * g ^ 2 * e ^ 2 := by
  by_cases he : e ≤ 1
  · have h : d ≤ 2 := (hd.trans (add_le_add_right he 1)).trans_eq (by norm_num)
    calc
      k ^ 2 ≤ (g * 2) * k := by rw [sq]; exact mul_le_mul_left (hk.trans (mul_le_mul_right h g)) k
      _ ≤ _ := by rw [mul_comm g 2]; exact le_self_add
  · have h : d ≤ 2 * e := calc
      d ≤ 1 + e := hd
      _ ≤ e + e := add_le_add_left (le_of_not_ge he) _
      _ = _ := by ring
    calc
      k ^ 2 ≤ (g * (2 * e)) ^ 2 := pow_le_pow_left' (hk.trans (mul_le_mul_right h g)) _
      _ = 4 * g ^ 2 * e ^ 2 := by ring
      _ ≤ _ := le_add_self

/-- Schur on the rows of mass at most two and a squared-kernel estimate for
the complementary rows. -/
theorem endpoint_form {ι : Type*} (p f e u : ι → ℝ≥0∞) (k : ι → ι → ℝ≥0∞)
    (g C Q S : ℝ≥0∞) (hp : (∑' i, p i) = 1)
    (hsymm : ∀ i j, k i j = k j i)
    (hcap : ∀ i j, k i j ≤ g * (1 + e j))
    (hrow : ∀ i, (∑' j, p j * k i j) ≤ 1 + u i)
    (hu : (∑' i, p i * u i) ≤ Q)
    (he : (∑' i, p i * e i ^ 2) ≤ S)
    (hf : (∑' i, p i * f i ^ 2) ≤ C) :
    (∑' i, ∑' j, p i * p j * (f i * f j * k i j)) ≤
      4 * C + 2 * (4 * g * Q + 4 * g ^ 2 * S + C ^ 2) := by
  classical
  let b i := ∑' j, p j * k i j
  let good i j := if b i ≤ 2 ∧ b j ≤ 2 then k i j else 0
  let bad i j := if b i ≤ 2 then 0 else k i j
  let form (J : ι → ι → ℝ≥0∞) := ∑' i, ∑' j, p i * p j * (f i * f j * J i j)
  have hflip (J : ι → ι → ℝ≥0∞) : form (fun i j => J j i) = form J := by
    unfold form
    rw [tsum_comm]
    exact tsum_congr fun i => tsum_congr fun j => by ac_rfl
  have hgood_symm i j : good i j = good j i := by
    simp only [good, and_comm (a := b i ≤ 2), hsymm i j]
  have hgood_row i : (∑' j, p j * good i j) ≤ 2 := by
    by_cases hi : b i ≤ 2
    · refine le_trans (tsum_le_tsum fun j => mul_le_mul_right ?_ (p j)) hi
      unfold good
      split <;> simp
    · simp [good, hi]
  have hgood : form good ≤ 4 * C := by
    have hsq : (∑' i, ∑' j, p i * p j * (f i ^ 2 * good i j)) ≤ 2 * C := by
      calc
        _ = ∑' i, (p i * f i ^ 2) * ∑' j, p j * good i j := by
          refine tsum_congr fun i => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ac_rfl
        _ ≤ ∑' i, (p i * f i ^ 2) * 2 :=
          tsum_le_tsum fun i => mul_le_mul_right (hgood_row i) _
        _ ≤ _ := by rw [ENNReal.tsum_mul_right, mul_comm]; exact mul_le_mul_right hf _
    calc
      form good ≤ ∑' i, ∑' j, p i * p j * ((f i ^ 2 + f j ^ 2) * good i j) :=
        tsum_le_tsum fun i => tsum_le_tsum fun j =>
          mul_le_mul_right (mul_le_mul_left (Auxiliary416.mul_le_sq_add_sq (f i) (f j)) _) _
      _ = (∑' i, ∑' j, p i * p j * (f i ^ 2 * good i j)) +
          (∑' i, ∑' j, p i * p j * (f i ^ 2 * good i j)) := by
        simp only [add_mul, mul_add, tsum_add]
        congr 1
        rw [tsum_comm]
        exact tsum_congr fun i => tsum_congr fun j => by rw [hgood_symm j i]; ac_rfl
      _ ≤ _ := by
        rw [show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
        exact add_le_add hsq hsq
  have hbad_row i : (∑' j, p j * bad i j ^ 2) ≤ 4 * g * u i + 4 * g ^ 2 * S := by
    by_cases hi : b i ≤ 2
    · simp [bad, hi]
    have hui : 1 ≤ u i := by
      by_contra! hu'
      have htwo : 1 + u i ≤ (2 : ℝ≥0∞) :=
        (add_le_add_right hu'.le 1).trans_eq (by norm_num)
      exact hi ((hrow i).trans htwo)
    have hbi : b i ≤ 2 * u i :=
      (hrow i).trans ((add_le_add_left hui (u i)).trans_eq (by ring))
    calc
      _ ≤ ∑' j, p j * (2 * g * k i j + 4 * g ^ 2 * e j ^ 2) := by
        refine tsum_le_tsum fun j => mul_le_mul_right ?_ _
        simpa only [bad, hi, ite_false] using kernel_square (hcap i j) (le_refl (1 + e j))
      _ = (2 * g) * b i + (4 * g ^ 2) * ∑' j, p j * e j ^ 2 := by
        simp only [show ∀ j, p j * (2 * g * k i j + 4 * g ^ 2 * e j ^ 2) =
          (2 * g) * (p j * k i j) + (4 * g ^ 2) * (p j * e j ^ 2) from fun j => by ring,
          tsum_add, ENNReal.tsum_mul_left, b]
      _ ≤ _ := by
        exact (add_le_add (mul_le_mul_right hbi _) (mul_le_mul_right he _)).trans_eq (by ring)
  have hbad : form bad ≤ 4 * g * Q + 4 * g ^ 2 * S + C ^ 2 := by
    calc
      form bad ≤ ∑' i, ∑' j, p i * p j * (bad i j ^ 2 + f i ^ 2 * f j ^ 2) := by
        refine tsum_le_tsum fun i => tsum_le_tsum fun j => mul_le_mul_right ?_ _
        rw [mul_comm (f i * f j), ← mul_pow]
        exact Auxiliary416.mul_le_sq_add_sq _ _
      _ = (∑' i, p i * ∑' j, p j * bad i j ^ 2) + (∑' i, p i * f i ^ 2) ^ 2 := by
        simp only [mul_add, tsum_add, mul_assoc, ENNReal.tsum_mul_left, sq]
        congr 1
        simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => tsum_congr fun j => by ac_rfl
      _ ≤ _ := by
        apply add_le_add _ (pow_le_pow_left' hf _)
        refine (tsum_le_tsum fun i => mul_le_mul_right (hbad_row i) _).trans ?_
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hp, one_mul]
        apply add_le_add_left _ _
        simp_rw [mul_left_comm (p _) (4 * g), ENNReal.tsum_mul_left]
        exact mul_le_mul_right hu _
  have hs i j : k i j ≤ good i j + bad i j + bad j i := by
    by_cases hi : b i ≤ 2 <;> by_cases hj : b j ≤ 2 <;>
      simp [good, bad, hi, hj, hsymm j i]
  calc
    _ ≤ form good + form bad + form (fun i j => bad j i) := by
      simp only [form, ← tsum_add, ← mul_add]
      exact tsum_le_tsum fun i => tsum_le_tsum fun j => mul_le_mul_right (mul_le_mul_right (hs i j) _) _
    _ ≤ _ := by
      rw [hflip bad, two_mul, add_assoc]
      exact add_le_add hgood (add_le_add hbad hbad)

theorem scale_ratio {c Ct lam G : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hlamt : lam ≤ Ct)
    (hG : c * lam ^ (0.287 : ℝ) ≤ G) :
    G⁻¹ * Real.sqrt lam ≤ c⁻¹ * Ct ^ (0.213 : ℝ) := by
  rw [Real.sqrt_eq_rpow, inv_mul_eq_div]
  calc
    _ ≤ lam ^ (1 / 2 : ℝ) / (c * lam ^ (0.287 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hG
    _ = c⁻¹ * lam ^ (0.213 : ℝ) := by
      rw [show (0.213 : ℝ) = 1 / 2 - 0.287 by norm_num, Real.rpow_sub hlam]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hlam.le hlamt (by norm_num)) (inv_nonneg.mpr hc.le)

theorem volume_fourth (h : Valid L β) {C : ℝ}
    (hvol : (volumeMoment L β 5).toReal / (chiReal L β * zetaReal L β ^ 4) ≤ C) :
    avg L β (z L β ^ 4) ≤ ENNReal.ofReal C := by
  change avg L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 4) ≤ _
  rw [← vb h (fun E => ENNReal.ofReal (normalizedVolume L β E) ^ 4),
    Auxiliary2967.volumeBiased_normalizedVolume_pow h.hb]
  exact ENNReal.ofReal_le_ofReal hvol

private theorem second_excess_sq (h : Valid L β)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1) :
    avg L β (fun A => (D L β 1 A - 1) ^ 2) ≤ eta2 L β := by
  unfold eta2 centredD2
  rw [vb h]
  apply amono
  intro A
  simp only [finLift_coe]
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  apply pow_le_pow_left'
  apply tsub_le_iff_right.mpr
  rw [D, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (abs_nonneg _) zero_le_one]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hm, le_abs_self (attachRate L β 2 A -
    volumeBiasedReal L β (finLift (attachRate L β 2)))]

private theorem first_fourth (h : Valid L β) {s R : ℝ≥0∞}
    (he : avg L β (err L β ^ 2) ≤ s ^ 2) (hR : invG L β * s ≤ R) :
    avg L β (D L β 0 ^ 4) ≤ 16 + 4 * R ^ 2 := by
  let g := invG L β
  have hpt : D L β 0 ^ 4 ≤ (16 : Finset Site → ℝ≥0∞) + (4 * g ^ 2) • (err L β ^ 2) := by
    intro A
    have heA := de (L := L) (b := β) A
    simp only [Pi.pow_apply, Pi.add_apply, Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hd : D L β 0 A ≤ 2
    · exact (pow_le_pow_left' hd 4).trans (by norm_num)
    · have he1 : 1 ≤ err L β A := by
        by_contra! hh
        exact hd (heA.trans ((add_le_add_right hh.le 1).trans_eq (by norm_num)))
      have hde : D L β 0 A ≤ 2 * err L β A :=
        heA.trans ((add_le_add_left he1 _).trans_eq (by ring))
      calc
        _ ≤ g ^ 2 * (2 * err L β A) ^ 2 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          exact mul_le_mul' (pow_le_pow_left' (Dle h 0 A) _) (pow_le_pow_left' hde _)
        _ = 4 * g ^ 2 * err L β A ^ 2 := by ring
        _ ≤ _ := le_add_self
  refine (amono hpt).trans ?_
  rw [aadd, ascale, show (16 : Finset Site → ℝ≥0∞) = (16 : ℝ≥0∞) • 1 by ext; simp,
    ascale, mass h, mul_one]
  apply add_le_add_right
  exact (mul_le_mul_right he _).trans (by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left' hR _) _)

theorem row_excess (h : Valid L β) {s R C : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ⊤)
    (hR : invG L β * s ≤ R)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1)
    (hη₁ : eta1 L β ≤ s ^ 2) (hη₂ : eta2 L β ≤ s ^ 2)
    (hz : avg L β (z L β ^ 4) ≤ C) :
    let e := fun A : Shape => D L β 1 A.1 - 1
    ∃ u : Shape → ℝ≥0∞,
      (∀ A H : Shape, U L β 1 A.1 H.1 ≤ invG L β * (1 + e H)) ∧
      (∀ A : Shape, (∑' H : Shape, prob L β H * U L β 1 A.1 H.1) ≤ 1 + u A) ∧
      (∑' A : Shape, prob L β A * u A) ≤ s * (18 + C + 4 * R ^ 2) ∧
      (∑' A : Shape, prob L β A * e A ^ 2) ≤ s ^ 2 := by
  intro e
  let e₂ : Finset Site → ℝ≥0∞ := fun A => D L β 1 A - 1
  let v := e₂ + T L β (z L β * err L β)
  have he₁ := (err_sq h hmean₁).trans hη₁
  have he₂ := (second_excess_sq h hmean₂).trans hη₂
  have he₂' : avg L β e₂ ≤ s := by
    apply (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, avg_eq h e₂, ← one_mul (s ^ 2), ← Auxiliary1208.prob_total h.hb]
    refine (Auxiliary93.weighted_schwarz (prob L β) (fun A => e₂ A.1)).trans ?_
    exact mul_le_mul_right (by simpa only [avg_eq h, Pi.pow_apply, e₂] using he₂) _
  have hprod : avg L β ((z L β * D L β 0) ^ 2) ≤ C + (16 + 4 * R ^ 2) := by
    refine (amono (g := z L β ^ 4 + D L β 0 ^ 4) ?_).trans ?_
    · intro A
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, mul_pow]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
      exact Auxiliary416.mul_le_sq_add_sq (z L β A ^ 2) (D L β 0 A ^ 2)
    · rw [aadd]
      exact add_le_add hz (first_fourth h he₁ hR)
  have hc : InvF (z L β * err L β) := by
    intro A x
    have hzi := zi h 1 A x
    simp only [Pi.pow_apply, pow_one] at hzi
    simp only [Pi.mul_apply, inv_err h A x, hzi]
  have hrem : avg L β (T L β (z L β * err L β)) ≤ s * (C + (16 + 4 * R ^ 2) + 1) := by
    rw [meanT h hc, mul_right_comm]
    exact (young hs hs' he₁ (z L β * D L β 0)).trans
      (mul_le_mul_right (add_le_add_left hprod 1) s)
  refine ⟨fun A => v A.1, ?_, ?_, ?_, ?_⟩
  · intro A H
    exact (symmetric L β A.1 H.1 ▸ cap h (j := 1) le_rfl H.1 A.1).trans
      (mul_le_mul_right (by dsimp only [e]; rw [add_comm]; exact le_tsub_add) _)
  · intro A
    rw [row_sum h]
    refine (major h 1 A.1).trans ?_
    simp only [pow_one]
    have hcmp : z L β * D L β 0 ≤ z L β + z L β * err L β := by
      intro H
      simpa only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, mul_add, mul_one] using
        mul_le_mul_right (de (L := L) (b := β) H) (z L β H)
    have hT := tmono (L := L) (b := β) hcmp A.1
    rw [tadd, show T L β (z L β) = D L β 1 by
      simpa only [pow_one] using funext (Dr h (j := 1) le_rfl)] at hT
    refine hT.trans ?_
    simp only [v, Pi.add_apply]
    rw [← add_assoc]
    apply add_le_add_left
    rw [add_comm]
    exact le_tsub_add
  · change (∑' A : Shape, prob L β A * v A.1) ≤ _
    rw [← avg_eq h, aadd]
    exact (add_le_add he₂' hrem).trans_eq (by ring)
  · simpa only [avg_eq h, Pi.pow_apply, e₂, e] using he₂

/-- Return to the two real volume-biased integrals using bounded shape tests. -/
theorem real_form (h : Valid L β) (F : Finset Site → ℝ) {Q C : ℝ} (hQ : 0 ≤ Q)
    (hC : 0 ≤ C) (hF : ∀ A, 0 ≤ F A) (hFb : ∀ A : Shape, F A.1 ≤ Q)
    (hform : (∑' A : Shape, ∑' H : Shape, prob L β A * prob L β H *
        (ENNReal.ofReal (F A.1) * ENNReal.ofReal (F H.1) * U L β 1 A.1 H.1)) ≤ ENNReal.ofReal C) :
    let inner := fun A H : Finset Site => F A * F H * (U L β 1 A H).toReal
    (∀ A : Finset Site, Integrable (fun ω =>
      ((cluster ω 0).encard : ℝ≥0∞).toReal * finLift (inner A) (cluster ω 0))
        (percolationMeasure L β)) ∧
    Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
        finLift (fun A => volumeBiasedReal L β (finLift (inner A))) (cluster ω 0))
      (percolationMeasure L β) ∧
    volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β (finLift (inner A))) ≤ C := by
  intro inner
  let g := (flowG L β)⁻¹
  let M := Q ^ 2 * g ^ 2
  have hg : 0 ≤ g := (inv_pos.mpr (gp h)).le
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hk (A H : Finset Site) : U L β 1 A H ≤ ENNReal.ofReal g ^ 2 := by
    rw [sq]
    exact (cap h (j := 1) le_rfl A H).trans (mul_le_mul_right (Dle h 1 A) _)
  have hkfin (A H : Finset Site) : U L β 1 A H ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hk A H)
  have hzero (H : Finset Site) : U L β 1 ∅ H = 0 := by simp [U, emptyK]
  have hi (A H) : 0 ≤ inner A H :=
    mul_nonneg (mul_nonneg (hF A) (hF H)) ENNReal.toReal_nonneg
  have hib (A H) : inner A H ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa only [inner, hzero, ENNReal.toReal_zero, mul_zero] using hM
    rcases H.eq_empty_or_nonempty with rfl | hH
    · simpa only [inner, symmetric L β A ∅, hzero, ENNReal.toReal_zero, mul_zero] using hM
    have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hk A H)
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hg] at hh
    change F A * F H * (U L β 1 A H).toReal ≤ Q ^ 2 * g ^ 2
    rw [sq Q]
    exact mul_le_mul (mul_le_mul (hFb ⟨A,hA⟩) (hFb ⟨H,hH⟩) (hF _) hQ) hh
      ENNReal.toReal_nonneg (mul_nonneg hQ hQ)
  let a A := volumeBiasedReal L β (finLift (inner A))
  have ha (A) : a A = (∑' H : Shape, prob L β H * ENNReal.ofReal (inner A H.1)).toReal :=
    vb_real_eq h _ (hi A)
  have hab (A) : (∑' H : Shape, prob L β H * ENNReal.ofReal (inner A H.1)) ≤ ENNReal.ofReal M := by
    refine (tsum_le_tsum fun H : Shape => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hib A H.1)) _).trans_eq ?_
    rw [ENNReal.tsum_mul_right, Auxiliary1208.prob_total h.hb, one_mul]
  have hain (A) : |a A| ≤ M := by
    rw [ha, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hM]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hab A)
  refine ⟨?_, ?_, ?_⟩
  · intro A
    simpa only [pow_one, Auxiliary818.aReal] using
      Auxiliary820.integrable_weighted_finLift h.hb 1 (inner A)
        (fun H => by rw [abs_of_nonneg (hi A H)]; exact hib A H)
  · simpa only [pow_one, Auxiliary818.aReal] using Auxiliary820.integrable_weighted_finLift h.hb 1 a hain
  · change volumeBiasedReal L β (finLift a) ≤ C
    rw [vb_real_eq h a (fun A => ha A ▸ ENNReal.toReal_nonneg), ← ENNReal.toReal_ofReal hC]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    refine le_trans (le_of_eq (tsum_congr fun A => ?_)) hform
    rw [ha, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hab A.1)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun H => ?_
    dsimp only [inner]
    rw [ENNReal.ofReal_mul (mul_nonneg (hF _) (hF _)), ENNReal.ofReal_mul (hF _),
      ENNReal.ofReal_toReal (hkfin A.1 H.1)]
    ac_rfl

end Z6.Auxiliary2989.AlternatingVolumeBlockEndpointForm
