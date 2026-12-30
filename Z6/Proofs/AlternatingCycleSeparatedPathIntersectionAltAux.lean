module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Cycles.GraphCore
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Assembly.MarkedAttachmentMeans

/-! The endpoint row of the middle-vertex estimate equals the row of the run estimate. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2976
namespace AlternatingCycleSeparatedPathIntersection

open Auxiliary1208 (Site Shape prob)
open Auxiliary77 (shift kernel)

variable {L : ℕ} {β : ℝ≥0}

private theorem vshift (C : Shape) (z : Site) : z +ᵥ C.1 = (shift C z).1 := by
  rw [Auxiliary257.finset_vadd_eq_image]
  simp [shift, Finset.map_eq_image]

private theorem phase (z : Site) : mFourier z 0 = 1 := by simp [mFourier]

private theorem ker_real (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (↑((∑' z : Site, (markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C.1)).re) /
      (flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card)) : ℂ) = kernel L β 0 A C := by
  rw [Complex.ofReal_div]
  simp only [vshift, marked_one_eq_contact, Complex.ofReal_re,
    Complex.ofReal_tsum, kernel, phase, one_mul, div_eq_inv_mul]

private theorem ker_symm (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    kernel L β 0 C A = kernel L β 0 A C := by
  have h := Auxiliary77.kernel_hermitian L β 0 A C
  rwa [← ker_real, Complex.conj_ofReal, ker_real] at h

private theorem ker_shift (L : ℕ) (β : ℝ≥0) (A C : Shape) (z : Site) :
    kernel L β 0 A (shift C z) = kernel L β 0 A C := by
  simpa only [Auxiliary77.shift_zero, phase, one_mul] using Auxiliary77.kernel_translate L β 0 A C 0 z

private theorem step (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set Site → ℂ) (r : Shape → ℂ)
    (hg : ∀ S : Shape, g S.1 = r S) (hr : ∀ S z, r (shift S z) = r S)
    (C : Shape) (hs : Summable fun S : Shape =>
      ((prob L β S).toReal : ℂ) * r S * kernel L β 0 S C) :
    markedBlock L β (fun _ _ _ _ => 1) g C.1 =
      ∑' S : Shape, ((prob L β S).toReal : ℂ) * r S * kernel L β 0 S C := by
  let f := finLift fun S : Finset Site =>
    (∑' z : Site, markedContactKernel L β (fun _ _ _ _ => 1) C.1 (z +ᵥ S) *
      g (z +ᵥ S : Finset Site)) /
      ((flowG L β ^ 2 * chiReal L β * C.1.card * S.card : ℝ) : ℂ)
  have he (S : Shape) : f S.1 = r S * kernel L β 0 S C := by
    unfold f
    rw [finLift_coe, ker_symm, ← ker_real]
    simp only [vshift, hg, hr, marked_one_eq_contact, Complex.ofReal_re,
      Complex.ofReal_div, Complex.ofReal_tsum, tsum_mul_right]
    ring
  rw [markedBlock, finLift_coe]
  change volumeBiasedComplex L β (fun _ => f) = _
  rw [Auxiliary1208.complex_sum hβ f]
  · simp only [he, mul_assoc]
  · have hn := tsum_eNorm_ne_top_iff_summable_norm.mpr hs.norm
    apply lt_top_iff_ne_top.mpr
    simpa only [he, mul_assoc, eNorm_mul, ← ofReal_norm (x := ((_ : ℝ) : ℂ)),
      Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary1208.prob_ne_top hβ _)] using hn

private theorem block_zero (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (∑' z : Site, mFourier z 0 * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C.1) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)) = kernel L β 0 A C := by
  rw [tsum_div_const, div_eq_inv_mul]
  simp only [kernel, vshift, marked_one_eq_contact]

/-- The row of the endpoint estimate equals the row of the run estimate. -/
private theorem fd_eq_row (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hp : ∀ θ j (A C : Shape), Summable (Auxiliary1294.step L β θ (Auxiliary1294.power L β θ j) A C))
    (A : Shape) :
    Real.sqrt (volumeBiasedReal L β fun D =>
      ‖((markedBlock L β (fun _ _ _ _ => 1))^[47]) (finLift fun C : Finset Site =>
        (((∑' z : Site, (markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C)).re) /
          (flowG L β ^ 2 * chiReal L β * A.1.card * C.card) : ℝ) : ℂ)) D‖ ^ 2) =
      (Auxiliary1294.row L β A).toReal := by
  let P := fun (j : ℕ) (A S : Shape) => Auxiliary1294.power L β 0 j A S
  have h0 : P 0 = kernel L β 0 := funext fun A => funext fun S => block_zero L β A S
  have h1 : Auxiliary1294.block L β 0 = kernel L β 0 := h0
  have hk (R S : Shape) : Auxiliary1294.block L β 0 R S = kernel L β 0 R S := congrFun (congrFun h1 R) S
  have hs (j : ℕ) (A S : Shape) : HasSum (fun R : Shape =>
      ((prob L β R).toReal : ℂ) * P j A R * kernel L β 0 R S) (P (j+1) A S) := by
    have e : P (j+1) A S = ∑' R : Shape,
        ((prob L β R).toReal : ℂ) * P j A R * Auxiliary1294.block L β 0 R S := by
      show (((fun H A C => ∑' B, Auxiliary1294.step L β 0 H A C B)^[j+1]) (Auxiliary1294.block L β 0)) A S = _
      rw [Function.iterate_succ_apply']
    have hf : Auxiliary1294.step L β 0 (Auxiliary1294.power L β 0 j) A S = fun R : Shape =>
        ((prob L β R).toReal : ℂ) * P j A R * kernel L β 0 R S := by
      funext R
      simp only [Auxiliary1294.step, hk]
      rfl
    have := (hp 0 j A S).hasSum
    rw [hf] at this
    rw [e]
    simpa only [hk] using this
  have ht (j : ℕ) (S : Shape) (z : Site) : P j A (shift S z) = P j A S := by
    cases j with
    | zero => rw [h0, ker_shift]
    | succ j =>
      rw [← (hs j A _).tsum_eq, ← (hs j A S).tsum_eq]
      simp only [ker_shift]
  let B := markedBlock L β (fun _ _ _ _ => 1)
  have hi (j : ℕ) (S : Shape) : (B^[j]) (finLift fun C : Finset Site =>
      (((∑' z : Site, (markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C)).re) /
        (flowG L β ^ 2 * chiReal L β * A.1.card * C.card) : ℝ) : ℂ)) S.1 = P j A S := by
    induction j generalizing S with
    | zero =>
      rw [Function.iterate_zero_apply, finLift_coe, h0]
      exact ker_real L β A S
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← (hs j A S).tsum_eq]
      exact step hβ _ _ ih (ht j) S (hs j A S).summable
  have hx : volumeBiasedReal L β (fun D =>
      ‖(B^[47]) (finLift fun C : Finset Site =>
        (((∑' z : Site, (markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C)).re) /
          (flowG L β ^ 2 * chiReal L β * A.1.card * C.card) : ℝ) : ℂ)) D‖ ^ 2) =
      (∑' S : Shape, prob L β S * ‖P 47 A S‖ₑ ^ 2).toReal := by
    rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => sq_nonneg _), Auxiliary1208.volume_sum hβ]
    congr 1
    refine tsum_congr fun S => ?_
    rw [hi 47 S, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hx, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

open Auxiliary1294 in
/-- The marked part of the middle block, with the normalisation of the statement. -/
private noncomputable abbrev ymark (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑' s, Auxiliary1294.trans L β true A.val C.val s) / (den L β A C * zetaReal L β))

open Auxiliary1294 in
private theorem middle_sum (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (P : ℝ≥0∞) (A C B : Shape)
    (hs : ∀ b, Summable (Auxiliary1294.trans L β b A.val C.val))
    (hp : (∑' s, Auxiliary1294.trans L β false A.val C.val s) ≤ (flowG L β * chiReal L β)^2 * A.val.card * C.val.card *
      attachRate L β 1 A.val * attachRate L β 1 C.val) :
    (∑' s, ∑' t, middle L β (ENNReal.ofReal (zetaReal L β)) P A (Auxiliary1294.sh C s) (Auxiliary1294.sh B t)) ≤
      P * ENNReal.ofReal (chiReal L β) * rate L β A * rate L β C + P * ymark L β A C := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hg := Auxiliary243.flowG_pos hL hb
  have hx := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hd := den_pos hL hb A C
  have hn b s : 0 ≤ Auxiliary1294.trans L β b A.val C.val s := by rw [Auxiliary1294.trans, kr_eq hL hb]; positivity
  have ht b : (∑' s : Pt, kr L β (test b) A.val (s +ᵥ C.val)) = ENNReal.ofReal (∑' s, Auxiliary1294.trans L β b A.val C.val s) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (hn b) (hs b)]
    exact tsum_congr fun s => by rw [Auxiliary1294.trans, kr_eq hL hb, ENNReal.ofReal_toReal (kr_fin hL hb b _ _)]
  have hd' (s : Pt) : den L β A (Auxiliary1294.sh C s) = den L β A C := by simp only [den, sh_val, Finset.card_vadd_finset]
  simp only [middle, hd', sh_val, div_eq_mul_inv, ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (tsum_le_tsum (fun s : Pt => kr_sum (L := L) (β := β) (ENNReal.ofReal (zetaReal L β)) P A.val (s +ᵥ C.val) B.val)) _).trans ?_
  simp only [ENNReal.tsum_mul_left, tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right, ht]
  rw [← div_eq_mul_inv _ (ENNReal.ofReal (zetaReal L β)),
    ← ENNReal.ofReal_div_of_pos hz, mul_assoc P, mul_assoc (P * _), mul_assoc P, ← div_eq_mul_inv]
  have hr (i : ℕ) (E : Shape) : 0 ≤ attachRate L β i E.val := by unfold attachRate; positivity
  rw [ENNReal.add_div, mul_add]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_div_of_pos hd, rate, rate, ← ENNReal.ofReal_mul (add_nonneg (hr _ _) (hr _ _)),
      ← ENNReal.ofReal_mul hx.le]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hd]
    refine hp.trans ?_
    unfold den
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (flowG L β * chiReal L β))
      (Nat.cast_nonneg A.val.card)) (Nat.cast_nonneg C.val.card)) (mul_nonneg (hr 1 A) (hr 2 C))
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (flowG L β * chiReal L β))
      (Nat.cast_nonneg A.val.card)) (Nat.cast_nonneg C.val.card)) (mul_nonneg (hr 2 A) (hr 1 C))
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (flowG L β * chiReal L β))
      (Nat.cast_nonneg A.val.card)) (Nat.cast_nonneg C.val.card)) (mul_nonneg (hr 2 A) (hr 2 C))
    nlinarith only [h1, h2, h3]
  · refine le_of_eq (congrArg (P * ·) ?_)
    rw [← ENNReal.ofReal_div_of_pos hd, ymark, div_div, mul_comm]

open Auxiliary1294 in
private theorem trace_est {k : ℕ} [NeZero k] (i l : Fin k) (h₁ : 449 ≤ (l-i).val) (h₂ : (l-i).val + 448 ≤ k)
    (D : Shape → Shape → Shape → ℝ≥0∞)
    (hD : ∀ A C B z, D (Auxiliary1294.sh A z) (Auxiliary1294.sh C z) (Auxiliary1294.sh B z) = D A C B)
    (R S X W : ℝ≥0∞) (Y : Shape → Shape → ℝ≥0∞)
    (hsp : ∀ n, 448 ≤ n+1 → n+1 ≤ k → spatial L β n S)
    (hR : (∑' A, Auxiliary1034.prob L β A * row L β A ^ 2) ≤ R)
    (hF : (∑' A, Auxiliary1034.prob L β A * (row L β A * rate L β A)) ≤ R + 200)
    (hit : ∀ A C B, (∑' s, ∑' t, D A (Auxiliary1294.sh C s) (Auxiliary1294.sh B t)) ≤
      X * rate L β A * rate L β C + Y A C)
    (hY : (∑' A, Auxiliary1034.prob L β A * ∑' C, Auxiliary1034.prob L β C * (row L β A * row L β C * Y A C)) ≤ W) :
    trace L β 0 (mid L β i l D) ≤ X * S^2 * (R+200)^2 * R + S^2 * W * R := by
  obtain ⟨n,m,hn,hm,hn',hm',he⟩ := separate (L := L) (β := β) i l h₁ h₂ D hD
  rw [he]
  let f A := row L β A * rate L β A
  have e (A C B : Shape) :
      (∑' s, ∑' t, D A (Auxiliary1294.sh C s) (Auxiliary1294.sh B t) * run L β n (Auxiliary1294.sh C s) (Auxiliary1294.sh B t) *
        run L β m (Auxiliary1294.sh B t) A) ≤
      S^2 * row L β B ^ 2 * (X * f A * f C + row L β A * row L β C * Y A C) := by
    calc
      _ ≤ ∑' s, ∑' t, D A (Auxiliary1294.sh C s) (Auxiliary1294.sh B t) * (S * row L β C * row L β B) *
          (S * row L β B * row L β A) :=
        tsum_le_tsum fun s => tsum_le_tsum fun t => mul_le_mul' (mul_le_mul_right (hsp n hn hn' C B s t) _)
          (by simpa only [sh_zero] using hsp m hm hm' B A t 0)
      _ = (∑' s, ∑' t, D A (Auxiliary1294.sh C s) (Auxiliary1294.sh B t)) *
          ((S * row L β C * row L β B) * (S * row L β B * row L β A)) := by
        simp only [ENNReal.tsum_mul_right, mul_assoc]
      _ ≤ (X * rate L β A * rate L β C + Y A C) *
          ((S * row L β C * row L β B) * (S * row L β B * row L β A)) :=
        mul_le_mul_left (hit A C B) _
      _ = _ := by
        unfold f
        ring
  calc
    _ ≤ ∑' A, Auxiliary1034.prob L β A * ∑' C, Auxiliary1034.prob L β C * ∑' B, Auxiliary1034.prob L β B *
        (S^2 * row L β B ^ 2 * (X * f A * f C + row L β A * row L β C * Y A C)) := by
      refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
      simp_rw [unroot]
      refine tsum_le_tsum fun C => mul_le_mul_right ?_ _
      rw [tsum_comm]
      exact tsum_le_tsum fun B => by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (e A C B) _
    _ = X * S^2 * (∑' A, Auxiliary1034.prob L β A * f A)^2 * ∑' B, Auxiliary1034.prob L β B * row L β B ^ 2 +
        S^2 * (∑' A, Auxiliary1034.prob L β A * ∑' C, Auxiliary1034.prob L β C * (row L β A * row L β C * Y A C)) *
          ∑' B, Auxiliary1034.prob L β B * row L β B ^ 2 := by
      simp only [mul_add, tsum_add]
      congr 1
      · rw [sq (∑' A, Auxiliary1034.prob L β A * f A)]
        rw [mul_assoc (X * S^2), mul_assoc (∑' A, Auxiliary1034.prob L β A * f A)]
        conv_rhs => simp only [← ENNReal.tsum_mul_right]
        simp only [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
      · have key (u : Shape → Shape → ℝ≥0∞) (v : Shape → ℝ≥0∞) :
            ∑' A, ∑' C, ∑' B, u A C * v B = (∑' A, ∑' C, u A C) * ∑' B, v B := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        calc _ = ∑' A, ∑' C, ∑' B, (Auxiliary1034.prob L β A * (Auxiliary1034.prob L β C *
              (row L β A * row L β C * Y A C))) * (S^2 * (Auxiliary1034.prob L β B * row L β B ^ 2)) := by
              simp only [← ENNReal.tsum_mul_left]
              exact tsum_congr fun A => tsum_congr fun C => tsum_congr fun B => by ring
          _ = _ := by
            rw [key]
            have e3 : ∑' A, ∑' C, Auxiliary1034.prob L β A * (Auxiliary1034.prob L β C *
                (row L β A * row L β C * Y A C)) = ∑' A, Auxiliary1034.prob L β A * ∑' C,
                  Auxiliary1034.prob L β C * (row L β A * row L β C * Y A C) :=
              tsum_congr fun A => ENNReal.tsum_mul_left
            have e4 : ∑' B, S^2 * (Auxiliary1034.prob L β B * row L β B ^ 2) =
                S^2 * ∑' B, Auxiliary1034.prob L β B * row L β B ^ 2 := ENNReal.tsum_mul_left
            rw [e3, e4]
            ring
    _ ≤ _ := by
      refine add_le_add (mul_le_mul' (mul_le_mul_right (pow_le_pow_left₀ zero_le hF 2) _) hR) ?_
      calc _ ≤ S^2 * W * R := mul_le_mul' (mul_le_mul_right hY _) hR
        _ = _ := rfl

private theorem vb_nonneg (hb : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → ℝ)
    (hg : ∀ K, 0 ≤ g K) : 0 ≤ volumeBiasedReal L β g := by
  unfold volumeBiasedReal
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (hg _))
    (chiReal_pos (by simpa using hb)).le

private theorem lift_nonneg (f : Finset Site → ℝ) (hf : ∀ A, 0 ≤ f A) (K : Set Site) :
    0 ≤ finLift f K := by
  unfold finLift
  split_ifs
  · exact hf _
  · exact le_rfl

private theorem vb_lift_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ)
    (hf : ∀ A, 0 ≤ f A)
    (hfin : (∑' A : Shape, prob L β A * ENNReal.ofReal (f A.1)) ≠ ⊤) :
    ENNReal.ofReal (volumeBiasedReal L β (finLift f)) =
      ∑' A : Shape, prob L β A * ENNReal.ofReal (f A.1) := by
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (lift_nonneg f hf), Auxiliary1208.volume_sum hb]
  simp only [finLift_coe]
  exact ENNReal.ofReal_toReal hfin

private theorem enn_le_sq_add_one (x : ℝ≥0∞) : x ≤ x ^ 2 + 1 := by
  by_cases h : x ≤ 1
  · exact h.trans le_add_self
  · have h := not_le.mp h
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_right h.le x
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

private theorem enn_mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := mul_le_mul_left h y
      _ = y ^ 2 := (sq y).symm
      _ ≤ _ := le_add_self
  · calc x * y ≤ x * x := mul_le_mul_right h x
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

/-- The marked endpoint average, from the averaged conjunct and the crude row bound. -/
private theorem avg_marked (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (Fd : Finset Site → ℝ) (gm : Finset Site → Finset Site → ℝ) (c Cm : ℝ)
    (hFd0 : ∀ A, 0 ≤ Fd A)
    (hFd : ∀ A : Shape, Fd A.1 = (Auxiliary1294.row L β A).toReal)
    (hgm : ∀ A H : Shape, 0 ≤ gm A.1 H.1)
    (w : Shape → ℝ≥0∞) (hw : (∑' A : Shape, prob L β A * w A ^ 2) ≠ ⊤)
    (hbound : ∀ A H : Shape, ENNReal.ofReal (gm A.1 H.1 /
      (flowG L β ^ 2 * chiReal L β * A.1.card * H.1.card * zetaReal L β)) ≤
        ENNReal.ofReal c * w A)
    (hrow : (∑' A : Shape, prob L β A * Auxiliary1294.row L β A ^ 2) ≠ ⊤)
    (hconj : volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β (finLift fun H =>
      Fd A * Fd H * gm A H /
        (flowG L β ^ 2 * chiReal L β * A.card * H.card * zetaReal L β))) ≤ Cm * chiReal L β) :
    (∑' A : Shape, prob L β A * ∑' C : Shape, prob L β C *
      (Auxiliary1294.row L β A * Auxiliary1294.row L β C * ENNReal.ofReal (gm A.1 C.1 /
        (flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card * zetaReal L β)))) ≤
      ENNReal.ofReal (Cm * chiReal L β) := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  let D : Finset Site → Finset Site → ℝ := fun A H =>
    flowG L β ^ 2 * chiReal L β * A.card * H.card * zetaReal L β
  have hD0 (A H : Finset Site) : 0 ≤ D A H := by unfold D; positivity
  let f2 : Finset Site → Finset Site → ℝ := fun A H => Fd A * Fd H * gm A H / D A H
  have hf2 (A H : Finset Site) : 0 ≤ f2 A H := by
    by_cases hA : A.Nonempty
    · by_cases hH : H.Nonempty
      · exact div_nonneg (mul_nonneg (mul_nonneg (hFd0 _) (hFd0 _)) (hgm ⟨A, hA⟩ ⟨H, hH⟩)) (hD0 _ _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hH
        simp [f2, D, hH]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      simp [f2, D, hA]
  have hrowfin (A : Shape) (h0 : prob L β A ≠ 0) : Auxiliary1294.row L β A ≠ ⊤ := by
    intro ht
    refine hrow (top_le_iff.mp ?_)
    calc (⊤ : ℝ≥0∞) = prob L β A * Auxiliary1294.row L β A ^ 2 := by
          rw [ht]; simp [ENNReal.mul_top h0]
      _ ≤ _ := le_tsum (fun A : Shape => prob L β A * Auxiliary1294.row L β A ^ 2) A
  have hwfin (A : Shape) (h0 : prob L β A ≠ 0) : w A ≠ ⊤ := by
    intro ht
    refine hw (top_le_iff.mp ?_)
    calc (⊤ : ℝ≥0∞) = prob L β A * w A ^ 2 := by
          rw [ht]; simp [ENNReal.mul_top h0]
      _ ≤ _ := le_tsum (fun A : Shape => prob L β A * w A ^ 2) A
  have hFle (A : Shape) : ENNReal.ofReal (Fd A.1) ≤ Auxiliary1294.row L β A := by
    rw [hFd]; exact ENNReal.ofReal_toReal_le
  have hFeq (A : Shape) (h0 : prob L β A ≠ 0) :
      ENNReal.ofReal (Fd A.1) = Auxiliary1294.row L β A := by
    rw [hFd]; exact ENNReal.ofReal_toReal (hrowfin A h0)
  have hof (A C : Shape) : ENNReal.ofReal (f2 A.1 C.1) = ENNReal.ofReal (Fd A.1) *
      ENNReal.ofReal (Fd C.1) * ENNReal.ofReal (gm A.1 C.1 / D A.1 C.1) := by
    simp only [f2]
    rw [mul_div_assoc, ENNReal.ofReal_mul (mul_nonneg (hFd0 _) (hFd0 _)),
      ENNReal.ofReal_mul (hFd0 _)]
  let T : ℝ≥0∞ := (∑' A : Shape, prob L β A * Auxiliary1294.row L β A ^ 2) + 1
  have hT : T ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hrow, ENNReal.one_ne_top⟩
  have hsumF : (∑' C : Shape, prob L β C * ENNReal.ofReal (Fd C.1)) ≤ T := by
    calc _ ≤ ∑' C : Shape, prob L β C * (Auxiliary1294.row L β C ^ 2 + 1) :=
          tsum_le_tsum fun C =>
            mul_le_mul_right ((hFle C).trans (enn_le_sq_add_one _)) _
      _ = _ := by
        simp only [mul_add, mul_one]
        rw [tsum_add, Auxiliary1208.prob_total hb]
  have hS (A : Shape) : (∑' C : Shape, prob L β C * ENNReal.ofReal (f2 A.1 C.1)) ≤
      ENNReal.ofReal (Fd A.1) * ENNReal.ofReal c * w A * T := by
    calc _ ≤ ∑' C : Shape, (ENNReal.ofReal (Fd A.1) * ENNReal.ofReal c * w A) *
            (prob L β C * ENNReal.ofReal (Fd C.1)) := by
          refine tsum_le_tsum fun C => ?_
          rw [hof]
          calc prob L β C * (ENNReal.ofReal (Fd A.1) * ENNReal.ofReal (Fd C.1) *
                ENNReal.ofReal (gm A.1 C.1 / D A.1 C.1)) =
              ENNReal.ofReal (Fd A.1) * (prob L β C * ENNReal.ofReal (Fd C.1)) *
                ENNReal.ofReal (gm A.1 C.1 / D A.1 C.1) := by ring
            _ ≤ ENNReal.ofReal (Fd A.1) * (prob L β C * ENNReal.ofReal (Fd C.1)) *
                (ENNReal.ofReal c * w A) := mul_le_mul_right (hbound A C) _
            _ = _ := by ring
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hsumF _
  set g : Finset Site → ℝ := fun A => volumeBiasedReal L β (finLift fun H => f2 A H) with hg
  have hg0 (A : Finset Site) : 0 ≤ g A := vb_nonneg hb _ (lift_nonneg _ (hf2 A))
  have hginner (A : Shape) (h0 : prob L β A ≠ 0) :
      ENNReal.ofReal (g A.1) = ∑' C : Shape, prob L β C * ENNReal.ofReal (f2 A.1 C.1) := by
    refine vb_lift_eq hb (f2 A.1) (hf2 A.1) (ne_top_of_le_ne_top ?_ (hS A))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (hwfin A h0)) hT
  have hpt (A : Shape) : prob L β A * ENNReal.ofReal (g A.1) =
      prob L β A * ∑' C : Shape, prob L β C * ENNReal.ofReal (f2 A.1 C.1) := by
    by_cases h0 : prob L β A = 0
    · simp [h0]
    · rw [hginner A h0]
  have hfin : (∑' A : Shape, prob L β A * ENNReal.ofReal (g A.1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T * ENNReal.ofReal c *
      ((∑' A : Shape, prob L β A * Auxiliary1294.row L β A ^ 2) + ∑' A : Shape, prob L β A * w A ^ 2)) ?_ ?_
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hrow, hw⟩)
    · calc _ ≤ ∑' A : Shape, T * ENNReal.ofReal c *
            (prob L β A * (Auxiliary1294.row L β A ^ 2 + w A ^ 2)) := by
            refine tsum_le_tsum fun A => ?_
            rw [hpt A]
            by_cases h0 : prob L β A = 0
            · simp [h0]
            calc prob L β A * ∑' C : Shape, prob L β C * ENNReal.ofReal (f2 A.1 C.1) ≤
                prob L β A * (ENNReal.ofReal (Fd A.1) * ENNReal.ofReal c * w A * T) :=
                  mul_le_mul_right (hS A) _
              _ = T * ENNReal.ofReal c * (prob L β A * (ENNReal.ofReal (Fd A.1) * w A)) := by ring
              _ ≤ _ := by
                refine mul_le_mul_right (mul_le_mul_right ?_ _) _
                refine (enn_mul_le_sq_add_sq _ _).trans (add_le_add_left ?_ _)
                exact pow_le_pow_left' (hFle A) 2
        _ = _ := by
            rw [ENNReal.tsum_mul_left]
            simp only [mul_add, tsum_add]
  have hout := vb_lift_eq hb g hg0 hfin
  calc (∑' A : Shape, prob L β A * ∑' C : Shape, prob L β C *
        (Auxiliary1294.row L β A * Auxiliary1294.row L β C * ENNReal.ofReal (gm A.1 C.1 /
          (flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card * zetaReal L β)))) =
      ∑' A : Shape, prob L β A * ENNReal.ofReal (g A.1) := by
        refine tsum_congr fun A => ?_
        rw [hpt A]
        by_cases h0 : prob L β A = 0
        · simp [h0]
        refine congrArg (prob L β A * ·) (tsum_congr fun C => ?_)
        by_cases hc : prob L β C = 0
        · simp [hc]
        rw [hof, hFeq A h0, hFeq C hc]
    _ = ENNReal.ofReal (volumeBiasedReal L β (finLift g)) := hout.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hconj

open Auxiliary1294 in
private theorem kr_le_Kpos (hb : (β : ℝ≥0∞) < criticalIntensity L) (b : Bool) (A C : Finset Pt) :
    kr L β (test b) A C ≤ ENNReal.ofReal (zetaReal L β ^ 2) * Auxiliary170.Kpos L β 2 (fun _ => 1) A C := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  unfold Auxiliary170.Kpos
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun E => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, normalizedVolume,
    mul_div_cancel₀ _ hz.ne', Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [← ENNReal.tsum_mul_left, Auxiliary170.J]
  refine tsum_le_tsum fun l => tsum_le_tsum fun r => ?_
  rw [mul_left_comm, ← lintegral_const_mul _ (Auxiliary170.measurable_offTest ..)]
  refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
  simp only [obs, Auxiliary170.offTest]
  split <;> simp [test_le]

open Auxiliary1294 in
/-- The crude row bound for the marked path count, from the squared-volume block bound. -/
private theorem marked_bound_alt (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (R : Shape → ℝ≥0∞)
    (hs : ∀ A C : Shape, Summable (fun z : Site =>
      (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (z +ᵥ C.1)).toReal / den L β A C))
    (hR : ∀ A C : Shape, ENNReal.ofReal (∑' z : Site,
      (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (z +ᵥ C.1)).toReal / den L β A C) ≤
        ENNReal.ofReal (flowG L β)⁻¹ * R A)
    (A H : Shape) :
    Summable (Auxiliary1294.trans L β true A.1 H.1) ∧
    ENNReal.ofReal ((∑' s, Auxiliary1294.trans L β true A.1 H.1 s) /
      (flowG L β ^ 2 * chiReal L β * A.1.card * H.1.card * zetaReal L β)) ≤
        ENNReal.ofReal (zetaReal L β * (flowG L β)⁻¹) * R A := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hd := den_pos hL hb A H
  have hn s : 0 ≤ Auxiliary1294.trans L β true A.1 H.1 s := by rw [Auxiliary1294.trans, kr_eq hL hb]; positivity
  have hle s : Auxiliary1294.trans L β true A.1 H.1 s ≤
      zetaReal L β ^ 2 * den L β A H *
        ((Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (s +ᵥ H.1)).toReal / den L β A H) := by
    rw [Auxiliary1294.trans, kr_eq hL hb]
    have h := kr_le_Kpos (L := L) (β := β) hb true A.1 (s +ᵥ H.1)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Auxiliary170.Kpos_finite hL hb 2 (fun _ => 1) (fun _ => le_rfl) _ _).ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
    refine h2.trans_eq ?_
    generalize den L β A H = d at hd ⊢
    field_simp
  have hsum : Summable (Auxiliary1294.trans L β true A.1 H.1) :=
    Summable.of_nonneg_of_le hn hle ((hs A H).mul_left _)
  refine ⟨hsum, ?_⟩
  have hg : (∑' s, Auxiliary1294.trans L β true A.1 H.1 s) ≤
      zetaReal L β ^ 2 * den L β A H *
        ∑' s : Site, (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (s +ᵥ H.1)).toReal / den L β A H := by
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hle ((hs A H).mul_left _)
  have hD : flowG L β ^ 2 * chiReal L β * A.1.card * H.1.card * zetaReal L β =
      den L β A H * zetaReal L β := rfl
  have hk0 : 0 ≤ ∑' s : Site, (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (s +ᵥ H.1)).toReal / den L β A H :=
    tsum_nonneg fun _ => by positivity
  rw [hD]
  calc _ ≤ ENNReal.ofReal (zetaReal L β * ∑' s : Site,
        (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (s +ᵥ H.1)).toReal / den L β A H) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        refine hg.trans_eq ?_
        ring
    _ = ENNReal.ofReal (zetaReal L β) * ENNReal.ofReal (∑' s : Site,
        (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (s +ᵥ H.1)).toReal / den L β A H) :=
        ENNReal.ofReal_mul hz.le
    _ ≤ ENNReal.ofReal (zetaReal L β) * (ENNReal.ofReal (flowG L β)⁻¹ * R A) :=
        mul_le_mul_right (hR A H) _
    _ = _ := by
        rw [ENNReal.ofReal_mul hz.le, mul_assoc]

open Auxiliary1294 in
private theorem term_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) (z : Site) :
    mFourier z 0 * markedContactKernel L β (fun _η E _x _y =>
      finLift (fun D : Finset Site => (normalizedVolume L β D : ℂ) ^ 2) E *
        (((1 : ℝ≥0) : ℝ≥0) : ℂ)) A.1 (z +ᵥ C.1) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ) =
    (((Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (z +ᵥ C.1)).toReal / den L β A C : ℝ) : ℂ) := by
  have h := Auxiliary170.Kpos_kernel hL hb 2 (fun _ => 1) (fun _ => le_rfl) A.1 (z +ᵥ C.1)
  rw [phase, one_mul]
  have h' : markedContactKernel L β (fun _η E _x _y =>
      finLift (fun D : Finset Site => (normalizedVolume L β D : ℂ) ^ 2) E *
        (((1 : ℝ≥0) : ℝ≥0) : ℂ)) A.1 (z +ᵥ C.1) =
      (((Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (z +ᵥ C.1)).toReal : ℝ) : ℂ) := h
  rw [h', Complex.ofReal_div]

open Auxiliary1294 in
private theorem marked_of_HS (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (R : Shape → ℝ≥0∞)
    (hsum : ∀ A C : Shape, Summable (fun z : Site =>
      mFourier z 0 * markedContactKernel L β (fun _η E _x _y =>
        finLift (fun D : Finset Site => (normalizedVolume L β D : ℂ) ^ 2) E *
          (((1 : ℝ≥0) : ℝ≥0) : ℂ)) A.1 (z +ᵥ C.1) /
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)))
    (hnorm : ∀ A C : Shape, ‖∑' z : Site,
      mFourier z 0 * markedContactKernel L β (fun _η E _x _y =>
        finLift (fun D : Finset Site => (normalizedVolume L β D : ℂ) ^ 2) E *
          (((1 : ℝ≥0) : ℝ≥0) : ℂ)) A.1 (z +ᵥ C.1) /
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)‖ₑ ≤
        ENNReal.ofReal (flowG L β)⁻¹ * R A)
    (A H : Shape) :
    Summable (Auxiliary1294.trans L β true A.1 H.1) ∧
    ENNReal.ofReal ((∑' s, Auxiliary1294.trans L β true A.1 H.1 s) /
      (flowG L β ^ 2 * chiReal L β * A.1.card * H.1.card * zetaReal L β)) ≤
        ENNReal.ofReal (zetaReal L β * (flowG L β)⁻¹) * R A := by
  have hs : ∀ A C : Shape, Summable (fun z : Site =>
      (Auxiliary170.Kpos L β 2 (fun _ => 1) A.1 (z +ᵥ C.1)).toReal / den L β A C) := by
    intro A C
    have := hsum A C
    simp only [term_eq hL hb A C] at this
    exact Complex.summable_ofReal.mp this
  refine marked_bound_alt hL hb R hs (fun A C => ?_) A H
  have h := hnorm A C
  simp only [term_eq hL hb A C] at h
  rw [← Complex.ofReal_tsum, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg fun _ => div_nonneg ENNReal.toReal_nonneg (den_pos hL hb A C).le)] at h
  exact h

private theorem first_fin (hb : (β : ℝ≥0∞) < criticalIntensity L) (G C₀ : ℝ) (hG : 0 < G)
    (S : ℝ≥0∞)
    (h : ENNReal.ofReal (G ^ (-(2 : ℤ))) *
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (2 * 0))) * S ≤
      ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ)))) : S ≠ ⊤ := by
  intro hS
  have h1 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (2 * 0))) = 1 := by
    simpa only [mul_zero, pow_zero, ENNReal.ofReal_one] using Auxiliary265.volumeBiased_one hb
  rw [h1, mul_one, hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zpow_pos hG _)).ne'] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

open Auxiliary1294 in
private theorem scale_avg (P V : ℝ≥0∞) (Y0 : Shape → Shape → ℝ≥0∞)
    (h : (∑' A : Shape, Auxiliary1034.prob L β A * ∑' C : Shape, Auxiliary1034.prob L β C *
      (row L β A * row L β C * Y0 A C)) ≤ V) :
    (∑' A : Shape, Auxiliary1034.prob L β A * ∑' C : Shape, Auxiliary1034.prob L β C *
      (row L β A * row L β C * (P * Y0 A C))) ≤ P * V := by
  have e : (∑' A : Shape, Auxiliary1034.prob L β A * ∑' C : Shape, Auxiliary1034.prob L β C *
      (row L β A * row L β C * (P * Y0 A C))) =
      P * ∑' A : Shape, Auxiliary1034.prob L β A * ∑' C : Shape, Auxiliary1034.prob L β C *
        (row L β A * row L β C * Y0 A C) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    have e2 : (∑' C : Shape, Auxiliary1034.prob L β C * (row L β A * row L β C * (P * Y0 A C))) =
        P * ∑' C : Shape, Auxiliary1034.prob L β C * (row L β A * row L β C * Y0 A C) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun C => by ring
    rw [e2]
    ring
  rw [e]
  exact mul_le_mul_right h _

private theorem combine_alt (P Sx Rr : ℝ≥0∞) (χ Cm : ℝ) (hCm : 0 ≤ Cm) :
    (P * ENNReal.ofReal χ) * Sx ^ 2 * (Rr + 200) ^ 2 * Rr +
      Sx ^ 2 * (P * ENNReal.ofReal (Cm * χ)) * Rr ≤
    ENNReal.ofReal (1 + Cm) *
      ((P * ENNReal.ofReal χ) * Sx ^ 2 * (Rr + 200) ^ 2 * Rr) := by
  have h0 : (1 : ℝ≥0∞) ≤ Rr + 200 := le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 200) le_add_self
  have h1 : (1 : ℝ≥0∞) ≤ (Rr + 200) ^ 2 := one_le_pow₀ h0
  have h2 : Sx ^ 2 * (P * ENNReal.ofReal (Cm * χ)) * Rr =
      ENNReal.ofReal Cm * ((P * ENNReal.ofReal χ) * Sx ^ 2 * 1 * Rr) := by
    rw [ENNReal.ofReal_mul hCm]
    ring
  rw [h2, ENNReal.ofReal_add zero_le_one hCm, ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  exact mul_le_mul_left (mul_le_mul_right h1 _) _

end AlternatingCycleSeparatedPathIntersection
end Auxiliary2976
end Z6
end
