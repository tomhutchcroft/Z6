module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingOpenPathMassUpperAux
public import Z6.Proofs.AlternatingVolumeBlockEndpointFormAux
import all Z6.Proofs.AlternatingVolumeBlockEndpointFormAux
import all Z6.Proofs.AlternatingMiddlePathVertexEstimatesAux
import Z6.Assembly.MarkedAttachmentMeans
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import Z6.Assembly.MomentGenerator
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Middle path vertices on the history window

The proof on the stopped history bounds the mean of the second attachment rate by one, using the
sign of `vRate` on the stopped history. On the history window only `|vRate| ≤ C₀ j` is available, so
the squared excess of the second rate, the envelope of the averaged bound and the row excess are
bounded with a mean at most `1 + t`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2702

open Auxiliary1208 (Site Shape prob)

section Excess
open Auxiliary2985.AlternatingOpenPathMassUpper Auxiliary2989.AlternatingVolumeBlockEndpointForm

variable {L : ℕ} {β : ℝ≥0}

/-- The squared excess of the second attachment rate above one, when its mean is at most
`1 + t`. -/
theorem excess_h (h : Valid L β) {t : ℝ} (ht : 0 ≤ t)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 + t) :
    avg L β (fun A => (D L β 1 A - 1) ^ 2) ≤ 2 * eta2 L β + 2 * ENNReal.ofReal (t ^ 2) := by
  set m := volumeBiasedReal L β (finLift (attachRate L β 2)) with hmdef
  have key (A : Finset Site) : (D L β 1 A - 1) ^ 2 ≤
      2 * ENNReal.ofReal ((attachRate L β 2 A - m) ^ 2) + 2 * ENNReal.ofReal (t ^ 2) := by
    have h1 : D L β 1 A - 1 ≤ ENNReal.ofReal (|attachRate L β 2 A - m| + t) := by
      apply tsub_le_iff_right.mpr
      rw [D, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hm, le_abs_self (attachRate L β 2 A - m)]
    refine (pow_le_pow_left' h1 2).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_abs (attachRate L β 2 A - m), sq_nonneg (|attachRate L β 2 A - m| - t)]
  refine (amono (g := (2 : ℝ≥0∞) • (fun A => ENNReal.ofReal ((attachRate L β 2 A - m) ^ 2)) +
    (2 * ENNReal.ofReal (t ^ 2)) • (1 : Finset Site → ℝ≥0∞)) ?_).trans ?_
  · intro A
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    exact key A
  · rw [aadd, ascale, ascale, mass h, mul_one]
    refine add_le_add_left (le_of_eq (congrArg (fun x => 2 * x) ?_)) _
    unfold eta2 centredD2
    rw [vb h]
    simp only [finLift_coe, hmdef]

/-- `row_excess` with the second-rate hypotheses replaced by the squared excess bound. -/
theorem row_excess_h (h : Valid L β) {s R C : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ⊤)
    (hR : invG L β * s ≤ R)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hη₁ : eta1 L β ≤ s ^ 2)
    (he₂ : avg L β (fun A => (D L β 1 A - 1) ^ 2) ≤ s ^ 2)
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

end Excess

section Envelope
open Auxiliary2983.AlternatingMiddlePathVertexEstimates

variable {L : ℕ} {β : ℝ≥0}

theorem product_le_h (f d m : ℝ) (hf : 0 ≤ f) (hm : m ≤ 2) :
    ENNReal.ofReal (f*d) ≤ ENNReal.ofReal (f^2) + ENNReal.ofReal ((d-m)^2) + 2 := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_add (by positivity) zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [sq_nonneg (f-(d-m)), sq_nonneg (f-2), sq_nonneg (d-m),
      mul_le_mul_of_nonneg_left hm hf])

/-- The envelope of the plain averaged bound with second mean at most two. -/
theorem envelope_h (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 2)
    (hη : eta1 L β + eta2 L β ≤ 1)
    (F : Finset Site → ℝ) (hF : ∀ A, 0 ≤ F A)
    {C : ℝ} (hC : 0 < C)
    (hr : (∑' A : Shape, prob L β A * ENNReal.ofReal (F A.1 ^ 2)) ≤ ENNReal.ofReal C) :
    ∃ w : Shape → ℝ≥0∞, (∑' A, prob L β A * w A) ≤ ENNReal.ofReal ((C+1)+2) ∧
      ∀ A : Shape, ENNReal.ofReal (F A.1 * attachRate L β 1 A.1) ≤ w A ∧
        ENNReal.ofReal (F A.1 * attachRate L β 2 A.1) ≤ w A ∧ ENNReal.ofReal (F A.1) ≤ w A := by
  let e (j : ℕ) (A : Shape) := ENNReal.ofReal
    ((attachRate L β j A.1 - volumeBiasedReal L β (finLift (attachRate L β j))) ^ 2)
  refine ⟨fun A => ENNReal.ofReal (F A.1 ^ 2) + (e 1 A + e 2 A) + 2, ?_, fun A => ⟨?_, ?_, ?_⟩⟩
  · unfold eta1 eta2 centredD2 at hη
    rw [Auxiliary1208.volume_sum hβ, Auxiliary1208.volume_sum hβ] at hη
    simp only [finLift_coe] at hη
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, Auxiliary1208.prob_total hβ, one_mul]
    refine (add_le_add_left (add_le_add hr hη) 2).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_add hC.le (by norm_num)]
    norm_num
  · exact (product_le_h _ _ _ (hF _) (h₁.le.trans (by norm_num))).trans
      (add_le_add_left (add_le_add_right (le_add_right le_rfl) _) _)
  · exact (product_le_h _ _ _ (hF _) h₂).trans
      (add_le_add_left (add_le_add_right (le_add_left le_rfl) _) _)
  · have hf : F A.1 ≤ F A.1 ^ 2 + 2 := by nlinarith [sq_nonneg (F A.1 - 1)]
    refine (ENNReal.ofReal_le_ofReal hf).trans ?_
    rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_two, ENNReal.ofReal_ofNat]
    exact add_le_add_left (le_add_right le_rfl) 2

end Envelope

section Copy
open Auxiliary77 (shift kernel)

variable {L : ℕ} {β : ℝ≥0}

private theorem marked_one_eq_contact (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    markedContactKernel L β (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L β A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one, Auxiliary77.contact, ENNReal.tsum_toReal_eq]
  · congr 1
    apply tsum_congr
    intro u
    rw [ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun v => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..),
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]
    · intro v
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((prob_le_one : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1).trans_lt ENNReal.one_lt_top).ne)
        ENNReal.ofReal_ne_top
  · intro u
    have hsum : (∑' v, ENNReal.ofReal (attachWeight L C.1 v)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary257.attachWeight_nonneg L C.1)
        (Auxiliary257.summable_attachWeight L C.1)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
      attachWeight L A.1 u)) hsum) ?_
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro v
    have hp : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1 := prob_le_one
    simpa only [mul_one] using mul_le_mul_left (mul_le_mul_right hp _) _

private theorem vb_upper (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ) :
    ENNReal.ofReal (volumeBiasedReal L β f) ≤
      ∑' A : Shape, prob L β A * ENNReal.ofReal (f A.val) := by
  rw [← Auxiliary1208.volume_sum hβ (fun K => ENNReal.ofReal (f K)), volumeBiasedReal,
    ENNReal.ofReal_div_of_pos (chiReal_pos (by simpa using hβ)), chiReal_coe,
    ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, volumeBiased]
  apply ENNReal.div_le_div_right
  by_cases hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      f (cluster ω 0)) (percolationMeasure L β)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    refine (ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    refine lintegral_mono fun ω => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  · simp [integral_undef hi]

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

private theorem row_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : ℕ → Shape → Shape → ℂ)
    (hp : P 0 = kernel L β 0)
    (hs : ∀ j A C, HasSum (fun S : Shape =>
      ((prob L β S).toReal : ℂ) * P j A S * kernel L β 0 S C) (P (j+1) A C))
    (f : Finset Site → Finset Site → ℂ)
    (hf : ∀ A C : Shape, f A.1 C.1 = kernel L β 0 A C) (A : Shape) :
    ENNReal.ofReal (Real.sqrt (volumeBiasedReal L β fun D =>
      ‖((markedBlock L β (fun _ _ _ _ => 1))^[47]) (finLift (f A.1)) D‖ ^ 2) ^ 2) ≤
      ((∑' S, prob L β S * ‖P 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
  have ht (j : ℕ) (S : Shape) (z : Site) : P j A (shift S z) = P j A S := by
    cases j with
    | zero => rw [hp, ker_shift]
    | succ j =>
      rw [← (hs j A _).tsum_eq, ← (hs j A S).tsum_eq]
      simp only [ker_shift]
  let B := markedBlock L β (fun _ _ _ _ => 1)
  have hi (j : ℕ) (S : Shape) : (B^[j]) (finLift (f A.1)) S.1 = P j A S := by
    induction j generalizing S with
    | zero => rw [hp, Function.iterate_zero_apply, finLift_coe, hf]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← (hs j A S).tsum_eq]
      exact step hβ _ _ ih (ht j) S (hs j A S).summable
  rw [Real.sq_sqrt (by
    unfold volumeBiasedReal
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (chiReal_pos (by simpa using hβ)).le), ← ENNReal.rpow_mul_natCast]
  norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]
  refine (vb_upper hβ _).trans_eq (tsum_congr fun S => ?_)
  rw [show ((markedBlock L β (fun _ _ _ _ => 1))^[47]) (finLift (f A.1)) S.1 =
      P 47 A S from hi 47 S, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem block_zero (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (∑' z : Site, mFourier z 0 * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C.1) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)) = kernel L β 0 A C := by
  rw [tsum_div_const, div_eq_inv_mul]
  simp only [kernel, vshift, marked_one_eq_contact]

private theorem rate_nn (hG : 0 < flowG L β) (j : ℕ) (A : Finset Site) :
    0 ≤ attachRate L β j A := by unfold attachRate; positivity

private theorem vb_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → ℝ)
    (hg0 : ∀ K, 0 ≤ g K) (hginf : ∀ K : Set Site, ¬ K.Finite → g K = 0)
    (hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * g (cluster ω 0))
      (percolationMeasure L β)) :
    ENNReal.ofReal (volumeBiasedReal L β g) =
      ∑' A : Shape, prob L β A * ENNReal.ofReal (g A.val) := by
  rw [← Auxiliary1208.volume_sum hβ (fun K => ENNReal.ofReal (g K)), volumeBiasedReal,
    ENNReal.ofReal_div_of_pos (chiReal_pos (by simpa using hβ)), chiReal_coe,
    ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, volumeBiased]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => mul_nonneg ENNReal.toReal_nonneg (hg0 _))]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  by_cases h : (cluster ω 0).Finite
  · rw [ENNReal.ofReal_toReal]
    rw [Set.Finite.encard_eq_coe_toFinset_card h]
    exact ENNReal.natCast_ne_top _
  · rw [hginf _ h]; simp

private theorem finLift_nonneg {F : Finset Site → ℝ} (hF : ∀ A, 0 ≤ F A) (K : Set Site) :
    0 ≤ finLift F K := by
  unfold finLift
  split
  · exact hF _
  · exact le_rfl

private theorem finLift_inf {F : Finset Site → ℝ} (K : Set Site) (hK : ¬ K.Finite) :
    finLift F K = 0 := by
  simp [finLift, hK]

private theorem double_bound (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {C χ : ℝ} (hC : 0 < C) (_hx : 0 < χ)
    (w : Shape → ℝ≥0∞) (hw : (∑' A, prob L β A * w A) ≤ ENNReal.ofReal (C+2)) :
    (∑' A, prob L β A * ∑' H, prob L β H *
      (ENNReal.ofReal χ * (w A * w H + w A * w H))) ≤ ENNReal.ofReal (2 * (C+2)^2 * χ) := by
  have he (a b c x : ℝ≥0∞) : a * (x * (b * c + b * c)) = 2 * x * b * (a*c) := by ring
  simp only [he, ENNReal.tsum_mul_left]
  have hh (p a b c : ℝ≥0∞) : p * (a * b * c) = a * (p*b) * c := by ring
  simp only [hh (prob L β _) (2 * ENNReal.ofReal χ)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  exact (mul_le_mul' (mul_le_mul_right hw _) hw).trans_eq (by ring)

private theorem average2 (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {C χ : ℝ} (hC : 0 < C) (hx : 0 < χ)
    (w : Shape → ℝ≥0∞) (hw : (∑' A, prob L β A * w A) ≤ ENNReal.ofReal (C+2))
    (f s : Finset Site → Finset Site → ℝ)
    (hf : ∀ A H : Shape, ENNReal.ofReal (f A.1 H.1) ≤
      ENNReal.ofReal χ * (w A * w H + w A * w H) +
        ENNReal.ofReal χ * ENNReal.ofReal (s A.1 H.1)) :
    ENNReal.ofReal (volumeBiasedReal L β (finLift fun A =>
        volumeBiasedReal L β (finLift (f A)))) ≤
      ENNReal.ofReal (2 * (C+2)^2 * χ) + ENNReal.ofReal χ *
        ∑' A : Shape, prob L β A * ∑' H : Shape, prob L β H * ENNReal.ofReal (s A.1 H.1) := by
  refine (vb_upper hβ _).trans ?_
  simp only [finLift_coe]
  refine le_trans (b := ∑' A, prob L β A * ∑' H, prob L β H *
    (ENNReal.ofReal χ * (w A * w H + w A * w H) +
        ENNReal.ofReal χ * ENNReal.ofReal (s A.1 H.1))) ?_ ?_
  · refine tsum_le_tsum fun A => mul_le_mul_right ((vb_upper hβ _).trans ?_) _
    simp only [finLift_coe]
    exact tsum_le_tsum fun H => mul_le_mul_right (hf A H) _
  · have hsplit (X Y : Shape → Shape → ℝ≥0∞) :
        (∑' A, prob L β A * ∑' H, prob L β H * (X A H + Y A H)) =
          (∑' A, prob L β A * ∑' H, prob L β H * X A H) +
            ∑' A, prob L β A * ∑' H, prob L β H * Y A H := by
      rw [← tsum_add]
      refine tsum_congr fun A => ?_
      rw [← mul_add, ← tsum_add]
      exact congrArg _ (tsum_congr fun H => mul_add _ _ _)
    rw [hsplit]
    refine add_le_add (double_bound hβ hC hx w hw) (le_of_eq ?_)
    have h1 (A : Shape) : (∑' H : Shape, prob L β H *
        (ENNReal.ofReal χ * ENNReal.ofReal (s A.1 H.1))) =
        ENNReal.ofReal χ * ∑' H : Shape, prob L β H * ENNReal.ofReal (s A.1 H.1) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun H => by ring
    simp_rw [h1]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun A => by ring

private theorem norm_est2 {x g a b t u v r s d e : ℝ} {w w' : ℝ≥0∞}
    (hx : 0 < x) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 ≤ s)
    (hw : ENNReal.ofReal (u*d) ≤ w) (hz : ENNReal.ofReal (v*e) ≤ w')
    (hr : r ≤ (g*x)^2 * a * b * t * d * e + x * s) :
    ENNReal.ofReal (u*v*r / (g^2*x*a*b*t)) ≤
      ENNReal.ofReal x * (w * w' + w * w') +
        ENNReal.ofReal x * ENNReal.ofReal (u*v*s / (g^2*x*a*b*t)) := by
  have h : u*v*r / (g^2*x*a*b*t) ≤ x * ((u*d)*(v*e)) + x * (u*v*s / (g^2*x*a*b*t)) := by
    rw [div_le_iff₀ (by positivity)]
    calc u*v*r ≤ u*v*((g*x)^2 * a * b * t * d * e + x * s) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hu hv)
      _ = _ := by field_simp
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx.le,
    ENNReal.ofReal_mul hx.le]
  refine add_le_add (mul_le_mul_right ?_ _) le_rfl
  rw [ENNReal.ofReal_mul (mul_nonneg hu hd)]
  exact (mul_le_mul' hw hz).trans (le_add_right le_rfl)

end Copy

section Middle
open Auxiliary2985.AlternatingOpenPathMassUpper (Valid U invG avg D)
open Auxiliary2989.AlternatingVolumeBlockEndpointForm
open Auxiliary2983.AlternatingMiddlePathVertexEstimates (pointwise_estimates vol_kernel_eq volCount)
open Auxiliary77 (shift kernel)

/-- The averaged marked middle estimate (insertMark = true of cyc:intersection#path-vertex-bk)
at one point of the history window, from the run rows at that point, the fifth normalized
volume moment, and the history bounds on `vRate` and the variances. -/
theorem middle_avg_h {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) {c C Cn Cm e : ℝ} (hc : 0 < c) (hC : 0 < C) (hCm : 0 < Cm) (he0 : 0 < e)
    (he1 : e ≤ 1) (hG : c ≤ flowG L β) (hv : |vRate L β| ≤ e)
    (hη₁ : eta1 L β ≤ ENNReal.ofReal e) (hη₂ : eta2 L β ≤ ENNReal.ofReal e)
    (hη : eta1 L β + eta2 L β ≤ 1)
    (hz : (volumeMoment L β 5).toReal / (chiReal L β * zetaReal L β ^ 4) ≤ Cm)
    (hr :
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (jp : ℕ) => (append θ)^[jp] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ jp A C, Summable (productTerm θ (power θ jp) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C') :
    let G := flowG L β
    let χ := chiReal L β
    let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
      ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
    let marked : ContactMultiplier := fun η A b _ =>
      (((∑' v : A, ∑' u : A, if onPath η b v u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
    let translated := fun (f : ContactMultiplier) (A H : Finset (Fin 6 → ℤ))
        (z : Fin 6 → ℤ) => (markedContactKernel L β f A (z +ᵥ H)).re
    let gamma := fun f A H => ∑' z, translated f A H z
    let kernel := fun (A B : Finset (Fin 6 → ℤ)) =>
      gamma (fun _ _ _ _ => 1) A B /
        (G ^ 2 * χ * A.card * B.card)
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let F := fun (A : Finset (Fin 6 → ℤ)) =>
      Real.sqrt (volumeBiasedReal L β fun D =>
        ‖(B^[47]) (finLift fun C => (kernel A C : ℂ)) D‖ ^ 2)
    volumeBiasedReal L β (finLift fun A =>
      volumeBiasedReal L β (finLift fun H =>
        F A * F H * gamma marked A H /
          (G ^ 2 * χ * A.card * H.card * zetaReal L β))) ≤
      (2 * (C + 1 + 2) ^ 2 + (4 * C + 2 * (4 * (2 * c⁻¹) * (18 + Cm + 4 * (2 * c⁻¹) ^ 2) +
        4 * (2 * c⁻¹) ^ 2 + C ^ 2))) * χ := by
  intro G χ onPath marked translated gamma ker B F
  let vol : ContactMultiplier := fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)
  have valid : Valid L β := ⟨hL, hβ⟩
  have h₁ := (moment_generator hL hβ).2.1
  have hG0 : 0 < flowG L β := Auxiliary49.flowG_pos_of_mean_one hβ h₁
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal (by simpa using hβ))
  extract_lets Sh p den term block prod app power F' at hr
  have h0 : block 0 = Auxiliary77.kernel L β 0 := funext fun A => funext fun S => block_zero L β A S
  have hsum (j : ℕ) (A S : Auxiliary1208.Shape) : HasSum (fun R : Auxiliary1208.Shape =>
      ((Auxiliary1208.prob L β R).toReal : ℂ) * power 0 j A R * Auxiliary77.kernel L β 0 R S)
      (power 0 (j+1) A S) := by
    rw [← h0]
    unfold power
    rw [Function.iterate_succ_apply']
    exact (hr.2.1 0 j A S).hasSum
  have hrow (A : Auxiliary1208.Shape) : ENNReal.ofReal (F A.1 ^ 2) ≤ F' A ^ 2 :=
    row_bound hβ (power 0) h0 hsum (fun A S => (ker A S : ℂ)) (ker_real L β) A
  have hF2 : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A * ENNReal.ofReal (F A.1 ^ 2)) ≤
      ENNReal.ofReal C :=
    (tsum_le_tsum fun A => mul_le_mul_right (hrow A) _).trans hr.2.2.1
  have hF (A : Finset (Fin 6 → ℤ)) : 0 ≤ F A := Real.sqrt_nonneg _
  have hFb (A : Auxiliary1208.Shape) : F A.1 ≤ C / G ^ 2 := by
    have hq : 0 ≤ C / G ^ 2 := by positivity
    have hh := (hrow A).trans (pow_le_pow_left' (hr.2.2.2.1 A) 2)
    rw [← ENNReal.ofReal_pow hq] at hh
    exact (pow_le_pow_iff_left₀ (hF _) hq two_ne_zero).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh)
  have hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 + e / 3 := by
    rw [(marked_attachment_means hL hβ).2.1]
    linarith only [le_abs_self (vRate L β), hv]
  have h₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 2 := by
    linarith only [hmean₂, he1]
  obtain ⟨w, hw, he⟩ := envelope_h hβ h₁ h₂ hη F hF hC hF2
  -- the volume-marked endpoint form, as in `endpoint_bridge`
  let R := 2 * c⁻¹
  let E := 18 + Cm + 4 * R ^ 2
  let C₂ := 4 * C + 2 * (4 * R * E + 4 * R ^ 2 + C ^ 2)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hz' := volume_fourth valid hz
  let s := ENNReal.ofReal (Real.sqrt (3 * e))
  have hs2 : s ^ 2 = ENNReal.ofReal (3 * e) := by
    dsimp only [s]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  let r := ENNReal.ofReal R
  let g := invG L β
  have hgr : g * s ≤ r := by
    dsimp only [g, invG, s, r]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hG0.le)]
    apply ENNReal.ofReal_le_ofReal
    have h3 : Real.sqrt (3 * e) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (flowG L β)⁻¹ * Real.sqrt (3 * e) ≤ c⁻¹ * 2 :=
          mul_le_mul (inv_anti₀ hc hG) h3 (Real.sqrt_nonneg _) (inv_nonneg.mpr hc.le)
      _ = R := by dsimp only [R]; ring
  have hη1' : eta1 L β ≤ s ^ 2 := by
    rw [hs2]; exact hη₁.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hex : avg L β (fun A => (D L β 1 A - 1) ^ 2) ≤ s ^ 2 := by
    refine (excess_h valid (t := e / 3) (by positivity) hmean₂).trans ?_
    rw [hs2]
    calc 2 * eta2 L β + 2 * ENNReal.ofReal ((e / 3) ^ 2) ≤
          2 * ENNReal.ofReal e + 2 * ENNReal.ofReal ((e / 3) ^ 2) := by gcongr
      _ = ENNReal.ofReal (2 * e + 2 * (e / 3) ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (3 * e) := ENNReal.ofReal_le_ofReal (by nlinarith)
  obtain ⟨u, hcap, hrowMass, hexcess, he₂⟩ := row_excess_h valid
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by linarith))).ne' ENNReal.ofReal_ne_top hgr
    h₁ hη1' hex hz'
  have hform := endpoint_form (Auxiliary1208.prob L β) (fun A => ENNReal.ofReal (F A.1)) _
    u (fun A H => U L β 1 A.1 H.1) g (ENNReal.ofReal C)
    (s * (18 + ENNReal.ofReal Cm + 4 * r ^ 2)) (s ^ 2) (Auxiliary1208.prob_total hβ)
    (fun A H => symmetric L β A.1 H.1) hcap hrowMass hexcess he₂
    (by simp_rw [← ENNReal.ofReal_pow (hF _)]; exact hF2)
  have hform' : (∑' A : Auxiliary1208.Shape, ∑' H : Auxiliary1208.Shape,
      Auxiliary1208.prob L β A * Auxiliary1208.prob L β H *
      (ENNReal.ofReal (F A.1) * ENNReal.ofReal (F H.1) * U L β 1 A.1 H.1)) ≤
        ENNReal.ofReal C₂ := by
    refine hform.trans ?_
    let em := (18 + ENNReal.ofReal Cm + 4 * r ^ 2)
    change 4 * ENNReal.ofReal C + 2 * (4 * g * (s * em) + 4 * g ^ 2 * s ^ 2 +
      ENNReal.ofReal C ^ 2) ≤ _
    rw [show 4 * g * (s * em) + 4 * g ^ 2 * s ^ 2 =
      4 * (g * s) * em + 4 * (g * s) ^ 2 by ring]
    have he' : em = ENNReal.ofReal E := by
      unfold em E r
      simp only [ENNReal.ofReal_add (by positivity : 0 ≤ (18 : ℝ) + Cm)
        (by positivity : 0 ≤ (4 : ℝ) * R ^ 2),
        ENNReal.ofReal_add (by norm_num : 0 ≤ (18 : ℝ)) hCm.le,
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
        ENNReal.ofReal_pow hR, ENNReal.ofReal_ofNat]
    calc
      _ ≤ 4 * ENNReal.ofReal C + 2 * (4 * r * em + 4 * r ^ 2 + ENNReal.ofReal C ^ 2) := by
        gcongr
      _ = ENNReal.ofReal C₂ := by
        rw [he']
        unfold C₂ r
        simp only [ENNReal.ofReal_add (by positivity : 0 ≤ 4 * C)
          (by positivity : 0 ≤ 2 * (4 * R * E + 4 * R ^ 2 + C ^ 2)),
          ENNReal.ofReal_add (by positivity : 0 ≤ 4 * R * E + 4 * R ^ 2) (sq_nonneg C),
          ENNReal.ofReal_add (by positivity : 0 ≤ 4 * R * E) (by positivity : 0 ≤ 4 * R ^ 2),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * R),
          ENNReal.ofReal_pow hR, ENNReal.ofReal_pow hC.le, ENNReal.ofReal_ofNat]
  have heq (A H : Finset (Fin 6 → ℤ)) :
      F A * F H * gamma vol A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β) =
        F A * F H * (U L β 1 A H).toReal := by
    rw [mul_div_assoc, ← (volume_series valid A H).2.2]
    rfl
  have hEF : (∀ A : Finset (Fin 6 → ℤ), Integrable (fun ω =>
        ((cluster ω 0).encard : ℝ≥0∞).toReal * finLift (fun H => F A * F H * gamma vol A H /
          (G ^ 2 * χ * A.card * H.card * zetaReal L β)) (cluster ω 0))
        (percolationMeasure L β)) ∧
      Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
          finLift (fun A => volumeBiasedReal L β (finLift (fun H => F A * F H * gamma vol A H /
            (G ^ 2 * χ * A.card * H.card * zetaReal L β)))) (cluster ω 0))
        (percolationMeasure L β) ∧
      volumeBiasedReal L β (finLift fun A =>
        volumeBiasedReal L β (finLift (fun H => F A * F H * gamma vol A H /
          (G ^ 2 * χ * A.card * H.card * zetaReal L β)))) ≤ C₂ := by
    simp_rw [heq]
    exact real_form valid F (by positivity) hC₂.le hF hFb hform'
  obtain ⟨hvi, hvo, hvb⟩ := hEF
  have hpw : ∀ A H : Finset Site, A.Nonempty → H.Nonempty →
      gamma marked A H ≤ (G * χ) ^ 2 * A.card * H.card * zetaReal L β * attachRate L β 1 A *
        attachRate L β 2 H + χ * gamma vol A H :=
    fun A H hA hH => (pointwise_estimates hβ hG0 A H hA hH).2.2.2
  have hgam0 : ∀ A H : Finset Site, 0 ≤ gamma vol A H := fun A H => tsum_nonneg fun z => by
    show 0 ≤ (markedContactKernel L β volCount A (z +ᵥ H)).re
    rw [vol_kernel_eq hβ, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  have hinner0 : ∀ A H : Finset Site, 0 ≤ F A * F H * gamma vol A H /
      (G ^ 2 * χ * A.card * H.card * zetaReal L β) := fun A H =>
    div_nonneg (mul_nonneg (mul_nonneg (hF A) (hF H)) (hgam0 A H))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hx.le) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) hζ.le)
  have hpos : 0 ≤ (2 * (C + 1 + 2) ^ 2 + C₂) * χ :=
    mul_nonneg (add_nonneg (by positivity) hC₂.le) hx.le
  have key := average2 hβ (C := C + 1) (by positivity) hx w hw
    (fun A H => F A * F H * gamma marked A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β))
    (fun A H => F A * F H * gamma vol A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β))
    (fun A S => norm_est2 (x := χ) (g := G) (a := (A.1.card : ℝ)) (b := (S.1.card : ℝ))
        (t := zetaReal L β) (u := F A.1) (v := F S.1) (d := attachRate L β 1 A.1)
        (e := attachRate L β 2 S.1)
        hx hG0 (Nat.cast_pos.mpr A.2.card_pos) (Nat.cast_pos.mpr S.2.card_pos) hζ
        (hF _) (hF _) (rate_nn hG0 1 _) (rate_nn hG0 2 _) (hgam0 _ _) (he A).1 (he S).2.1
        (hpw A.1 S.1 A.2 S.2))
  have e2 : (∑' A : Shape, prob L β A * ∑' H : Shape, prob L β H * ENNReal.ofReal
      (F A.1 * F H.1 * gamma vol A.1 H.1 /
        (G ^ 2 * χ * A.1.card * H.1.card * zetaReal L β))) =
      ENNReal.ofReal (volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β
        (finLift fun H => F A * F H * gamma vol A H /
          (G ^ 2 * χ * A.card * H.card * zetaReal L β)))) := by
    symm
    have hg0 : ∀ K, 0 ≤ finLift (fun A : Finset Site => volumeBiasedReal L β
        (finLift fun H => F A * F H * gamma vol A H /
          (G ^ 2 * χ * A.card * H.card * zetaReal L β))) K :=
      finLift_nonneg fun A => div_nonneg (integral_nonneg fun ω =>
        mul_nonneg ENNReal.toReal_nonneg (finLift_nonneg (hinner0 A) _)) hx.le
    rw [vb_eq hβ _ hg0 (fun K hK => finLift_inf K hK) hvo]
    refine tsum_congr fun A => ?_
    rw [finLift_coe, vb_eq hβ _ (finLift_nonneg (hinner0 A.1)) (fun K hK => finLift_inf K hK)
      (hvi A.1)]
    simp only [finLift_coe]
  rw [e2] at key
  have h3 : ENNReal.ofReal (volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β
      (finLift fun H => F A * F H * gamma marked A H /
        (G ^ 2 * χ * A.card * H.card * zetaReal L β)))) ≤
      ENNReal.ofReal ((2 * (C + 1 + 2) ^ 2 + C₂) * χ) := by
    refine key.trans ?_
    have h4 : ENNReal.ofReal (2 * (C + 1 + 2) ^ 2 * χ) + ENNReal.ofReal χ * ENNReal.ofReal C₂ =
        ENNReal.ofReal ((2 * (C + 1 + 2) ^ 2 + C₂) * χ) := by
      rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg hx.le hC₂.le)]
      congr 1
      ring
    rw [← h4]
    exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hvb) _)
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp h3

end Middle

end Auxiliary2702
end Z6
