module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.AlternatingMiddlePathVertexEstimatesAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.VolumeForcingIdentityAux
import all Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.External.Harris

/-! # Path vertices in the middle alternating block -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2983
namespace AlternatingMiddlePathVertexEstimates

open Auxiliary1208 (Site Shape prob)
open Auxiliary77 (shift kernel)

variable {L : ℕ} {β : ℝ≥0}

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

private theorem means {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : EntryHistory L δ M c₀ K K' T)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T)
    (hG : 0 < flowG L β)
    (h₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3) :
    volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 ∧ eta1 L β + eta2 L β ≤ 1 := by
  have h := H.1.2.2.2 β β.property (by simpa using hβ)
    ((half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans hs) ht
  have hm : 0 ≤ 1 + vRate L β / 3 := by
    rw [← h₂, volumeBiasedReal]
    refine div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg ?_)
      (chiReal_pos (by simpa using hβ)).le
    unfold finLift
    split
    · exact rate_nn hG _ _
    · exact le_rfl
  have hv : vRate L β / flowLambda L β ≤ -5 := by
    linarith only [(abs_le.mp h.2.1).2, H.1.2.1]
  have hl : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4 flowS xiSqReal chiReal
    positivity
  have hp : 0 < flowLambda L β := hl.lt_of_ne fun he => by rw [← he, div_zero] at hv; norm_num at hv
  have hv' := (div_le_iff₀ hp).mp hv
  constructor
  · rw [h₂]; linarith
  · have he := h.2.2.2.1
    rw [Real.toNNReal_coe] at he
    exact (le_add_right le_rfl).trans (he.trans (ENNReal.ofReal_le_one.mpr (by linarith)))

private theorem product_le (f d m : ℝ) (hf : 0 ≤ f) (hm : m ≤ 1) :
    ENNReal.ofReal (f*d) ≤ ENNReal.ofReal (f^2) + ENNReal.ofReal ((d-m)^2) + 1 := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [sq_nonneg (f-(d-m)), sq_nonneg (f-1), sq_nonneg (d-m),
      mul_le_mul_of_nonneg_left hm hf])

private theorem envelope (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1)
    (hη : eta1 L β + eta2 L β ≤ 1)
    (F : Finset Site → ℝ) (hF : ∀ A, 0 ≤ F A)
    {C : ℝ} (hC : 0 < C)
    (hr : (∑' A : Shape, prob L β A * ENNReal.ofReal (F A.1 ^ 2)) ≤ ENNReal.ofReal C) :
    ∃ w : Shape → ℝ≥0∞, (∑' A, prob L β A * w A) ≤ ENNReal.ofReal (C+2) ∧
      ∀ A : Shape, ENNReal.ofReal (F A.1 * attachRate L β 1 A.1) ≤ w A ∧
        ENNReal.ofReal (F A.1 * attachRate L β 2 A.1) ≤ w A ∧ ENNReal.ofReal (F A.1) ≤ w A := by
  let e (j : ℕ) (A : Shape) := ENNReal.ofReal
    ((attachRate L β j A.1 - volumeBiasedReal L β (finLift (attachRate L β j))) ^ 2)
  refine ⟨fun A => ENNReal.ofReal (F A.1 ^ 2) + (e 1 A + e 2 A) + 1, ?_, fun A => ⟨?_, ?_, ?_⟩⟩
  · unfold eta1 eta2 centredD2 at hη
    rw [Auxiliary1208.volume_sum hβ, Auxiliary1208.volume_sum hβ] at hη
    simp only [finLift_coe] at hη
    simp only [mul_add, mul_one, tsum_add, Auxiliary1208.prob_total hβ]
    refine (add_le_add_left (add_le_add hr hη) 1).trans_eq ?_
    rw [ENNReal.ofReal_add hC.le (by norm_num)]
    norm_num [add_assoc]
  · exact (product_le _ _ _ (hF _) h₁.le).trans
      (add_le_add_left (add_le_add_right (le_add_right le_rfl) _) _)
  · exact (product_le _ _ _ (hF _) h₂).trans
      (add_le_add_left (add_le_add_right (le_add_left le_rfl) _) _)
  · have hf : F A.1 ≤ F A.1 ^ 2 + 1 := by nlinarith [sq_nonneg (F A.1 - 1)]
    refine (ENNReal.ofReal_le_ofReal hf).trans ?_
    rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_one, ENNReal.ofReal_one]
    exact add_le_add_left (le_add_right le_rfl) 1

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

end AlternatingMiddlePathVertexEstimates
end Auxiliary2983

open Auxiliary2983.AlternatingMiddlePathVertexEstimates
open Auxiliary1208 (Site Shape prob)
open Auxiliary77 (shift kernel)

theorem alternating_middle_path_vertex_estimates_alt_of_inputs
    (h_long_alternating_run_row_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n → ∃ Cn > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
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
        let power := fun θ (j : ℕ) => (append θ)^[j] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ j A C, Summable (productTerm θ (power θ j) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C')
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_marked_attachment_means : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (_h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_alternating_volume_block_endpoint_form : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let vol : ContactMultiplier := fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)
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
        (∀ (A H : Finset (Fin 6 → ℤ)), A.Nonempty → H.Nonempty →
          Summable (translated vol A H)) ∧
        let inner := fun (A : Finset (Fin 6 → ℤ)) (H : Finset (Fin 6 → ℤ)) =>
          F A * F H * gamma vol A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β)
        (∀ A : Finset (Fin 6 → ℤ), Integrable (fun ω =>
            ((cluster ω 0).encard : ℝ≥0∞).toReal * finLift (inner A) (cluster ω 0))
          (percolationMeasure L β)) ∧
        Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
            finLift (fun A => volumeBiasedReal L β (finLift (inner A))) (cluster ω 0))
          (percolationMeasure L β) ∧
        volumeBiasedReal L β (finLift fun A =>
          volumeBiasedReal L β (finLift (inner A))) ≤ C)
    (_k : ℕ) (_hk : 1 ≤ _k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let plain : ContactMultiplier := fun η A b c =>
          (((∑' u : A, if onPath η b c u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let marked : ContactMultiplier := fun η A b _ =>
          (((∑' v : A, ∑' u : A, if onPath η b v u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let vol : ContactMultiplier := fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)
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
        let D := attachRate L β 1
        let D₂ := attachRate L β 2
        (∀ (A H : Finset (Fin 6 → ℤ)), A.Nonempty → H.Nonempty →
          Summable (translated plain A H) ∧ Summable (translated marked A H) ∧
          gamma plain A H ≤
            (G * χ) ^ 2 * A.card * H.card * D A * D H ∧
          gamma marked A H ≤
            (G * χ) ^ 2 * A.card * H.card * zetaReal L β * D A * D₂ H +
            χ * gamma vol A H) ∧
        (∀ insertMark : Bool,
          let multiplier := if insertMark then marked else plain
          let factor := if insertMark then zetaReal L β else 1
          volumeBiasedReal L β (finLift fun A =>
            volumeBiasedReal L β (finLift fun H =>
              F A * F H * gamma multiplier A H /
                (G ^ 2 * χ * A.card * H.card * factor))) ≤ C * χ) := by
  obtain ⟨τ₁, hτ₁, H₁⟩ := h_long_alternating_run_row_bounds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, H₂⟩ := h_alternating_volume_block_endpoint_form Cb CopAbs δ M c₀ K K' hδ hc₀
    hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₁, hC₁, hrow⟩ := H₁ τe hτe (hle.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cn, hCn, N, hN⟩ := hrow 448 le_rfl
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := H₂ τe hτe (hle.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨2 * (C₁+2)^2 + C₂, by positivity, max 1 (max N N₂), ?_⟩
  intro L hL T hstand β hβ hs ht G χ onPath plain marked vol translated gamma ker B F D D₂
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLN : N ≤ L := ((le_max_left N N₂).trans (le_max_right 1 _)).trans hL
  have hLN₂ : N₂ ≤ L := ((le_max_right N N₂).trans (le_max_right 1 _)).trans hL
  have h₁ := (h_moment_generator L hL₁ β hβ).2.1
  have hG : 0 < flowG L β := Auxiliary49.flowG_pos_of_mean_one hβ h₁
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal (by simpa using hβ))
  have hpw : ∀ A H : Finset Site, A.Nonempty → H.Nonempty →
      Summable (translated plain A H) ∧ Summable (translated marked A H) ∧
      gamma plain A H ≤ (G * χ) ^ 2 * A.card * H.card * D A * D H ∧
      gamma marked A H ≤ (G * χ) ^ 2 * A.card * H.card * zetaReal L β * D A * D₂ H +
        χ * gamma vol A H :=
    fun A H hA hH => pointwise_estimates hβ hG A H hA hH
  have hr := hN L hLN T hstand β hβ hs ht
  extract_lets Sh p den term block prod app power F' at hr
  have h0 : block 0 = Auxiliary77.kernel L β 0 := funext fun A => funext fun S => block_zero L β A S
  have hsum (j : ℕ) (A S : Auxiliary1208.Shape) : HasSum (fun R : Auxiliary1208.Shape =>
      ((Auxiliary1208.prob L β R).toReal : ℂ) * power 0 j A R * Auxiliary77.kernel L β 0 R S)
      (power 0 (j+1) A S) := by
    rw [← h0]
    unfold power
    rw [Function.iterate_succ_apply']
    exact (hr.2.1 0 j A S).hasSum
  have hr' : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A * ENNReal.ofReal (F A.1 ^ 2)) ≤
      ENNReal.ofReal C₁ := by
    refine le_trans ?_ hr.2.2.1
    exact tsum_le_tsum fun A => mul_le_mul_right (row_bound hβ (power 0) h0 hsum
      (fun A S => (ker A S : ℂ)) (ker_real L β) A) _
  have hF (A : Finset (Fin 6 → ℤ)) : 0 ≤ F A := Real.sqrt_nonneg _
  obtain ⟨h₂, hη⟩ := means hβ hstand.1 hs ht hG (h_marked_attachment_means L hL₁ β hβ).2.1
  obtain ⟨w, hw, he⟩ := envelope hβ h₁ h₂ hη F hF hC₁ hr'
  have hv := hN₂ L hLN₂ T hstand β hβ hs ht
  extract_lets at hv
  obtain ⟨hv1, hvi, hvo, hvb⟩ := hv
  have hgam0 : ∀ A H : Finset Site, 0 ≤ gamma vol A H := fun A H => tsum_nonneg fun z => by
    show 0 ≤ (markedContactKernel L β volCount A (z +ᵥ H)).re
    rw [vol_kernel_eq hβ, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  have hinner0 : ∀ A H : Finset Site, 0 ≤ F A * F H * gamma vol A H /
      (G ^ 2 * χ * A.card * H.card * zetaReal L β) := fun A H =>
    div_nonneg (mul_nonneg (mul_nonneg (hF A) (hF H)) (hgam0 A H))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hx.le) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) hζ.le)
  refine ⟨?_, ?_⟩
  · intro A H hA hH
    obtain ⟨a, b, c, d⟩ := hpw A H hA hH
    exact ⟨a, b, c, d⟩
  · intro ins
    have hpos : 0 ≤ (2 * (C₁+2)^2 + C₂) * χ :=
      mul_nonneg (add_nonneg (by positivity) hC₂.le) hx.le
    cases ins
    · show volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β (finLift fun H =>
          F A * F H * gamma plain A H / (G ^ 2 * χ * A.card * H.card * 1))) ≤ _
      have key := average2 hβ hC₁ hx w hw
        (fun A H => F A * F H * gamma plain A H / (G ^ 2 * χ * A.card * H.card * 1))
        (fun _ _ => 0) (fun A S => by
          have hp := (hpw A.1 S.1 A.2 S.2).2.2.1
          have h := norm_est2 (x := χ) (g := G) (a := (A.1.card : ℝ)) (b := (S.1.card : ℝ))
            (t := 1) (u := F A.1) (v := F S.1) (s := 0) (d := D A.1) (e := D S.1)
            hx hG (Nat.cast_pos.mpr A.2.card_pos) (Nat.cast_pos.mpr S.2.card_pos) zero_lt_one
            (hF _) (hF _) (rate_nn hG 1 _) (rate_nn hG 1 _) le_rfl (he A).1 (he S).1
            (hp.trans_eq (by ring) |>.trans (le_add_of_nonneg_right (by simp)))
          simpa using h)
      simp only [mul_zero, ENNReal.ofReal_zero, tsum_zero, add_zero] at key
      have hv0 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
      refine hv0.trans ?_
      nlinarith [mul_pos hC₂ hx]
    · show volumeBiasedReal L β (finLift fun A => volumeBiasedReal L β (finLift fun H =>
          F A * F H * gamma marked A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β))) ≤ _
      have key := average2 hβ hC₁ hx w hw
        (fun A H => F A * F H * gamma marked A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β))
        (fun A H => F A * F H * gamma vol A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β))
        (fun A S => norm_est2 (x := χ) (g := G) (a := (A.1.card : ℝ)) (b := (S.1.card : ℝ))
            (t := zetaReal L β) (u := F A.1) (v := F S.1) (d := D A.1) (e := D₂ S.1)
            hx hG (Nat.cast_pos.mpr A.2.card_pos) (Nat.cast_pos.mpr S.2.card_pos) hζ
            (hF _) (hF _) (rate_nn hG 1 _) (rate_nn hG 2 _) (hgam0 _ _) (he A).1 (he S).2.1
            (hpw A.1 S.1 A.2 S.2).2.2.2)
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
          ENNReal.ofReal ((2 * (C₁+2)^2 + C₂) * χ) := by
        refine key.trans ?_
        have h4 : ENNReal.ofReal (2 * (C₁+2)^2 * χ) + ENNReal.ofReal χ * ENNReal.ofReal C₂ =
            ENNReal.ofReal ((2 * (C₁+2)^2 + C₂) * χ) := by
          rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg hx.le hC₂.le)]
          congr 1
          ring
        rw [← h4]
        exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hvb) _)
      exact (ENNReal.ofReal_le_ofReal_iff hpos).mp h3

end Z6
