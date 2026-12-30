module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingMiddlePathVertexEstimates
import Z6.Proofs.AlternatingVolumeBlockEndpointFormAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.StoppedLowNormalizedVolumeMoments
import Z6.Foundations.ClusterConditioning
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Evolution.AlternatingClusterKernel

/-! # Path vertices in the middle alternating block (conditional on the run row bounds) -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2391

open Auxiliary1208 (Site Shape prob)
open Auxiliary77 (shift kernel)
open Auxiliary2985.AlternatingOpenPathMassUpper (Valid U invG)
open Auxiliary2989.AlternatingVolumeBlockEndpointForm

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

set_option linter.unusedVariables false in
theorem endpoint_bridge
    (h_long : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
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
    :
     ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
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
          volumeBiasedReal L β (finLift (inner A))) ≤ C := by
  intro Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τr, hτr, hr⟩ := h_long
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, Ls, hscale⟩ :=
    stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cm, hCm, Lm, hmom⟩ :=
    stopped_low_normalized_volume_moments δ M c₀ K K' hc₀ hc₀1
  refine ⟨τr, hτr, ?_⟩
  intro τe hτe hτ
  have hrows := hr τe hτe hτ
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst

  obtain ⟨Cr, hCr, hrows⟩ := hrows Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Lr, hrows⟩ := hrows 448 le_rfl
  let R := c⁻¹ * Ct ^ (0.213 : ℝ)
  let E := 18 + Cm + 4 * R ^ 2
  let C := 4 * Cr + 2 * (4 * R * E + 4 * R ^ 2 + Cr ^ 2)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, max (max 1 Lr) (max Ls Lm), ?_⟩
  intro L hL T H β hβ hs ht G χ vol translated gamma ker B F
  have hL₁ : 1 ≤ L := by omega
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (moment_generator hL₁ hβ).2.1
  have hrows := hrows L (by omega) T H β hβ hs ht
  extract_lets Sh p den term block prod app power F' at hrows
  have h0 : block 0 = Auxiliary77.kernel L β 0 :=
    funext fun A => funext fun S => block_zero L β A S
  have hsum (j : ℕ) (A S : Auxiliary1208.Shape) : HasSum (fun R : Auxiliary1208.Shape =>
      ((Auxiliary1208.prob L β R).toReal : ℂ) * power 0 j A R * Auxiliary77.kernel L β 0 R S)
      (power 0 (j+1) A S) := by
    rw [← h0]
    unfold power
    rw [Function.iterate_succ_apply']
    exact (hrows.2.1 0 j A S).hasSum
  have hkernel (A S : Auxiliary1208.Shape) : ((ker A.1 S.1 : ℝ) : ℂ) = Auxiliary77.kernel L β 0 A S :=
    ker_real L β A S
  have hrow (A : Auxiliary1208.Shape) : ENNReal.ofReal (F A.1 ^ 2) ≤ F' A ^ 2 :=
    row_bound hβ (power 0) h0 hsum (fun A S => (ker A S : ℂ)) hkernel A
  have hF2 : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A * ENNReal.ofReal (F A.1 ^ 2)) ≤
      ENNReal.ofReal Cr :=
    (tsum_le_tsum fun A => mul_le_mul_right (hrow A) _).trans hrows.2.2.1
  have hF (A : Finset (Fin 6 → ℤ)) : 0 ≤ F A := Real.sqrt_nonneg _
  have hFb (A : Auxiliary1208.Shape) : F A.1 ≤ Cr / G ^ 2 := by
    have hq : 0 ≤ Cr / G ^ 2 := by positivity
    have hh := (hrow A).trans (pow_le_pow_left' (hrows.2.2.2.1 A) 2)
    rw [← ENNReal.ofReal_pow hq] at hh
    exact (pow_le_pow_iff_left₀ (hF _) hq two_ne_zero).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh)
  have valid : Valid L β := ⟨hL₁, hβ⟩
  have htime : 1 ≤ flowTime L β := (Auxiliary269.one_le_entryS0 hL₁).trans hs
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [hs, Auxiliary269.one_le_entryS0 hL₁]
  have hwin := (hscale L (by omega) T H.1).2.2 β hβ hhalf ht
  have hlam : 0 < flowLambda L β :=
    flowLambda_pos hL₁ (by linarith only [hwin.1]) (by simpa using hβ)
  have hlamCt : flowLambda L β ≤ Ct := by
    have := (le_div_iff₀ hlam).mp hwin.2.2.1
    exact (le_mul_of_one_le_left hlam.le htime).trans this
  have hprovisional := H.1.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hhalf ht
  have hvariance := hprovisional.2.2.2.1
  rw [Real.toNNReal_coe] at hvariance
  have hv : vRate L β ≤ 0 := by
    have hrate : vRate L β / flowLambda L β ≤ 0 := by
      linarith only [(abs_le.mp hprovisional.2.1).2, hδ]
    simpa only [zero_mul] using (div_le_iff₀ hlam).mp hrate
  have hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 := by
    rw [(marked_attachment_means hL₁ hβ).2.1]
    linarith only [hv]
  have hz := volume_fourth valid (hmom L (by omega) T H.1 β hβ hs ht 5 (by decide) (by decide))
  let s := ENNReal.ofReal (Real.sqrt (flowLambda L β))
  let r := ENNReal.ofReal R
  let g := invG L β
  have hs2 : s ^ 2 = ENNReal.ofReal (flowLambda L β) := by
    dsimp only [s]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hlam.le]
  have hgr : g * s ≤ r := by
    dsimp only [g, invG, s, r]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
    exact ENNReal.ofReal_le_ofReal (scale_ratio hc hlam hlamCt hwin.2.2.2.1)
  obtain ⟨u, hcap, hrowMass, hexcess, he₂⟩ := row_excess valid
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hlam)).ne' ENNReal.ofReal_ne_top hgr
    (moment_generator hL₁ hβ).2.1 hmean₂
    (hs2.symm ▸ (le_self_add.trans (le_self_add.trans hvariance)))
    (hs2.symm ▸ (le_add_self.trans (le_self_add.trans hvariance))) hz
  have hform := endpoint_form (Auxiliary1208.prob L β) (fun A => ENNReal.ofReal (F A.1)) _
    u (fun A H => U L β 1 A.1 H.1) g (ENNReal.ofReal Cr)
    (s * (18 + ENNReal.ofReal Cm + 4 * r ^ 2)) (s ^ 2) (Auxiliary1208.prob_total hβ)
    (fun A H => symmetric L β A.1 H.1) hcap hrowMass hexcess he₂
    (by simp_rw [← ENNReal.ofReal_pow (hF _)]; exact hF2)
  have hform' : (∑' A : Auxiliary1208.Shape, ∑' H : Auxiliary1208.Shape,
      Auxiliary1208.prob L β A * Auxiliary1208.prob L β H *
      (ENNReal.ofReal (F A.1) * ENNReal.ofReal (F H.1) * U L β 1 A.1 H.1)) ≤ ENNReal.ofReal C := by
    refine hform.trans ?_
    let em := (18 + ENNReal.ofReal Cm + 4 * r ^ 2)
    change 4 * ENNReal.ofReal Cr + 2 * (4 * g * (s * em) + 4 * g ^ 2 * s ^ 2 +
      ENNReal.ofReal Cr ^ 2) ≤ _
    rw [show 4 * g * (s * em) + 4 * g ^ 2 * s ^ 2 =
      4 * (g * s) * em + 4 * (g * s) ^ 2 by ring]
    have he : em = ENNReal.ofReal E := by
      unfold em E r
      simp only [ENNReal.ofReal_add (by positivity : 0 ≤ (18 : ℝ) + Cm)
        (by positivity : 0 ≤ (4 : ℝ) * R ^ 2),
        ENNReal.ofReal_add (by norm_num : 0 ≤ (18 : ℝ)) hCm.le,
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
        ENNReal.ofReal_pow hR, ENNReal.ofReal_ofNat]
    calc
      _ ≤ 4 * ENNReal.ofReal Cr + 2 * (4 * r * em + 4 * r ^ 2 + ENNReal.ofReal Cr ^ 2) := by
        gcongr
      _ = ENNReal.ofReal C := by
        rw [he]
        unfold C r
        simp only [ENNReal.ofReal_add (by positivity : 0 ≤ 4 * Cr)
          (by positivity : 0 ≤ 2 * (4 * R * E + 4 * R ^ 2 + Cr ^ 2)),
          ENNReal.ofReal_add (by positivity : 0 ≤ 4 * R * E + 4 * R ^ 2) (sq_nonneg Cr),
          ENNReal.ofReal_add (by positivity : 0 ≤ 4 * R * E) (by positivity : 0 ≤ 4 * R ^ 2),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * R),
          ENNReal.ofReal_pow hR, ENNReal.ofReal_pow hCr.le, ENNReal.ofReal_ofNat]
  refine ⟨fun A H _ _ => (volume_series valid A H).1, ?_⟩
  have heq (A H : Finset (Fin 6 → ℤ)) :
      F A * F H * gamma vol A H / (G ^ 2 * χ * A.card * H.card * zetaReal L β) =
        F A * F H * (U L β 1 A H).toReal := by
    rw [mul_div_assoc, ← (volume_series valid A H).2.2]
    rfl
  dsimp only
  simp_rw [heq]
  exact real_form valid F (by positivity) hC.le hF hFb hform'

end Auxiliary2391

open Auxiliary2391 in
set_option linter.unusedVariables false in
theorem alternating_middle_path_vertex_estimates_of_inputs
    (h_long_alternating_run_row_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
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
    (k : ℕ) (hk : 1 ≤ k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
  exact alternating_middle_path_vertex_estimates_alt_of_inputs
    h_long_alternating_run_row_bounds
    (fun L hL β hβ => moment_generator hL hβ)
    (fun L hL β hβ => marked_attachment_means hL hβ)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    (endpoint_bridge h_long_alternating_run_row_bounds) k hk Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
