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

import Z6.Proofs.TwiceVolumeMarkedRatioFlowAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Defs.Sec5
import Z6.Assembly.MomentGenerator
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Evolution.Generator
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Pre-entry flow and truncation for the volume-marked Fourier envelope
The stopped flow premise starts at entry.
-/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary1002
open Auxiliary833.Box
open Auxiliary818 (window boxSites)
open Auxiliary2965 (Site Config size rate measurable_size measurable_mem)

private noncomputable def markedScore (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ :=
  ‖rawMark θ A‖ ^ 2
private theorem score_bound (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖markedScore θ A‖ ≤ (size A).toReal ^ 2 := by
  rw [markedScore, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (rawMark_norm_le θ A) _

private theorem fourierMark_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    fourierMark θ ((· + z) '' A) = mFourier z θ * fourierMark θ A := by
  let e := (Equiv.addRight z).image A
  have he : ((· + z) '' A) = (Equiv.addRight z) '' A := rfl
  rw [fourierMark, he, (Equiv.addRight z).injective.encard_image,
    ← e.tsum_eq]
  change _ * (∑' x : A, mFourier (x.1 + z) θ) = _
  simp only [fourierMark, mFourier_add]
  rw [tsum_mul_right]
  ring

private theorem gain_markedScore (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    gain (markedScore θ) A B = markedScore θ B +
      2 * (conj (rawMark θ A) * rawMark θ B).re := by
  classical
  rw [gain, ite_eq_left ⟨hA, hB⟩, markedScore, rawMark_union θ hA hB hAB, markedScore,
    markedScore]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private noncomputable def crossMark (θ : UnitAddTorus (Fin 6)) (A B : Set Site) : ℂ :=
  conj (rawMark θ A) * rawMark θ B
private theorem latticeFlux_split {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    latticeFlux L (markedScore θ) β =
      (∫ ω, clusterRow L (fun _ => markedScore θ) ω ∂percolationMeasure L β) +
        2 * (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β).re := by
  classical
  have hd := integrable_clusterRow hL hβ (fun _ => markedScore θ) 2 (fun A B => by
    have he : ‖markedScore θ B‖ₑ ≤ size B ^ 2 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (score_bound θ B)).trans (by
        rw [← ENNReal.toReal_pow]; exact ENNReal.ofReal_toReal_le)
    exact he.trans ((pow_le_pow_left' (le_add_left le_rfl) _).trans (by rw [two_mul]; exact le_add_right le_rfl)))
  have hc := integrable_clusterRow hL hβ (crossMark θ) 2 (fun A B => by
    have he (C : Set Site) : ‖rawMark θ C‖ₑ ≤ size C := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (rawMark_norm_le θ C)).trans ENNReal.ofReal_toReal_le
    rw [crossMark, eNorm_mul, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
    calc
      _ ≤ size A * size B := mul_le_mul' (he A) (he B)
      _ ≤ (size A + size B) ^ 2 := by rw [pow_two]; gcongr <;> simp
      _ ≤ _ := by rw [two_mul]; exact le_add_right le_rfl)
  have hcr : Integrable (fun ω => (clusterRow L (crossMark θ) ω).re) (percolationMeasure L β) :=
    Complex.reCLM.integrable_comp hc
  have hre : (∫ ω, (clusterRow L (crossMark θ) ω).re ∂percolationMeasure L β) =
      (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β).re := integral_re hc
  rw [latticeFlux_eq_clusterRow hβ, ← hre, ← integral_const_mul, ← integral_add hd (hcr.const_mul _)]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  let A := cluster ω 0
  let B₀ := {B : Set Site // B ∈ clusters ω ∧ B ≠ A}
  let d (B : B₀) := (mergeRate L A B.1).toReal * markedScore θ B.1
  let c (B : B₀) := ((mergeRate L A B.1).toReal : ℂ) * crossMark θ A B.1
  have hds : Summable d := (collapse_edges L (fun _ => markedScore θ) ω hfin).1
  have hcs : Summable c := (collapse_edges L (crossMark θ) ω hfin).1
  have hrs : Summable fun B => (c B).re := Complex.reCLM.summable hcs
  change _ = (∑' B, d B) + 2 * (∑' B, c B).re
  rw [Complex.re_tsum hcs, ← tsum_mul_left, ← hds.tsum_add (hrs.mul_left 2)]
  refine tsum_congr fun B => ?_
  have hdB : Disjoint A B.1 := by
    obtain ⟨y, hy⟩ := B.2.1
    refine Set.disjoint_left.2 fun x hx hx' => B.2.2 ?_
    exact hy.symm.trans ((cluster_eq_of_mem (hy.symm ▸ hx')).symm.trans (cluster_eq_of_mem hx))
  have hfB : B.1.Finite := by obtain ⟨y, hy⟩ := B.2.1; rw [← hy]; exact hfin y
  rw [gain_markedScore θ (hfin 0) hfB hdB]
  simp only [d, c, crossMark, Complex.re_ofReal_mul, RCLike.ofReal_real_eq_id, id_eq]
  ring
private noncomputable def markWeight (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ≥0∞ :=
  size A * ENNReal.ofReal (‖fourierMark θ A‖ ^ 2)
private theorem markWeight_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    markWeight θ ((· + z) '' A) = markWeight θ A := by
  have hz : ‖mFourier z θ‖ = 1 := by simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]
  rw [markWeight, fourierMark_translate, norm_mul, hz, one_mul]
  unfold markWeight size
  rw [(add_left_injective z).encard_image]

private noncomputable def biasedDiag (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (fun A =>
    normalizedVolume L β A * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2)
private theorem diagonal_integral {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hD : 0 ≤ flowG L β * chiReal L β ^ 2) (hD1 : ∀ A, 0 ≤ finLift (attachRate L β 1) A)
    (hpair : rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          size A * size B.1 * mergeRate L A B.1 * markWeight θ B.1) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * markWeight θ A)) :
    (∫ ω, clusterRow L (fun _ => markedScore θ) ω ∂percolationMeasure L β) =
      flowG L β * chiReal L β ^ 2 * zetaReal L β * biasedDiag L β θ := by
  let P (A B : Set Site) := size B * mergeRate L A B * markWeight θ B
  let U (ω : Config) := ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, P (cluster ω 0) B.1
  have hm : AEMeasurable U (percolationMeasure L β) := Auxiliary45.aemeasurable_pair_row hβ P
  have he : ∀ᵐ ω ∂percolationMeasure L β,
      U ω ≠ ⊤ ∧ clusterRow L (fun _ => markedScore θ) ω = (U ω).toReal := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
    let A := cluster ω 0
    have hP (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) : P A B.1 ≠ ⊤ := by
      obtain ⟨y, hy⟩ := B.2.1
      have hB : size B.1 ≠ ⊤ := by
        rw [← hy]
        exact (ENat.toENNReal_lt_top.2 (Set.encard_lt_top_iff.mpr (hfin y))).ne
      have hW : mergeRate L A B.1 ≠ ⊤ := by
        obtain ⟨S, hS⟩ := (hfin 0).exists_finset_coe
        have hW : mergeRate L (S : Set Site) B.1 < ⊤ :=
          (Auxiliary243.mergeRate_le_card hL S B.1).trans_lt (by simp)
        simpa only [hS] using hW.ne
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hW)
        (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
    have ht (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) :
        (P A B.1).toReal = (mergeRate L A B.1).toReal * markedScore θ B.1 := by
      simp only [P, markWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        markedScore, rawMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      ring
    have hs : Summable fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} => (P A B.1).toReal :=
      (collapse_edges L (fun _ => markedScore θ) ω hfin).1.congr fun B => (ht B).symm
    refine ⟨?_, ?_⟩
    · change (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, P A B.1) ≠ ⊤
      have hc (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) :
          ((P A B.1).toNNReal : ℝ≥0∞) = P A B.1 := ENNReal.coe_toNNReal (hP B)
      rw [← tsum_congr hc]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs)
    · dsimp only [clusterRow, U]
      rw [ENNReal.tsum_toReal_eq hP]
      exact tsum_congr fun B => (ht B).symm
  rw [integral_congr_ae (he.mono fun _ h => h.2),
    integral_toReal hm (he.mono fun _ h => h.1.lt_top)]
  change (∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    (size B.1 * mergeRate L (cluster ω 0) B.1) * markWeight θ B.1 ∂percolationMeasure L β).toReal = _
  rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun _ B => markWeight θ B), hpair,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hD]
  let f (A : Set Site) := (size A).toReal * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2
  have hweight (A : Set Site) : ENNReal.ofReal (finLift (attachRate L β 1) A) * markWeight θ A =
      ENNReal.ofReal (f A) := by
    unfold markWeight f
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hD1 A)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    by_cases hA : size A = ⊤
    · have hz : fourierMark θ A = 0 := by simp [fourierMark, ← show size A = (A.encard : ℝ≥0∞) from rfl, hA]
      simp [hz]
    · rw [ENNReal.ofReal_toReal hA]
      ac_rfl
  simp_rw [hweight, ← Auxiliary49.volumeBiasedReal_eq_toReal hβ f
    (fun A => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hD1 A)) (sq_nonneg _))]
  have hz : zetaReal L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))).ne'
  have hfac (A : Set Site) : f A = zetaReal L β *
      (normalizedVolume L β A * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2) := by
    unfold f normalizedVolume size
    field_simp
  simp only [volumeBiasedReal, biasedDiag, hfac]
  simp_rw [mul_left_comm ((size _).toReal) (zetaReal L β), integral_const_mul]
  ring
private noncomputable def scaledMark (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A : Set Site) : ℂ :=
  ((size A).toReal / zetaReal L β : ℝ) * fourierMark θ A
private noncomputable def biasedCross (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
    conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
private theorem cross_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β) =
      (zetaReal L β : ℂ) * rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          Auxiliary45.pairTerm L (scaledMark L β θ) (fourierMark θ) A B.1) := by
  classical
  rw [Auxiliary45.rootBracketComplex_pairTerm_eq_row hβ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [clusterRow, ← tsum_mul_left]
  refine tsum_congr fun B => ?_
  have hfB : B.1.Finite := by obtain ⟨x, hx⟩ := B.2.1; rw [← hx]; exact hfin x
  have hζ : (zetaReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))).ne'
  simp only [Auxiliary45.pairKernelTerm, ite_eq_left (show (cluster ω 0).Finite ∧ B.1.Finite from ⟨hfin 0, hfB⟩), crossMark, scaledMark, rawMark,
    Complex.ofReal_div, map_mul, map_div₀, Complex.conj_ofReal]
  have halg (w a b x y z : ℂ) (hz : z ≠ 0) :
      w * ((a * x) * (b * y)) = z * (b * (w * ((a / z * x) * y))) := by field_simp
  exact halg _ _ _ _ _ _ hζ

private theorem biased_square_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℂ) (C : ℝ≥0∞)
    (hC : C < ⊤) (k : ℕ) (hf : ∀ A, ‖f A‖ₑ ≤ C * size A ^ k) :
    volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  unfold volumeBiased
  refine ENNReal.div_lt_top (ne_of_lt ?_) (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  calc
    _ ≤ ∫⁻ ω, C ^ 2 * size (cluster ω 0) ^ (2 * k + 1) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      let a := size (cluster ω 0)
      calc
        _ ≤ a * (C * a ^ k) ^ 2 := mul_le_mul_right (pow_le_pow_left' (hf _) _) _
        _ = C ^ 2 * a ^ (2 * k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ a]; ac_rfl
    _ < ⊤ := by
      rw [lintegral_const_mul _ ((measurable_size 0).pow_const _)]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (volumeMoment_lt_top hβ _)
private noncomputable def correction (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (finLift fun A =>
    (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
      ‖fourierMark θ (A : Set Site)‖ ^ 2)
private theorem biasedDiag_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (C : ℝ)
    (hD : ∀ A, 0 ≤ finLift (attachRate L β 1) A ∧ finLift (attachRate L β 1) A ≤ C)
    (hW : Integrable (fun ω => (size (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β)) :
    biasedDiag L β θ = correction L β θ +
      volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let D := finLift (attachRate L β 1)
  let W (ω : Config) := (size (cluster ω 0)).toReal *
    (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2)
  have hm : Measurable fun ω : Config => D (cluster ω 0) :=
    (Auxiliary52.meas_finLift (attachRate L β 1)).comp (Bridge.measurable_cluster 0)
  have hi := hW.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun ω =>
    by simpa only [D, Real.norm_of_nonneg (hD (cluster ω 0)).1] using (hD (cluster ω 0)).2)
  have he (ω : Config) : (size (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) * D (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2) =
      W ω * D (cluster ω 0) := by unfold W; ring
  have hc : ∀ᵐ ω ∂percolationMeasure L β,
      (size (cluster ω 0)).toReal * finLift (fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) * ‖fourierMark θ (A : Set Site)‖ ^ 2)
          (cluster ω 0) = W ω * D (cluster ω 0) - W ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [W, D, ← hA, finLift_coe, normalizedVolume, size, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    ring
  unfold biasedDiag correction volumeBiasedReal
  rw [integral_congr_ae (Eventually.of_forall he), integral_congr_ae hc, integral_sub hi hW]
  change _ = _ / _ + (∫ ω, W ω ∂percolationMeasure L β) / _
  ring
private theorem weighted_integrable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : Set Site → ℂ) (C : ℝ)
    (hH : ∀ A, ‖H A‖ ≤ C) :
    Integrable (fun ω => (((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ) : ℂ) *
      H (cluster ω 0)) (percolationMeasure L β) := by
  let F (A : Set Site) := (((size A).toReal * normalizedVolume L β A : ℝ) : ℂ) * H A
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    apply ((Auxiliary52.meas_finLift (fun A => F A)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [← hA, finLift_coe, Function.comp_apply]
  have hI := integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const 2).aemeasurable
    (volumeMoment_lt_top hβ 2).ne
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  refine ((hI.div_const (zetaReal L β)).mul_const C).mono' hm (ae_of_all _ fun ω => ?_)
  change ‖F (cluster ω 0)‖ ≤ _
  dsimp only [F, normalizedVolume]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.toReal_pow]
  change (size (cluster ω 0)).toReal * ((size (cluster ω 0)).toReal / zetaReal L β) * _ ≤ _
  rw [mul_div_assoc', ← pow_two]
  exact mul_le_mul_of_nonneg_left (hH _) (by positivity)
private theorem residual_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
      conj (fourierMark θ A) * markResidual L β θ A)).re =
      (biasedCross L β θ).re - (markRayleigh L β θ).re *
        volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let r := markRayleigh L β θ
  let W (ω : Config) : ℂ := ((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ)
  let U (ω : Config) := W ω * (conj (X (cluster ω 0)) * T (cluster ω 0))
  let V (ω : Config) := W ω * (conj (X (cluster ω 0)) * X (cluster ω 0))
  have hu : Integrable U (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * T A) (flowG L β)⁻¹ fun A => by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mark_norm_le θ A)).trans
        (Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A)
  have hv : Integrable V (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * X A) 1 fun A => by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mark_norm_le θ A, norm_nonneg (X A)]
  have he (ω : Config) : (↑(size (cluster ω 0)).toReal : ℂ) *
      (((size (cluster ω 0)).toReal / zetaReal L β : ℝ) * conj (X (cluster ω 0)) *
        markResidual L β θ (cluster ω 0)) = U ω - r * V ω := by
    simp only [U, V, W, r, T, X, markResidual, size, normalizedVolume, Complex.ofReal_mul]
    ring
  have hV : (∫ ω, V ω ∂percolationMeasure L β) / (chiReal L β : ℂ) =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) := by
    rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [V, W, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hU : (∫ ω, U ω ∂percolationMeasure L β) / (chiReal L β : ℂ) = biasedCross L β θ := by
    unfold biasedCross volumeBiasedComplex
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [U, W, T, X, size, normalizedVolume, Complex.ofReal_mul]
    ring
  unfold volumeBiasedComplex
  rw [integral_congr_ae (Eventually.of_forall he), integral_sub hu (hv.const_mul r),
    integral_const_mul, sub_div, mul_div_assoc, hU, hV, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
private noncomputable def secondMass (L : ℕ) (t : ℝ) := (volumeSecondMoment L t.toNNReal).toReal
private theorem marked_ratio {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hmark : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ)) :
    (markedKernelHat L β θ).re = latticeScore L (markedScore θ) β / secondMass L β := by
  rw [hmark, Complex.ofReal_re, secondMass, Real.toNNReal_coe, volumeSecondMoment_toReal_eq hβ,
    latticeScore, Real.toNNReal_coe, volumeBiasedReal]
  simp only [normalizedVolume, markedScore, rawMark, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_pow, size]
  conv_lhs =>
    enter [1, 2, ω]
    rw [show ∀ a z x : ℝ, a * (a / z * x) = (a ^ 2 * x) / z from
      fun a z x => by rw [div_mul_eq_mul_div, mul_div_assoc', pow_two, mul_assoc]]
  rw [integral_div, div_div, mul_comm (zetaReal L β)]

private theorem score_deriv {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0}
    (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    HasDerivWithinAt (latticeScore L (markedScore θ)) (latticeFlux L (markedScore θ) β) (Ici 0) β := by
  have hw (ω : Config) (h : (cluster ω 0).Finite) :
      ∀ᶠ n in atTop, cluster (window (boxSites n) ω) 0 = cluster ω 0 :=
    (Auxiliary818.eventually_subset_boxSites h).mono fun _ hn => Auxiliary818.cluster_window_eq _ _ _ hn
  refine Auxiliary818.hasDerivWithinAt_of_flux_limit _ _ (fun n => finiteScore L (boxSites n) (markedScore θ))
    (fun n => finiteFlux L (boxSites n) (markedScore θ)) (b := (b : ℝ))
    β.coe_nonneg (by exact_mod_cast hβb) (fun n => finiteFlux_continuous L _ (Auxiliary818.zero_boxSites n) _)
    (fun n _ ht => finite_derivative_within.{0}
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      L _ (Auxiliary818.zero_boxSites n) _ ht)
    (flux_uniform 2 hL hb (score_bound θ)) ?_ ?_
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have hc := (ENNReal.coe_le_coe.mpr htb).trans_lt hb
    have hs := score_limit 2 (by decide) hc hw (volumeMoment_lt_top hc _) (score_bound θ)
    rwa [Real.coe_toNNReal t ht.1] at hs
  · intro t
    unfold latticeFlux
    rcases le_total t 0 with h | h
    · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
    · simp [max_eq_left h]

theorem early_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ0 : 0 < (β : ℝ)) (θ : UnitAddTorus (Fin 6))
    (hid : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L →
      markedKernelHat L x θ =
        (volumeBiasedReal L x (fun A => normalizedVolume L x A * ‖fourierMark θ A‖ ^ 2) : ℂ))
    (hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β)) :
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ := by
  intro Q c
  let b := fun θ => (biasedCross L β θ).re
  obtain ⟨upper, hub, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨_, hmean, _, hsecond, hv, _⟩ := moment_generator hL hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hD1 := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  let D := flowG L β * chiReal L β ^ 2
  let S := flowG L β * chiReal L β
  have hD : 0 < D := mul_pos hG (sq_pos_of_pos hχ)
  have hS : 0 < S := mul_pos hG hχ
  have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hβ')
  have hpos : Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds hβ0
  have hQ : Q =ᶠ[𝓝 (β : ℝ)] fun t => latticeScore L (markedScore θ) t / secondMass L t := by
    filter_upwards [hnear, hpos] with t ht' ht0
    exact (marked_ratio ht' θ (hid t.toNNReal ht')).trans
      (by simp [Real.coe_toNNReal t ht0])
  have hQβ := hQ.eq_of_nhds
  have hW : Q β = volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    simpa only [Q, Real.toNNReal_coe, Complex.ofReal_re] using congrArg Complex.re (hid β hβ)
  have hn := (score_deriv hL (ENNReal.coe_lt_coe.mp hub) hu θ).hasDerivAt hpos
  have hg2 := biased_square_finite hβ (fourierMark θ) 1 (by simp) 0 (fun A => by
    rw [pow_zero, mul_one, ← ofReal_norm]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (mark_norm_le θ A))
  have hf2 := biased_square_finite hβ (scaledMark L β θ) (ENNReal.ofReal (zetaReal L β)⁻¹)
    ENNReal.ofReal_lt_top 1 (fun A => by
      rw [← ofReal_norm, scaledMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (mark_norm_le θ A))).trans ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), pow_one]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _)
  have hf (x : Site) (A : Set Site) : scaledMark L β θ ((· + x) '' A) =
      mFourier x θ * scaledMark L β θ A := by
    simp only [scaledMark, fourierMark_translate, size, (add_left_injective x).encard_image]
    ring
  have hpair := (contactOperator_self_adjoint hL hβ θ (scaledMark L β θ)
    (fourierMark θ) hf (fourierMark_translate θ) hf2 hg2).2
  have hB : volumeBiasedComplex L β (fun _ A =>
      conj (scaledMark L β θ A) * contactOperator L β (fourierMark θ) A) = biasedCross L β θ := by
    simp only [biasedCross, scaledMark, map_mul, Complex.conj_ofReal]
  rw [hB] at hpair
  change biasedCross L β θ = (D : ℂ)⁻¹ * _ at hpair
  have hcross : (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β) =
      ((D * zetaReal L β : ℝ) : ℂ) * biasedCross L β θ := by
    simp only [cross_integral hβ, Auxiliary45.pairTerm_eq, hpair, Complex.ofReal_mul]
    rw [mul_assoc, mul_left_comm (D : ℂ), ← mul_assoc (D : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hD.ne'), one_mul]
  have hmval : secondMass L β = chiReal L β * zetaReal L β := by
    simpa only [secondMass, Real.toNNReal_coe] using volumeSecondMoment_toReal_eq hβ
  have hm0 : 0 < secondMass L β := hmval ▸ mul_pos hχ hζ
  have hb : b θ = (biasedCross L β θ).re := rfl
  have hc : c θ = correction L β θ := rfl
  have hprod : D * zetaReal L β = secondMass L β * S := by rw [hmval]; dsimp [D, S]; ring
  have hn' : HasDerivAt (latticeScore L (markedScore θ))
      (secondMass L β * S * (Q β + c θ + 2 * b θ)) β := hn.congr_deriv (by
    rw [latticeFlux_split hL hβ, diagonal_integral hL hβ θ hD.le (fun A => (hD1 A).1)
      (hsecond (markWeight θ) (markWeight_translate θ)), hcross, Complex.re_ofReal_mul,
      biasedDiag_eq hβ θ _ hD1 hi, ← hW, hprod, hb, hc]
    ring)
  have hchi := (Auxiliary2966.chi_derivative hS.ne').hasDerivAt hpos
  have hlog' := hv.hasDerivWithinAt.congr_deriv
    (show _ = vRate L β * S by rw [vRate, timeDeriv_eq _ β.coe_nonneg hβ', div_mul_cancel₀ _ hS.ne'])
  have hV := (hlog'.hasDerivAt hpos).exp
  rw [Real.exp_log (flowV_pos hβ')] at hV
  have hV' := hV.congr_of_eventuallyEq (hnear.mono fun t ht' => (Real.exp_log (flowV_pos ht')).symm)
  have hm := (hV'.mul (hchi.fun_pow 3)).congr_of_eventuallyEq (hnear.mono fun t ht' =>
    show secondMass L t = flowV L t * chiReal L t ^ 3 by
      unfold secondMass flowV zetaReal
      field_simp [(chiReal_pos ht').ne'])
  have hm' : HasDerivAt (secondMass L) (secondMass L β * ((3 + vRate L β) * S)) β := by
    apply hm.congr_deriv
    rw [show secondMass L β = flowV L β * chiReal L β ^ 3 from
      (by unfold secondMass flowV zetaReal; field_simp [hχ.ne'])]
    ring
  have hq := (hn'.fun_div hm' hm0.ne').congr_of_eventuallyEq hQ
  have hflow : timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ := by
    rw [timeDeriv_eq Q β.coe_nonneg hβ', derivWithin_of_mem_nhds hpos, hq.deriv,
      (div_eq_iff hm0.ne').mp hQβ.symm]
    change _ / S = _
    field_simp [hS.ne', hm0.ne']
    ring
  refine ⟨hq.differentiableAt, ?_⟩
  have hr := residual_eq hL hβ θ
  simp only [Complex.ofReal_div, size] at hr
  rw [hflow, hr, ← hW, hb]
  ring

/-! Truncate at U. Above U the same high moment controls the errors in both
the first and second power of the volume weight. -/

private theorem truncate {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} {U B v : ℝ} (hu : 1 ≤ U) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (n+2)) ≤
      ENNReal.ofReal B)
    (f g : Set Site → ℝ)
    (he : volumeBiased L β (fun A => ENNReal.ofReal (f A)) ≤ ENNReal.ofReal v)
    (hsmall : ∀ A, normalizedVolume L β A ≤ U → g A ≤ U * f A)
    (hlarge : ∀ A, U ≤ normalizedVolume L β A → g A ≤ normalizedVolume L β A ^ 2) :
    volumeBiased L β (fun A => ENNReal.ofReal (g A)) ≤ ENNReal.ofReal (U * v + B / U ^ n) := by
  have hU : 0 < U := zero_lt_one.trans_le hu
  let R := (U ^ n)⁻¹
  have hR : 0 ≤ R := by unfold R; positivity
  have hpt (A : Set Site) : ENNReal.ofReal (g A) ≤
      ENNReal.ofReal U * ENNReal.ofReal (f A) +
      ENNReal.ofReal R * ENNReal.ofReal (normalizedVolume L β A) ^ (n+2) := by
    rcases le_total (normalizedVolume L β A) U with h | h
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_mul hU.le]
      exact ENNReal.ofReal_le_ofReal (hsmall A h)
    refine le_add_left ?_
    rw [← ENNReal.ofReal_pow (Auxiliary214.normalizedVolume_nonneg hb A), ← ENNReal.ofReal_mul hR]
    refine ENNReal.ofReal_le_ofReal ((hlarge A h).trans ?_)
    rw [show R = (U ^ n)⁻¹ from rfl, le_inv_mul_iff₀ (pow_pos hU n), pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU.le h _) (sq_nonneg _)
  apply (Auxiliary214.volumeBiased_mono _ _ hpt).trans
  rw [Auxiliary265.volumeBiased_add' hb, volumeBiased_const_mul hb, volumeBiased_const_mul hb,
    div_eq_inv_mul B, ENNReal.ofReal_add (mul_nonneg hU.le hv) (mul_nonneg hR hB),
    ENNReal.ofReal_mul hU.le, ENNReal.ofReal_mul hR]
  exact add_le_add (mul_le_mul_right he _) (mul_le_mul_right hm _)

private theorem cs_cut {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {W f r : Set Site → ℝ} {D d E : ℝ} (hW : ∀ A, 0 ≤ W A)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (h : D * d ≤ E ^ 2)
    (hw : volumeBiased L β (fun A => ENNReal.ofReal (W A ^ 2)) ≤ ENNReal.ofReal D)
    (hr : volumeBiased L β (fun A => ENNReal.ofReal (r A ^ 2)) ≤ ENNReal.ofReal d)
    (hf : ∀ A, f A ≤ W A * |r A|) :
    volumeBiased L β (fun A => ENNReal.ofReal (f A)) ≤ ENNReal.ofReal E := by
  have H := Auxiliary214.volumeBiased_cs hb (fun A => ENNReal.ofReal (W A))
    (fun A => ENNReal.ofReal |r A|)
  simp only [← ENNReal.ofReal_pow (hW _), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at H
  refine (Auxiliary214.volumeBiased_mono _ _ (fun A => (ENNReal.ofReal_le_ofReal (hf A)).trans
    (ENNReal.ofReal_mul (hW A)).le)).trans ?_
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow hE]
  apply (H.trans (mul_le_mul' hw hr)).trans
  rw [← ENNReal.ofReal_mul hD]
  exact ENNReal.ofReal_le_ofReal h

theorem q_le_one {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6))
    (hq : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ)) :
    (markedKernelHat L β θ).re ≤ 1 := by
  rw [hq, Complex.ofReal_re, Auxiliary49.volumeBiasedReal_eq_toReal hb _
    (fun A => mul_nonneg (Auxiliary214.normalizedVolume_nonneg hb A) (sq_nonneg _))]
  rw [← volumeBiasedReal_normalizedVolume hb]
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (Auxiliary214.normalizedVolume_nonneg hb)]
  refine ENNReal.toReal_mono (Auxiliary214.volumeBiased_normalizedVolume_lt_top hb).ne
    (Auxiliary214.volumeBiased_mono _ _ fun A => ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_right (Auxiliary214.normalizedVolume_nonneg hb A)
    (pow_le_one₀ (norm_nonneg _) (mark_norm_le θ A))

private theorem cut_estimate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {U B d e q : ℝ} {n : ℕ}
    (hu : 1 ≤ U) (hB : 0 ≤ B) (he : 0 < e)
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (n+2)) ≤
      ENNReal.ofReal B)
    (hid : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ))
    (hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β))
    (hphi : volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ)
    (hq : q = (markedKernelHat L β θ).re)
    (hvar : eta1 L β + eta2 L β + ⨆ t, markVariance L β t ≤ ENNReal.ofReal (2*d))
    (hbig : B / U ^ n ≤ q) (hq0 : 0 < q) (hcut : 4 * U * d ≤ e ^ 2 * q) :
    q ≤ U * phi L β θ + B / U ^ n ∧
    2 * (volumeBiasedComplex L β (fun _ A =>
      ((normalizedVolume L β A : ℝ) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re +
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2) ≤ 3 * e * q := by
  let Z := normalizedVolume L β
  let x := fun A => ‖fourierMark θ A‖
  have hz := Auxiliary214.normalizedVolume_nonneg hb
  have hx (A) : x A ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mark_norm_le θ A)
  have hU := zero_lt_one.trans_le hu
  have hQ := Auxiliary214.volumeBiased_mark_eq hb θ hi hid
  rw [← hq] at hQ
  constructor
  · have hf : volumeBiased L β (fun A => ENNReal.ofReal (x A ^ 2)) ≤ ENNReal.ofReal (phi L β θ) := by
      rw [← hphi, Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun _ => sq_nonneg _),
        ENNReal.ofReal_toReal]
      · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← Auxiliary265.volumeBiased_one hb]
        exact Auxiliary214.volumeBiased_mono _ _ fun A => ENNReal.ofReal_le_one.mpr (hx A)
    have hp : 0 ≤ phi L β θ := (Auxiliary265.nsq_fourierMark hb θ).2
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ U * phi L β θ + B / U ^ n)).mp
    rw [← hQ]
    refine truncate hb hu hB hp hm _ _ hf (fun A h =>
      mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
    intro A h
    exact (mul_le_of_le_one_right (hz A) (hx A)).trans (le_self_pow₀ (hu.trans h) (by decide))
  let W := fun A => Z A * x A
  have hw (A) : 0 ≤ W A := mul_nonneg (hz A) (norm_nonneg _)
  have hW : volumeBiased L β (fun A => ENNReal.ofReal (W A ^ 2)) ≤ ENNReal.ofReal (2*U*q) := by
    apply (truncate hb hu hB hq0.le hm _ _ hQ.le ?_ ?_).trans
    · apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right hu hq0.le]
    · intro A h
      rw [show W A = normalizedVolume L β A * ‖fourierMark θ A‖ from rfl, mul_pow,
        ← mul_assoc U, pow_two (normalizedVolume L β A)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hz A)) (sq_nonneg _)
    · intro A _
      rw [show W A = Z A * x A from rfl, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (hx A)
  have hs : (2*U*q) * (2*d) ≤ (e*q)^2 := by nlinarith [mul_le_mul_of_nonneg_right hcut hq0.le]
  have hE : 0 ≤ e*q := by positivity
  have hcs' {f r : Set Site → ℝ} := @cs_cut L β hb W f r _ _ _ hw (by positivity : 0 ≤ 2*U*q) hE hs hW
  have hr : volumeBiased L β (fun A => ENNReal.ofReal (‖markResidual L β θ A‖ ^ 2)) ≤
      ENNReal.ofReal (2*d) := by
    simpa only [markVariance, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm]
      using (le_iSup (markVariance L β) θ).trans ((le_add_left le_rfl).trans hvar)
  have hN := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hb (fun A =>
    (Z A : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)
  have hn := (ENNReal.ofReal_le_ofReal_iff hE).mp (hN.trans (hcs' hr (fun A => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hz A), Complex.norm_conj,
      abs_of_nonneg (norm_nonneg _)])))
  let F := finLift fun A => (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
      ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2
  let r := fun A => finLift (attachRate L β 1) A - 1
  have hη : volumeBiased L β (fun A => ENNReal.ofReal (r A ^ 2)) ≤ ENNReal.ofReal (2*d) := by
    refine le_trans (b := eta1 L β) (le_of_eq (Auxiliary257.volumeBiased_congr hb ?_))
      ((le_add_right (le_add_right le_rfl)).trans hvar)
    intro A hA _
    obtain ⟨S, rfl⟩ := hA.exists_finset_coe
    simp only [r, finLift_coe, (moment_generator hL hb).2.1]
  have hF := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hb (fun A => (F A : ℂ))
  rw [volumeBiasedComplex_ofReal, Complex.norm_real, Real.norm_eq_abs] at hF
  have hc := (ENNReal.ofReal_le_ofReal_iff hE).mp (hF.trans (hcs' hη (fun A => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases ha : A.Finite
    · obtain ⟨S, rfl⟩ := ha.exists_finset_coe
      have hZ : Z S = (S.card : ℝ) / zetaReal L β := by simp [Z, normalizedVolume]
      change |F ↑S| ≤ Z S * x S * |r S|
      simp only [F, r, finLift_coe, ← hZ, abs_mul]
      rw [abs_of_nonneg (show 0 ≤ Z S from hz S), abs_of_nonneg (sq_nonneg ‖fourierMark θ S‖)]
      rw [mul_right_comm (Z S) (x S)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hz S) (abs_nonneg _))
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (mark_norm_le θ S)
    · simp only [F, finLift, dite_eq_right ha, abs_zero]
      exact mul_nonneg (hw A) (abs_nonneg _))))
  apply (add_le_add (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hn)
    (by norm_num : (0 : ℝ) ≤ 2)) ((le_abs_self _).trans hc)).trans
  exact le_of_eq (by ring)

/-- Pointwise damping on either side of entry. The cutoff and the comparison
scale are held fixed at the terminal time throughout the lookback. -/
theorem damping {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {U B d e a κ δ M c₀ T : ℝ} {K K' : ℕ → ℝ} {n : ℕ}
    (H : EntryHistory L δ M c₀ K K' T) (hs : entryS0 L / 2 ≤ flowTime L β)
    (ht : flowTime L β ≤ T) (hb0 : 0 < (β : ℝ))
    (hu : 1 ≤ U) (hB : 0 ≤ B) (hd : 0 < d) (he : 0 < e) (ha : 0 < a) (hk : 0 < κ)
    (hde : 14*d ≤ e) (hl : flowLambda L β ≤ 2*d)
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (n+2)) ≤
      ENNReal.ofReal B)
    (hid : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ))
    (hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β))
    (hphi : volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ)
    (hr : a * flowLambda L β ^ κ ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ e)
    (hflow :
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((normalizedVolume L β A : ℝ) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re +
          volumeBiasedReal L β (finLift fun A =>
            (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
              ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)) :
    let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
    B / U ^ n + U * (a * (2*d)^κ) + 4*U*d / e^2 < Q β →
    timeDeriv L Q β + (2 - 7*e) * Q β < 0 := by
  intro Q hbig
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hl0 := flowLambda_pos hL hb0 hb'
  have hp := H.1.2.2.2 _ β.coe_nonneg hb' hs ht
  have hv : -e ≤ vRate L β := by
    have hlb : -7 ≤ vRate L β / flowLambda L β := by
      linarith only [(abs_le.mp hp.2.1).1, H.1.2.1]
    linarith only [(le_div_iff₀ hl0).mp hlb, hl, hde]
  have hvar : eta1 L β + eta2 L β + ⨆ t, markVariance L β t ≤ ENNReal.ofReal (2*d) := by
    simpa only [Real.toNNReal_coe] using hp.2.2.2.1.trans (ENNReal.ofReal_le_ofReal hl)
  have hU := zero_lt_one.trans_le hu
  have h1 : 0 ≤ B / U ^ n := by positivity
  have h2 : 0 ≤ U * (a * (2*d)^κ) := by positivity
  have h3 : 0 ≤ 4*U*d / e^2 := by positivity
  have hq : 0 < Q β := by linarith only [hbig, h1, h2, h3]
  have hcut : 4*U*d ≤ e^2 * Q β := by
    rw [mul_comm (e^2), ← div_le_iff₀ (sq_pos_of_pos he)]
    linarith only [hbig, h1, h2]
  obtain ⟨hcross, herr⟩ := cut_estimate hL hb θ hu hB he hm hid hi hphi
    (q := Q β) (by simp [Q]) hvar (by linarith only [hbig, h2, h3]) hq hcut
  have hphi' : a * flowLambda L β ^ κ ≤ phi L β θ := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le hl hk.le) ha.le).trans
    apply le_of_mul_le_mul_left _ hU
    linarith only [hbig, hcross, h3]
  have hrate : 2 - 7*e < 2 + vRate L β - 2 * (markRayleigh L β θ).re - 3*e := by
    linarith only [hv, (Complex.re_le_norm _).trans (hr hphi'), he]
  have hder : timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β ≤
      3 * e * Q β := le_trans (le_of_eq hflow) herr
  linarith only [hder, mul_lt_mul_of_pos_right hrate hq]

end Z6.Auxiliary1002
