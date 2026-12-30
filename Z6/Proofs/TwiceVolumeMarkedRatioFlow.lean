module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram

public import Z6.Proofs.TwiceVolumeMarkedRatioFlowAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.PhiBounds
import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.RootedLaw
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# Evolution of the doubly volume-marked profile

We use the root score of degree three. Its merger increment has five terms, all of which are
pairings for the same contact operator.
-/

public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary833
open Box
open Auxiliary2965 (Site Config size measurable_size)
noncomputable section
variable {L : ℕ} {β : ℝ≥0}

private def M (L : ℕ) (β : ℝ≥0) (n : ℕ) (f : Set Site → ℂ) (A : Set Site) :=
  (normalizedVolume L β A ^ n : ℂ) * f A

private theorem Zbounds (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Set Site) :
    0 ≤ normalizedVolume L β A ∧ normalizedVolume L β A ≤ (size A).toReal := by
  have h := one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb)
  exact ⟨div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans h),
    div_le_self ENNReal.toReal_nonneg h⟩

private theorem Mbound (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ)
    {f : Set Site → ℂ} (hf : ∀ A, ‖f A‖ ≤ 1) (A : Set Site) :
    ‖M L β n f A‖ ≤ (size A).toReal ^ n := by
  rw [M, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Zbounds hb A).1]
  exact (mul_le_of_le_one_right (pow_nonneg (Zbounds hb A).1 _) (hf A)).trans
    (pow_le_pow_left₀ (Zbounds hb A).1 (Zbounds hb A).2 _)

private theorem Dbound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (n : ℕ) (A : Set Site) :
    0 ≤ finLift (attachRate L β n) A ∧ finLift (attachRate L β n) A ≤ (flowG L β)⁻¹ := by
  by_cases hA : A.Finite
  · obtain ⟨S, rfl⟩ := hA.exists_finset_coe
    rw [finLift_coe, attachRate, mul_assoc]
    have ht : (S.card : ℝ≥0∞) * volumeMoment L β n < ⊤ :=
      ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hb _)
    have h := ENNReal.toReal_mono ht.ne (Auxiliary49.attachMoment_le hL β S n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    refine ⟨by positivity, ?_⟩
    rw [mul_comm (flowG L β), ← div_div, div_eq_inv_mul]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h (by positivity))
  · simp [finLift, hA, hg.le]

private theorem contact_power (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (n : ℕ) (hn : n ≤ 1) {f : Set Site → ℂ} (hf : ∀ A, ‖f A‖ ≤ 1)
    (A : Set Site) :
    contactOperator L β (M L β n 1) A = ((finLift (attachRate L β (n+1)) A : ℝ) : ℂ) ∧
    ‖contactOperator L β (M L β n f) A‖ ≤ (flowG L β)⁻¹ := by
  by_cases hA : A.Finite
  · obtain ⟨S, rfl⟩ := hA.exists_finset_coe
    let μ := percolationMeasure L β
    let w (B : Set Site) := size B ^ (n+1) * mergeRate L S B
    let R (ω : Config) := ∑' B : clustersOff S ω, w B
    have hm : AEMeasurable R μ := by
      unfold R w
      interval_cases n
      · simpa only [Nat.reduceAdd, pow_one] using
          ((Auxiliary57.measurable_exterior_first_rate L S).aemeasurable (μ := μ))
      · exact (Auxiliary49.measurable_pair_sum_off L S).aemeasurable
    have he : (∫⁻ ω, R ω ∂μ) = attachMoment L β S (n+1) := by
      unfold R w
      interval_cases n
      · simpa only [Nat.reduceAdd, pow_one] using Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β S
      · exact Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L β S
    have ht : (∫⁻ ω, R ω ∂μ) ≠ ⊤ := by
      rw [he]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (volumeMoment_lt_top hb _).ne)
        (Auxiliary49.attachMoment_le hL β S _)
    have ha := ae_lt_top' hm ht
    let c := (flowG L β * chiReal L β * S.card * zetaReal L β ^ n)⁻¹
    have hc : 0 ≤ c := by
      have := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
      have := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
      unfold c; positivity
    have hd : finLift (attachRate L β (n+1)) (S : Set Site) = c * (∫ ω, (R ω).toReal ∂μ) := by
      have hv : (volumeMoment L β (n+1)).toReal = chiReal L β * zetaReal L β ^ n := by
        interval_cases n
        · simp [volumeMoment_one, chiReal_coe]
        · simpa only [Nat.reduceAdd, pow_one, volumeMoment_two] using volumeSecondMoment_toReal_eq hb
      rw [integral_toReal hm ha, he, finLift_coe, attachRate, hv, div_eq_inv_mul]
      unfold c; congr 2; ring
    have hT (g : Set Site → ℂ) : contactOperator L β (M L β n g) S =
        (c : ℂ) * ∫ ω, ∑' B : clustersOff S ω, ((w B).toReal : ℂ) * g B ∂μ := by
      rw [contactOperator, finLift_coe, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun B => ?_
      simp only [w, c, ENNReal.toReal_mul, ENNReal.toReal_pow, M, normalizedVolume, size]
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hT, hT]
    constructor
    · rw [hd, Complex.ofReal_mul, ← integral_complex_ofReal]
      congr 1
      apply integral_congr_ae
      filter_upwards [ha] with ω h
      rw [show R ω = ∑' B : clustersOff S ω, w B from rfl,
        ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h.ne (le_tsum _ B)),
        Complex.ofReal_tsum]
      simp
    · refine le_trans ?_ (Dbound hL hb hg (n+1) S).2
      rw [hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
        (integrable_toReal_of_lintegral_ne_top hm ht) ?_) hc
      filter_upwards [ha] with ω h
      have hs : Summable (fun B : clustersOff S ω => (w B).toReal) := ENNReal.summable_toReal h.ne
      have hu (B : clustersOff S ω) : ‖((w B).toReal : ℂ) * f B‖ ≤ (w B).toReal := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf _)
      have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hu
      rw [show R ω = ∑' B : clustersOff S ω, w B from rfl,
        ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h.ne (le_tsum _ B))]
      exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hu hs)
  · simp [contactOperator, finLift, hA, hg.le]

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

private def pair (f g : Set Site → ℂ) (A B : Set Site) : ℂ :=
  ((size B).toReal : ℂ) * (conj (f A) * g B)
private def Eval (L : ℕ) (β : ℝ≥0) (H : Set Site → Set Site → ℂ) (r : ℝ) : Prop :=
  Integrable (clusterRow L H) (percolationMeasure L β) ∧
    (∫ ω, clusterRow L H ω ∂percolationMeasure L β).re = flowG L β * chiReal L β ^ 2 * r

private theorem Eval.add (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {H K : Set Site → Set Site → ℂ} {r s : ℝ} (h : Eval L β H r) (k : Eval L β K s) :
    Eval L β (H + K) (r + s) := by
  have he : clusterRow L (H + K) =ᵐ[percolationMeasure L β] fun ω => clusterRow L H ω + clusterRow L K ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
    simp only [clusterRow, Pi.add_apply, mul_add]
    exact (collapse_edges L H ω hf).1.tsum_add (collapse_edges L K ω hf).1
  refine ⟨(h.1.add k.1).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h.1 k.1, Complex.add_re, h.2, k.2, mul_add]

private theorem square_fin (hb : (β : ℝ≥0∞) < criticalIntensity L) {n : ℕ}
    {f : Set Site → ℂ} (hf : ∀ A, ‖f A‖ ≤ (size A).toReal ^ n) :
    volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  refine ENNReal.div_lt_top (ne_of_lt ?_) (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine (lintegral_mono ?_).trans_lt (volumeMoment_lt_top hb (n*2+1))
  intro ω
  have h : ‖f (cluster ω 0)‖ₑ ≤ size (cluster ω 0) ^ n := by
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal (hf _)).trans
    rw [← ENNReal.toReal_pow]
    exact ENNReal.ofReal_toReal_le
  beta_reduce
  rw [pow_succ' _ (n*2), pow_mul]
  exact mul_le_mul_right (pow_le_pow_left' h _) _

private theorem eval_pair (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {n m : ℕ} (hn : n + m = 2)
    {f g : Set Site → ℂ} (hf : ∀ A, ‖f A‖ ≤ (size A).toReal ^ n)
    (hg' : ∀ A, ‖g A‖ ≤ (size A).toReal ^ m)
    {v : ℂ} (hp : v = ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
      rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, Auxiliary45.pairTerm L f g A B.1)) :
    Eval L β (pair f g) v.re := by
  classical
  constructor
  · refine integrable_clusterRow hL hb _ 3 fun A B => ?_
    have h0 : 0 ≤ (size A).toReal := ENNReal.toReal_nonneg
    have h1 : 0 ≤ (size B).toReal := ENNReal.toReal_nonneg
    let a := (size A).toReal + (size B).toReal
    have he : ‖pair f g A B‖ ≤ a ^ 3 := by
      rw [pair, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, norm_mul, RCLike.norm_conj]
      calc _ ≤ a * (a ^ n * a ^ m) := by
              dsimp [a]; gcongr
              · exact le_add_of_nonneg_left h0
              · exact (hf _).trans (pow_le_pow_left₀ h0 (le_add_of_nonneg_right h1) _)
              · exact (hg' _).trans (pow_le_pow_left₀ h1 (le_add_of_nonneg_left h0) _)
           _ = _ := by rw [← pow_add, hn, ← pow_succ']
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal he).trans (le_trans ?_
      (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
    rw [ENNReal.ofReal_pow (by unfold a; positivity), ENNReal.ofReal_add h0 h1]
    gcongr <;> exact ENNReal.ofReal_toReal_le
  · rw [Auxiliary45.rootBracketComplex_pairTerm_eq_row hb] at hp
    have hc := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
    have hd : ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← Complex.re_ofReal_mul, hp, mul_inv_cancel_left₀ hd]
    congr 1
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hfin
    refine tsum_congr fun B => ?_
    obtain ⟨x, hx⟩ := B.2.1
    simp only [Auxiliary45.pairKernelTerm, ite_eq_left (show (cluster ω 0).Finite ∧ B.1.Finite from
      ⟨hfin 0, hx ▸ hfin x⟩), pair]
    exact mul_left_comm _ _ _

private theorem Eval.flux (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {H : Set Site → Set Site → ℂ} {r : ℝ} (h : Eval L β H r)
    (θ : UnitAddTorus (Fin 6))
    (he : ∀ A B, A.Finite → B.Finite → Disjoint A B →
      gain (phiScore θ) A B = zetaReal L β ^ 2 * (H A B).re) :
    latticeFlux L (phiScore θ) β = zetaReal L β ^ 2 * (flowG L β * chiReal L β ^ 2 * r) := by
  have hr : (∫ ω, (clusterRow L H ω).re ∂percolationMeasure L β) =
      (∫ ω, clusterRow L H ω ∂percolationMeasure L β).re := integral_re h.1
  rw [latticeFlux_eq_clusterRow hb, ← h.2, ← hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
  simp only [clusterRow, Complex.re_tsum (collapse_edges L H ω hf).1, ← tsum_mul_left]
  refine tsum_congr fun B => ?_
  obtain ⟨y, hy⟩ := B.2.1
  have hd : Disjoint (cluster ω 0) B.1 := by
    refine Set.disjoint_left.2 fun x hx hx' => B.2.2 ?_
    exact hy.symm.trans ((cluster_eq_of_mem (hy.symm ▸ hx')).symm.trans (cluster_eq_of_mem hx))
  rw [he _ _ (hf 0) (hy ▸ hf y) hd]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  erw [Complex.re_ofReal_mul]
  exact mul_left_comm _ _ _

private def Y (θ : UnitAddTorus (Fin 6)) (A : Set Site) := ((‖fourierMark θ A‖ ^ 2 : ℝ) : ℂ)

private theorem gain_pair (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let m := M L β
    let K := pair (m 2 X) X + pair (m 1 X) (m 1 X)
    let H := pair (m 2 (Y θ)) (m 0 1) + pair (m 0 1) (m 2 (Y θ)) +
      pair (m 1 1) (m 1 (Y θ)) + (K + K)
    ∀ A B, A.Finite → B.Finite → Disjoint A B →
      gain (phiScore θ) A B = zetaReal L β ^ 2 * (H A B).re := by
  intro X m K H A B hA hB hd
  rw [gain_phiScore θ hA hB hd]
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  simp only [H, K, X, m, Pi.add_apply, pair, M, Y, normalizedVolume, rawMark,
    Pi.one_apply, pow_zero, pow_one, mul_one, map_mul, map_one, Complex.conj_ofReal, Complex.one_re,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, size, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  field_simp
  ring

private theorem weighted (hb : (β : ℝ≥0∞) < criticalIntensity L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (u : Set Site → E) (n : ℕ) (C : ℝ)
    (hu : ∀ A, ‖u A‖ ≤ (size A).toReal ^ n * C) :
    Integrable (fun ω => (size (cluster ω 0)).toReal • u (cluster ω 0)) (percolationMeasure L β) ∧
    Integrable (fun p => u p.1) (rootedLaw L β) := by
  let F (A : Set Site) := (size A).toReal • u A
  have hi : Integrable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    have h := integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const (n+1)).aemeasurable
      (volumeMoment_lt_top hb (n+1)).ne
    refine (h.mul_const C).mono' ?_ (ae_of_all _ fun ω => ?_)
    · apply ((Auxiliary52.meas_finLift (fun A => F A)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
      obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
      simp only [← hA, finLift_coe, Function.comp_apply]
    · unfold F
      rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_pow,
        pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu _) ENNReal.toReal_nonneg
  refine ⟨hi, (Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖u p.1‖ₑ ∂rootedLaw L β) < ⊤
  rw [Auxiliary257.lintegral_fst_rootedLaw hb (fun A => ‖u A‖ₑ), volumeBiased]
  refine ENNReal.div_lt_top (ne_of_lt ?_) (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.2
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  simp only [F, eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, size, ENNReal.ofReal_toReal hω]

private def W (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (n : ℕ) (A : Set Site) : ℝ :=
  normalizedVolume L β A ^ n * ‖fourierMark θ A‖ ^ 2
private theorem real_mean (L : ℕ) (β : ℝ≥0) (u : Set Site → ℝ) :
    volumeBiasedComplex L β (fun _ A => (u A : ℂ)) = (volumeBiasedReal L β u : ℂ) := by
  simp only [volumeBiasedComplex, volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal,
    Complex.ofReal_mul]

private theorem correction (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (θ : UnitAddTorus (Fin 6)) (n j : ℕ) (c : ℝ) :
    let D := finLift (attachRate L β j)
    let U := W L β θ n
    let F A := U A * D A - c * U A
    Integrable (fun p => F p.1) (rootedLaw L β) ∧
    volumeBiasedReal L β (fun A => U A * D A) =
      volumeBiasedReal L β F + c * volumeBiasedReal L β U := by
  intro D U F
  have hw (A : Set Site) : ‖U A‖ ≤ (size A).toReal ^ n := by
    have h := Zbounds hb A
    rw [show U A = normalizedVolume L β A ^ n * ‖fourierMark θ A‖ ^ 2 from rfl,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg h.1 _) (sq_nonneg _))]
    exact (mul_le_of_le_one_right (pow_nonneg h.1 _)
      (pow_le_one₀ (norm_nonneg _) (mark_norm_le θ A))).trans (pow_le_pow_left₀ h.1 h.2 _)
  have hd (A : Set Site) : ‖U A * D A‖ ≤ (size A).toReal ^ n * (flowG L β)⁻¹ := by
    have h := Dbound hL hb hg j A
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ D A from h.1)]
    exact mul_le_mul (hw _) h.2 h.1 (by positivity)
  have hu := weighted hb U n 1 (fun A => by rw [mul_one]; exact hw A)
  have hv := weighted hb (fun A => U A * D A) n _ hd
  refine ⟨hv.2.sub (hu.2.const_mul c), ?_⟩
  simp only [smul_eq_mul] at hu hv
  simp only [volumeBiasedReal, F, mul_sub, mul_left_comm _ c, integral_sub hv.1 (hu.1.const_mul c),
    integral_const_mul]
  ring

private theorem cross_int (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (n : ℕ) (g : Set Site → ℂ) (C : ℝ) (h : ∀ A, ‖g A‖ ≤ C) :
    let F A := conj (M L β n (fourierMark θ) A) * g A
    Integrable (fun ω => ((size (cluster ω 0)).toReal : ℂ) * F (cluster ω 0)) (percolationMeasure L β) ∧
    Integrable (fun p => F p.1) (rootedLaw L β) := by
  intro F
  simp_rw [← Complex.real_smul]
  refine weighted hb F n C fun A => ?_
  unfold F
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (Mbound hb n (mark_norm_le θ) A) (h A) (norm_nonneg _) (by positivity)

private theorem residual (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let F := M L β 2 X
    Integrable (fun p => conj (F p.1) * markResidual L β θ p.1) (rootedLaw L β) ∧
    (clusterInner L β F (markResidual L β θ)).re =
      (clusterInner L β F (contactOperator L β X)).re -
      (markRayleigh L β θ).re * volumeBiasedReal L β (W L β θ 2) := by
  intro X F
  let T := contactOperator L β X
  let r := markRayleigh L β θ
  have hu := cross_int hb θ 2 T _ (Auxiliary214.norm_contactOperator_fourierMark_le hL hb θ)
  have hv := cross_int hb θ 2 X 1 (mark_norm_le θ)
  have he (A : Set Site) : conj (F A) * markResidual L β θ A =
      conj (F A) * T A - r * (conj (F A) * X A) := by
    change _ * (T A - r * X A) = _
    ring
  have hw : clusterInner L β F X = (volumeBiasedReal L β (W L β θ 2) : ℂ) := by
    rw [← real_mean, clusterInner]
    congr 1
    funext _ A
    simp only [F, X, M, W, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_pow]
    ring
  simp_rw [he]
  refine ⟨hu.2.sub (hv.2.const_mul r), ?_⟩
  have hi : clusterInner L β F (markResidual L β θ) =
      clusterInner L β F T - r * clusterInner L β F X := by
    simp only [clusterInner, volumeBiasedComplex, he, mul_sub, mul_left_comm _ r]
    erw [integral_sub hu.1 (hv.1.const_mul r)]
    simp only [integral_const_mul]
    ring
  rw [hi, hw, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem scaled_power {f : ℝ → ℝ} {s : Set ℝ} {x r : ℝ}
    (hf : HasDerivWithinAt f (f x * r) s x) (n : ℕ) :
    HasDerivWithinAt (fun b => f b ^ n) (f x ^ n * (n * r)) s x := by
  convert hf.fun_pow n using 1
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

private theorem scale_derivative {L : ℕ} {β : ℝ≥0}
    (hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β)
    (n : ℕ) :
    let T := flowG L β * chiReal L β
    HasDerivWithinAt (fun b => chiReal L b * zetaReal L b ^ n)
      ((chiReal L β * zetaReal L β ^ n) * ((1 + n * (vRate L β + 2)) * T))
      (Ici 0) β := by
  let T := flowG L β * chiReal L β
  have hcp := chiReal_pos hb
  have ht : T ≠ 0 := (mul_pos hg hcp).ne'
  have hC : HasDerivWithinAt (chiReal L) (chiReal L β * T) (Ici 0) β := by
    convert hc.hasDerivWithinAt using 1
    dsimp only [T, flowG]
    field_simp
  have hlog : HasDerivWithinAt (fun b => Real.log (flowV L b)) (vRate L β * T) (Ici 0) β := by
    convert hv.hasDerivWithinAt using 1
    rw [vRate, timeDeriv_eq _ β.coe_nonneg hb]
    exact div_mul_cancel₀ _ ht
  have hV : HasDerivWithinAt (flowV L) (flowV L β * (vRate L β * T)) (Ici 0) β := by
    have hd := hlog.exp
    rw [Real.exp_log (flowV_pos hb)] at hd
    apply hd.congr_of_eventuallyEq_of_mem _ β.coe_nonneg
    have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear] with b h
    exact (Real.exp_log (flowV_pos h)).symm
  have hZ : HasDerivWithinAt (zetaReal L) (zetaReal L β * ((vRate L β + 2) * T))
      (Ici 0) β := by
    have hd := hV.mul (hC.fun_pow 2)
    have he : (fun b => flowV L b * chiReal L b ^ 2) =ᶠ[𝓝[Ici 0] (β : ℝ)] zetaReal L := by
      filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hb)] with b h
      exact div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
    apply (hd.congr_of_eventuallyEq_of_mem he.symm β.coe_nonneg).congr_deriv
    simp only [flowV, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  convert hC.mul (scaled_power hZ n) using 1
  ring

/-- Quotient rule for the doubly marked ratio `N / D / φ²`. -/
private theorem ratio_deriv {N D φ : ℝ → ℝ} {N' T v ω β : ℝ} {s : Set ℝ} (hT : T ≠ 0)
    (hD0 : D β ≠ 0) (hφ0 : φ β ≠ 0) (hN : HasDerivWithinAt N N' s β)
    (hD : HasDerivWithinAt D (D β * ((1 + 2 * (v + 2)) * T)) s β)
    (hφ : HasDerivWithinAt φ (T * (ω - φ β)) s β) :
    HasDerivWithinAt (fun b => N b / D b / φ b ^ 2)
      (T * (N' / (T * D β * φ β ^ 2) - (5 + 2 * v) * (N β / D β / φ β ^ 2) -
        2 * (N β / D β / φ β ^ 2) * (ω - φ β) / φ β)) s β := by
  have hq := (hN.div hD hD0).div (hφ.fun_pow 2) (pow_ne_zero 2 hφ0)
  convert hq using 1
  simp only [Pi.div_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem flux_pairing (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (θ : UnitAddTorus (Fin 6))
    (law : ∀ (k : UnitAddTorus (Fin 6)) (f g : Set Site → ℂ),
      (∀ x A, f ((· + x) '' A) = mFourier x k * f A) →
      (∀ x A, g ((· + x) '' A) = mFourier x k * g A) →
      volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ →
      volumeBiased L β (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2) < ⊤ →
      clusterInner L β f (contactOperator L β g) = clusterInner L β (contactOperator L β f) g ∧
      clusterInner L β f (contactOperator L β g) = ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, Auxiliary45.pairTerm L f g A B.1)) :
    let X := fourierMark θ
    let ZX n := M L β n X
    let D j := finLift (attachRate L β j)
    let J n j := volumeBiasedReal L β (fun A => W L β θ n A * D j A)
    let R := (clusterInner L β (ZX 2) (contactOperator L β X)).re +
      (clusterInner L β (ZX 1) (contactOperator L β (ZX 1))).re
    latticeFlux L (phiScore θ) β =
      zetaReal L β ^ 2 * (flowG L β * chiReal L β ^ 2 * (J 2 1 + J 2 1 + J 1 2 + (R + R))) := by
  intro X ZX D J R
  have ev (k : UnitAddTorus (Fin 6)) {n m : ℕ} (hn : n + m = 2) {f g : Set Site → ℂ}
      (hf : ∀ A, ‖f A‖ ≤ (size A).toReal ^ n) (hg' : ∀ A, ‖g A‖ ≤ (size A).toReal ^ m)
      (cf : ∀ x A, f ((· + x) '' A) = mFourier x k * f A)
      (cg : ∀ x A, g ((· + x) '' A) = mFourier x k * g A) :
      Eval L β (pair f g) (clusterInner L β f (contactOperator L β g)).re ∧
      Eval L β (pair f g) (clusterInner L β (contactOperator L β f) g).re := by
    obtain ⟨he, hp⟩ := law k f g cf cg (square_fin hb hf) (square_fin hb hg')
    rw [← he]
    exact ⟨eval_pair hL hb hg hn hf hg' hp, eval_pair hL hb hg hn hf hg' hp⟩
  have cov (n : ℕ) (x : Site) (A : Set Site) :
      ZX n ((· + x) '' A) = mFourier x θ * ZX n A := by
    simp only [ZX, M, X, normalizedVolume, (add_left_injective x).encard_image, fourierMark_translate]
    ring
  have bx n := Mbound hb n (mark_norm_le θ)
  have bx0 (A : Set Site) : ‖X A‖ ≤ (size A).toReal ^ 0 := by rw [pow_zero]; exact mark_norm_le θ A
  have hc := (ev θ (by decide : 2+0=2) (bx 2) bx0 (cov 2) (fourierMark_translate θ)).1.add hb
    (ev θ (by decide : 1+1=2) (bx 1) (bx 1) (cov 1) (cov 1)).1
  have scalar (n m : ℕ) (hn : n + m = 2) (hm : m ≤ 1) :
      Eval L β (pair (M L β n (Y θ)) (M L β m 1)) (J n (m+1)) ∧
      Eval L β (pair (M L β m 1) (M L β n (Y θ))) (J n (m+1)) := by
    have cy (x : Site) (A : Set Site) :
        M L β n (Y θ) ((· + x) '' A) = mFourier x 0 * M L β n (Y θ) A := by
      simp only [M, Y, normalizedVolume, (add_left_injective x).encard_image, fourierMark_translate,
        norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul, show mFourier x 0 = 1 by simp [mFourier]]
    have co (x : Site) (A : Set Site) :
        M L β m 1 ((· + x) '' A) = mFourier x 0 * M L β m 1 A := by
      simp only [M, normalizedVolume, (add_left_injective x).encard_image, Pi.one_apply,
        show mFourier x 0 = 1 by simp [mFourier], one_mul]
    have by' := Mbound hb n (f := Y θ) (fun A => by
      rw [Y, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (mark_norm_le θ A))
    have bo := Mbound hb m (f := 1) (by simp)
    have hD (A : Set Site) := (contact_power hL hb hg m hm (mark_norm_le θ) A).1
    have hy (A : Set Site) : M L β n (Y θ) A = (W L β θ n A : ℂ) := by simp [M, Y, W]
    have e₁ := (ev 0 hn by' bo cy co).1
    have e₂ := (ev 0 ((Nat.add_comm m n).trans hn) bo by' co cy).2
    have he : (volumeBiasedComplex L β (fun _ A =>
        (W L β θ n A : ℂ) * ((D (m+1) A : ℝ) : ℂ))).re = J n (m+1) := by
      simp_rw [← Complex.ofReal_mul, real_mean, Complex.ofReal_re]
      rfl
    simp only [clusterInner, hD, hy, Complex.conj_ofReal] at e₁ e₂
    rw [← he]
    exact ⟨e₁, by simpa only [mul_comm] using e₂⟩
  have hd := scalar 2 0 rfl (by decide)
  exact (((hd.1.add hb hd.2).add hb (scalar 1 1 rfl le_rfl).2).add hb
    (hc.add hb hc)).flux hb θ (gain_pair hb θ)
end
end Auxiliary833

open Auxiliary833 Auxiliary833.Box
open Auxiliary2965 (Site Config size)
universe u

theorem twice_volume_marked_ratio_flow_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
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
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
    (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let ratio (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Φ β < ⊤ ∧ Integrable (fun q => conj (ZX 1 q.1) * contactOperator L β (ZX 1) q.1)
      (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β + (1 + 2 * vRate L β) * ratio β =
      ((1 + vRate L β / 3) * (markedKernelHat L β θ).re +
        2 * (inner (ZX 1) (contactOperator L β (ZX 1))).re + e₂) / phi L β θ ^ 2 := by
  intro X Z D ZX inner f₂ f₃ e₂ Φ ratio
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb)
  obtain ⟨_, hmean, _, _, hv, _⟩ := h_moment_generator L hL β hβ
  have hg := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  let T := flowG L β * chiReal L β
  let S (b : ℝ) := chiReal L b * zetaReal L b ^ 2
  let p (b : ℝ) := phi L b.toNNReal θ
  have ht : 0 < T := mul_pos hg hχ
  have hs : 0 < S β := mul_pos hχ (sq_pos_of_pos hζ)
  have hphi := phi_bounds hL hβ θ
  have hp : 0 < p β := by
    simpa only [p, Real.toNNReal_coe] using hphi.2.2.1.trans_le hphi.2.2.2
  have he₂ : (fun A => W L β θ 2 A * D 1 A - 1 * W L β θ 2 A) = f₂ := by
    funext A; simp only [f₂, W, Z, X]; ring
  have he₃ : (fun A => W L β θ 1 A * D 2 A - (1 + vRate L β / 3) * W L β θ 1 A) = f₃ := by
    funext A; simp only [f₃, W, Z, X]; ring
  have h₂ := correction hL hβ hg θ 2 1 1
  have h₃ := correction hL hβ hg θ 1 2 (1 + vRate L β / 3)
  dsimp only at h₂ h₃
  rw [he₂] at h₂
  rw [he₃] at h₃
  have hr := residual hL hβ θ
  have hi := cross_int hβ θ 1 (contactOperator L β (ZX 1)) _ (fun A =>
    (contact_power hL hβ hg 1 le_rfl (mark_norm_le θ) A).2)
  refine ⟨?_, ?_, hr.1, ?_, hi.2, ?_⟩
  · rw [← he₂]; exact h₂.1
  · rw [← he₃]; exact h₃.1
  · have hfin := square_fin hβ (Mbound hβ 1 (mark_norm_le θ))
    have he (A : Set Site) : (‖M L β 1 X A‖₊ : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (Z A ^ 2 * ‖X A‖ ^ 2) := by
      change ‖M L β 1 X A‖ₑ ^ 2 = _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), M, pow_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Zbounds hβ A).1, mul_pow]
    simp only [Φ, Real.toNNReal_coe]
    dsimp only [X, Z] at he
    simpa only [he] using hfin
  obtain ⟨b, hβb, hsub⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hw (n R : ℕ) (ω : Config) (hn : R + L ≤ n)
      (h : ∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ)) :
      cluster (Auxiliary818.window (Auxiliary818.boxSites n) ω) 0 = cluster ω 0 := by
    classical
    have he : Auxiliary818.window (Auxiliary818.boxSites n) ω =
        fun e => if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false := by
      funext e; simp only [Auxiliary818.window, Auxiliary818.mem_boxSites]
    rw [he]
    exact ((h_box_truncation L).1 n R 0 ω (by simp; omega)).2 (by simpa using h)
  have hN := phiScore_hasDerivWithinAt h_merger_generator_deriv hL hw
    (ENNReal.coe_lt_coe.mp hβb) hsub ((h_subcritical_uniform_integrability L hL b hsub).2.1 3) θ
  have hflux := flux_pairing hL hβ hg θ (by
    intro k f g cf cg hf hg'
    simp only [clusterInner, Auxiliary45.pairTerm_eq]
    exact contactOperator_self_adjoint_of_inputs h_moment_generator cluster_conditioning_indep
      hL hβ k f g cf cg hf hg')
  have hmark := mark_residual_and_kernel_identities_of_inputs
    (fun _ h _ h' => attachment_normalization h h') (fun _ _ h θ => fourier_mark_norm h θ) hL hβ θ
  have hq : volumeBiasedReal L β (W L β θ 1) = (markedKernelHat L β θ).re := by
    rw [hmark.2.2.2.2.1, Complex.ofReal_re]; unfold W; simp only [pow_one]
  have hΦ : volumeBiasedReal L β (W L β θ 2) = (Φ β).toReal := by
    rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ (W L β θ 2) (fun A => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [Φ, W, Real.toNNReal_coe]
  let r := (markRayleigh L β θ).re
  let B := (1 + vRate L β / 3) * (markedKernelHat L β θ).re +
    2 * (inner (ZX 1) (contactOperator L β (ZX 1))).re + e₂
  have hgain : latticeFlux L (phiScore θ) β =
      T * S β * (B + (2 + 2 * r) * (Φ β).toReal) := by
    dsimp only at hflux
    rw [hflux, h₂.2, h₃.2, hq, hΦ]
    dsimp only [B, e₂, inner, ZX, X, Z, T, S, r]
    erw [hr.2, hΦ]
    unfold M
    ring
  have hS := scale_derivative hb hg (Auxiliary2966.chi_derivative ht.ne').differentiableWithinAt hv 2
  simp only [Nat.cast_ofNat] at hS
  obtain ⟨_, _, _, hd, _, hd', _⟩ := h_fourier_attachment_second_evolution L hL β hβ θ
  have hσ := h_sigma_transform_eq_rayleigh L β hβ θ
  have hP : HasDerivWithinAt p (T * (r * p β - p β)) (Ici 0) β := by
    refine hd.hasDerivWithinAt.congr_deriv ?_
    beta_reduce at hd'
    rw [timeDeriv_eq _ β.coe_nonneg hb, hσ.2.1, hσ.2.2, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_iff ht.ne'] at hd'
    rw [hd', mul_comm T]
    simp only [p, Real.toNNReal_coe, r]
  have hrat := ratio_deriv ht.ne' hs.ne' hp.ne' (hN.congr_deriv hgain) hS hP
  have he : (fun t : ℝ => (Φ t).toReal) =ᶠ[𝓝[Ici 0] (β : ℝ)]
      fun t => latticeScore L (phiScore θ) t / S t := by
    have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t ht' ht0
    simpa only [Φ, S, Real.coe_toNNReal t (show 0 ≤ t from ht0)] using
      Phi_toReal_eq (β := t.toNNReal) ht' θ
  have hrat' := hrat.congr_of_eventuallyEq_of_mem
    (show ratio =ᶠ[𝓝[Ici 0] (β : ℝ)] _ from he.div (EventuallyEq.refl _ _)) β.coe_nonneg
  refine ⟨hrat'.differentiableWithinAt, ?_⟩
  change timeDeriv L ratio β + (1 + 2 * vRate L β) * ratio β = B / phi L β θ ^ 2
  rw [timeDeriv_eq _ β.coe_nonneg hb, hrat'.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)]
  have hp' : phi L β θ = p β := by simp [p]
  rw [hp', show ratio β = (Φ β).toReal / p β ^ 2 from rfl]
  have he' := he.eq_of_nhdsWithin (Set.mem_Ici.2 β.coe_nonneg)
  beta_reduce at he'
  rw [← he']
  change T * _ / T + _ = _
  field_simp
  ring
end Z6
