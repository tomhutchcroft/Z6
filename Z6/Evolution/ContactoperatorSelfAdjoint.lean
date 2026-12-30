module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import TauCeti.Analysis.Fourier.Monomial
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.ContactoperatorSelfAdjointAux2

/-! # Contact operator and the symmetric contact pair -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary45 (pairKernelTerm pairKernelTerm_zero_second pairKernel_norm_le_sq)

private theorem volumeBiased_const_mul (L : ℕ) (β : ℝ≥0)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun K => c * F K) = c * volumeBiased L β F := by
  unfold volumeBiased
  have hint :
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (c * F (cluster ω 0))
        ∂percolationMeasure L β) =
        c * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0)
          ∂percolationMeasure L β := by
    calc
      _ = ∫⁻ ω, c * (((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0))
          ∂percolationMeasure L β := by
            apply lintegral_congr
            intro ω
            ac_rfl
      _ = _ := lintegral_const_mul' c _ hc
  rw [hint]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem volumeBiased_weighted_finite (L : ℕ) (β : ℝ≥0)
    (D F : Set (Fin 6 → ℤ) → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : c < ⊤) (hD : ∀ K, D K ≤ c)
    (hF : volumeBiased L β F < ⊤) :
    volumeBiased L β (fun K => D K * F K) < ⊤ := by
  have hle : volumeBiased L β (fun K => D K * F K) ≤
      volumeBiased L β (fun K => c * F K) := by
    unfold volumeBiased
    gcongr with ω
    exact mul_le_mul_of_nonneg_right (hD (cluster ω 0)) bot_le
  rw [volumeBiased_const_mul L β c hc.ne F] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top hc hF)

private theorem covariant_norm_sq_invariant (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)) :
    (‖f ((· + z) '' K)‖₊ : ℝ≥0∞) ^ 2 = (‖f K‖₊ : ℝ≥0∞) ^ 2 := by
  rw [hf]
  have hn : ‖mFourier z θ‖₊ = 1 := by
    apply NNReal.coe_injective
    simp
  simp [hn]

private theorem integral_pair_eq_off
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hindep : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩
        closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℂ)
    (hHm : ∀ A : Finset (Fin 6 → ℤ), Measurable fun ω : Bond → Bool =>
      ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        ‖H (cluster ω 0) B.1‖ₑ ∂percolationMeasure L β) < ⊤) :
    ((∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∑' A : Finset (Fin 6 → ℤ),
        (percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal *
          ∫ ω, ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
            ∂percolationMeasure L β) ∧
      (∑' A : Finset (Fin 6 → ℤ),
        ‖((percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal : ℂ) *
          ∫ ω, ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
            ∂percolationMeasure L β‖ₑ) < ⊤ := by
  let μ := percolationMeasure L β
  let Q (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℂ :=
    ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
  let N (ω : Bond → Bool) : ℝ≥0∞ :=
    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ‖H (cluster ω 0) B.1‖ₑ
  have hpoint : (fun ω =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        H (cluster ω 0) B.1) =ᵐ[μ]
      fun ω => ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have hcoef : ((hf.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
          cluster ω 0 := hf.coe_toFinset
      rw [hcoef]
      rfl
    · intro A hA
      refine Set.indicator_of_notMem (fun h => hA ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
  have hnormpoint : ∀ᵐ ω ∂μ,
      (∑' A : Finset (Fin 6 → ℤ),
        ‖{η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω‖ₑ) ≤
        N ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q, N]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have hcoef : ((hf.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
          cluster ω 0 := hf.coe_toFinset
      rw [hcoef]
      exact eNorm_tsum_le_tsum_eNorm
    · intro A hA
      have hnot : ω ∉ {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by
        intro h
        apply hA
        change cluster ω 0 = (A : Set (Fin 6 → ℤ)) at h
        exact (Finset.coe_inj.mp (hf.coe_toFinset.trans h).symm)
      rw [Set.indicator_of_notMem hnot, eNorm_zero]
  have hmeas (A : Finset (Fin 6 → ℤ)) :
      Measurable fun ω : Bond → Bool =>
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω :=
    (hHm A).indicator (measurableSet_cluster_eq 0 _)
  have hnormsum :
      (∑' A : Finset (Fin 6 → ℤ),
        ∫⁻ ω, ‖{η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (Q A) ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun A => (hmeas A).eNorm.aemeasurable)]
    exact ((lintegral_mono_ae hnormpoint).trans_lt hnorm).ne
  have hcond (A : Finset (Fin 6 → ℤ)) :
      (∫ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (Q A) ω ∂μ) =
      (μ {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal * ∫ ω, Q A ω ∂μ := by
    have hQ : ∀ ω, Q A (closeAt A ω) = Q A ω := by
      intro ω
      change (∑' B : clustersOff A (closeAt A ω), H (A : Set (Fin 6 → ℤ)) B.1) =
        ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
      rw [Auxiliary45.clustersOff_closeAt]
    let E : Set (Bond → Bool) := {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}
    calc
      (∫ ω, E.indicator (Q A) ω ∂μ) = ∫ ω in E, Q A ω ∂μ :=
        integral_indicator (measurableSet_cluster_eq 0 _)
      _ = ∫ ω in E, Q A (closeAt A ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (hQ ω).symm
      _ = (μ E).toReal * ∫ ω, Q A (closeAt A ω) ∂μ :=
        Auxiliary45.integral_cluster_event_closeAt L β A 0 (hindep A) (Q A) (hHm A)
      _ = (μ E).toReal * ∫ ω, Q A ω ∂μ := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall hQ)
  constructor
  · rw [integral_congr_ae hpoint,
      integral_tsum (fun A => (hmeas A).aestronglyMeasurable) hnormsum]
    exact tsum_congr hcond
  · apply lt_top_iff_ne_top.mpr
    apply ne_top_of_le_ne_top hnormsum
    apply tsum_le_tsum
    intro A
    change ‖(μ {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal *
      ∫ ω, Q A ω ∂μ‖ₑ ≤
      ∫⁻ ω, ‖{η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (Q A) ω‖ₑ ∂μ
    rw [← hcond A]
    exact eNorm_integral_le_lintegral_eNorm _

private theorem pairInner_eq_bracket
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hindep : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩
        closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤) :
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, Auxiliary45.pairTerm L f g A B.1) := by
  let H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℂ := fun A B =>
    (((B.encard : ℝ≥0∞).toReal : ℂ)) * pairKernelTerm L f g A B
  have hHm (A : Finset (Fin 6 → ℤ)) : Measurable fun ω : Bond → Bool =>
      ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1 := by
    apply Auxiliary45.measurable_tsum_clustersOff_complex A (H (A : Set (Fin 6 → ℤ)))
    intro B hB
    simp [H, pairKernelTerm_zero_second L f g _ B hB]
  have hHnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        ‖H (cluster ω 0) B.1‖ₑ ∂percolationMeasure L β) < ⊤ := by
    have hle : (∫⁻ ω,
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          ‖H (cluster ω 0) B.1‖ₑ ∂percolationMeasure L β) ≤
        ∫⁻ ω,
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
            (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
            ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply tsum_le_tsum
      intro B
      have hreal : ‖(((B.1.encard : ℝ≥0∞).toReal : ℂ))‖ₑ =
          ENNReal.ofReal (B.1.encard : ℝ≥0∞).toReal := by
        calc
          _ = ‖(B.1.encard : ℝ≥0∞).toReal‖ₑ := by
            simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
          _ = _ := Real.eNorm_of_nonneg ENNReal.toReal_nonneg
      simp only [H, eNorm_mul, hreal]
      exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le bot_le
    exact hle.trans_lt hnorm
  have hpairlaw := integral_pair_eq_off hβ
    hindep H hHm hHnorm
  have hbracket := Auxiliary45.rootBracketComplex_pairTerm_eq_row hβ f g
  let R : Set (Fin 6 → ℤ) → ℂ := finLift fun A =>
    ∫ ω, ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
      ∂percolationMeasure L β
  have hRnorm : (∫⁻ ω, ‖R (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤ := by
    rw [lintegral_comp_cluster_eq_tsum hβ (fun K => ‖R K‖ₑ)]
    have hterm (A : Finset (Fin 6 → ℤ)) :
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ‖R (A : Set (Fin 6 → ℤ))‖ₑ =
        ‖((percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal : ℂ) *
          ∫ ω, ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
            ∂percolationMeasure L β‖ₑ := by
      simp only [R, finLift_coe]
      simp only [eNorm_mul]
      have hμ : percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ≠ ⊤ := by
        exact measure_ne_top _ _
      have hreal : ‖((percolationMeasure L β {ω | cluster ω 0 =
          (A : Set (Fin 6 → ℤ))}).toReal : ℂ)‖ₑ =
          percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} := by
        calc
          _ = ‖(percolationMeasure L β {ω | cluster ω 0 =
              (A : Set (Fin 6 → ℤ))}).toReal‖ₑ := by
                simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
          _ = ENNReal.ofReal (percolationMeasure L β {ω | cluster ω 0 =
              (A : Set (Fin 6 → ℤ))}).toReal :=
                Real.eNorm_of_nonneg ENNReal.toReal_nonneg
          _ = _ := ENNReal.ofReal_toReal hμ
      rw [hreal]
    simpa only [hterm] using hpairlaw.2
  have hbridge :
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫ ω, R (cluster ω 0) ∂percolationMeasure L β := by
    rw [hpairlaw.1, Auxiliary45.integral_comp_cluster_eq_tsum_complex hβ R hRnorm]
    exact tsum_congr fun A => by simp only [R, finLift_coe]
  have hrow (A : Finset (Fin 6 → ℤ)) :
      R (A : Set (Fin 6 → ℤ)) = conj (f (A : Set (Fin 6 → ℤ))) *
        ∫ ω, ∑' B : clustersOff A ω,
          (((B.1.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B.1).toReal : ℂ)) *
            g B.1 ∂percolationMeasure L β := by
    rw [show R (A : Set (Fin 6 → ℤ)) =
        ∫ ω, ∑' B : clustersOff A ω, H (A : Set (Fin 6 → ℤ)) B.1
          ∂percolationMeasure L β from finLift_coe _ A]
    calc
      _ = ∫ ω, ∑' B : clustersOff A ω,
            conj (f (A : Set (Fin 6 → ℤ))) *
              ((((B.1.encard : ℝ≥0∞).toReal : ℂ) *
                ((mergeRate L A B.1).toReal : ℂ)) * g B.1)
            ∂percolationMeasure L β := by
              apply integral_congr_ae
              filter_upwards [] with ω
              apply tsum_congr
              intro B
              by_cases hB : B.1.Finite
              · simp only [H, pairKernelTerm]
                rw [ite_eq_left (show (A : Set (Fin 6 → ℤ)).Finite ∧ B.1.Finite from
                  ⟨A.finite_toSet, hB⟩)]
                ring
              · have htop : B.1.encard = ⊤ := Set.encard_eq_top_iff.mpr hB
                simp [H, pairKernelTerm, hB, htop]
      _ = _ := by simp_rw [tsum_mul_left, integral_const_mul]
  have hRcontact : ∀ᵐ ω ∂percolationMeasure L β,
      R (cluster ω 0) =
        ((flowG L β * chiReal L β : ℝ) : ℂ) *
          (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
            (conj (f (cluster ω 0)) * contactOperator L β g (cluster ω 0)) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hfroot : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    have hcard : 0 < hfroot.toFinset.card := by
      apply Finset.card_pos.mpr
      exact ⟨0, by simpa using (mem_cluster_self ω 0)⟩
    have hden : (((flowG L β * chiReal L β * hfroot.toFinset.card : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt (mul_pos (mul_pos hG hχ) (by exact_mod_cast hcard)))
    have hcoef : ((hfroot.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
        cluster ω 0 := hfroot.coe_toFinset
    rw [← hcoef, hrow hfroot.toFinset]
    simp only [contactOperator, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    field_simp
    push_cast
    ring
  have hRint : (∫ ω, R (cluster ω 0) ∂percolationMeasure L β) =
      ((flowG L β * chiReal L β : ℝ) : ℂ) *
        ∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
          (conj (f (cluster ω 0)) * contactOperator L β g (cluster ω 0))
          ∂percolationMeasure L β := by
    rw [integral_congr_ae hRcontact]
    simp only [mul_assoc, integral_const_mul]
  rw [volumeBiasedComplex, hbracket, hbridge, hRint]
  have hden : ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (mul_pos hG (pow_pos hχ 2)))
  have hchi : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
  field_simp
  push_cast
  ring

set_option linter.unusedVariables false in
/-- sec:foundations -/
theorem contactOperator_self_adjoint_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
    (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (((A.encard : ℝ≥0∞).toReal : ℂ) *
                ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                ((mergeRate L A B).toReal : ℂ)) *
              (conj (f A) * g B)) := by
  obtain ⟨_, hmean, hfirst, hsecond, _, _⟩ := h_moment_generator L hL β hβ
  have hG : 0 < flowG L β := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hD1 := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  let Ff : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2
  let Fg : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2
  let c : ℝ≥0∞ := ENNReal.ofReal ((flowG L β)⁻¹)
  have hDc : ∀ K, ENNReal.ofReal (finLift (attachRate L β 1) K) ≤ c := by
    intro K
    exact ENNReal.ofReal_le_ofReal (hD1 K).2
  have hfirst_f : rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * Ff A) < ⊤ := by
    rw [hfirst Ff]
    exact ENNReal.mul_lt_top (by simp)
      (volumeBiased_weighted_finite L β _ Ff c ENNReal.ofReal_lt_top hDc hf2)
  have hsecond_g : rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * Fg B.1) < ⊤ := by
    rw [hsecond Fg (covariant_norm_sq_invariant θ g hg)]
    exact ENNReal.mul_lt_top (by simp)
      (volumeBiased_weighted_finite L β _ Fg c ENNReal.ofReal_lt_top hDc hg2)
  have hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤ := by
    have hle : (∫⁻ ω,
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
          ∂percolationMeasure L β) ≤
        ∫⁻ ω,
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
            ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
              (Ff (cluster ω 0) + Fg B.1) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply tsum_le_tsum
      intro B
      calc
        _ ≤ (B.1.encard : ℝ≥0∞) * (mergeRate L (cluster ω 0) B.1 *
            (Ff (cluster ω 0) + Fg B.1)) := by
              exact mul_le_mul_of_nonneg_left
                (pairKernel_norm_le_sq L f g (cluster ω 0) B.1) bot_le
        _ = _ := by ac_rfl
    rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun A B => Ff A + Fg B)] at hle
    have hsum : rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * Ff A +
            ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * Fg B.1)) < ⊤ := by
      rw [Auxiliary45.rootBracket_pair_add hβ
        (fun A B => ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B) * Ff A)
        (fun A B => ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B) * Fg B)]
      exact ENNReal.add_lt_top.mpr ⟨hfirst_f, hsecond_g⟩
    exact hle.trans_lt (by simpa only [mul_add] using hsum)
  have hindep (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)) (hE : MeasurableSet E) :=
    h_cluster_conditioning_indep L β A 0 E hE
  have hpairInner := pairInner_eq_bracket hβ hG hχ hindep f g hnorm
  have hswapNorm := Auxiliary45.pairKernel_norm_swap θ f g hf hg hnorm
  have hswapInner := pairInner_eq_bracket hβ hG hχ hindep g f hswapNorm
  have hright_conj : volumeBiasedComplex L β
      (fun _ K => conj (contactOperator L β f K) * g K) =
      conj (volumeBiasedComplex L β
        (fun _ K => conj (g K) * contactOperator L β f K)) := by
    simpa [mul_comm] using Auxiliary45.volumeBiasedComplex_conj L β
      (fun _ K => conj (g K) * contactOperator L β f K)
  constructor
  · rw [hright_conj, hpairInner, hswapInner, map_mul, map_inv₀, Complex.conj_ofReal,
      Auxiliary45.rootBracketComplex_pairTerm_hermitian hβ θ f g hf hg hnorm]
  · simpa only [Auxiliary45.pairTerm_eq] using hpairInner

end Z6

end
