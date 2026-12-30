module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import TauCeti.Analysis.Fourier.Monomial

/-! # Marked transform factorized equation: contact pair bracket -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary45 (pairKernelTerm pairKernelTerm_zero_second)

namespace Auxiliary807

theorem integral_pair_eq_off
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

theorem pairInner_eq_bracket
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

end Auxiliary807
end Z6

end
