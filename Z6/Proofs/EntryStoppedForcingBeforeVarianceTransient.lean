module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.DeficitPositivity
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryStoppedForcingBeforeVarianceTransientAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-! # Forcing on the stopped interval during the variance transient -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary612

private theorem forcing_arithmetic {j R Cstar CV CL CG η1 η2 var cov dG dV dS g FV FS Γ den : ℝ}
    (hj : 0 < j) (hR : 1 ≤ R) (hB : 0 < Cstar) (hCV : 0 < CV) (hCL : 0 < CL)
    (hCG : 0 ≤ CG) (hjR₂ : j * R ^ 2 ≤ 1) (hη1 : 0 ≤ η1) (hη2 : 0 ≤ η2)
    (hη₁ : η1 ≤ Cstar * j ^ 2 * R ^ 2) (hη₂ : η2 ≤ Cstar * j ^ 2 * R ^ 4)
    (hvar0 : 0 ≤ var) (hvar : var ≤ CV * Real.sqrt η1)
    (hcov : |cov| ≤ Real.sqrt (η1 * η2))
    (hdG : 0 ≤ dG) (hdV : 0 ≤ dV) (hdS : 0 ≤ dS) (hLsum : dG + dV + dS ≤ CL * j)
    (hg : g = 2 * η1 - dG) (hv : FV = 6 * var + 6 * cov - dV)
    (hsf : FS = Γ / den - dS) (hden : 0 ≤ den) (hΓ : |Γ| / den ≤ CG * j * R) :
    let C := 1 + 8 * Cstar + 2 * CL + 6 * CV * Real.sqrt Cstar + CG
    |g| ≤ C * j ∧ |FV| + |FS| ≤ C * j * R := by
  intro C
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hdG' : dG ≤ CL * j := by linarith only [hLsum, hdV, hdS]
  have hdVS : dV + dS ≤ CL * j := by linarith only [hLsum, hdG]
  have hrη : Real.sqrt η1 ≤ Real.sqrt Cstar * j * R := by
    refine (Real.sqrt_le_sqrt hη₁).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hRpos.le, Real.sqrt_mul hB.le,
      Real.sqrt_sq hj.le]
  have hrcov : Real.sqrt (η1 * η2) ≤ Cstar * j * R := by
    refine (Real.sqrt_le_sqrt (mul_le_mul hη₁ hη₂ hη2 (by positivity))).trans ?_
    rw [show Cstar * j ^ 2 * R ^ 2 * (Cstar * j ^ 2 * R ^ 4) =
      (Cstar * j ^ 2 * R ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    calc
      _ = (Cstar * j * R) * (j * R ^ 2) := by ring
      _ ≤ (Cstar * j * R) * 1 := mul_le_mul_of_nonneg_left hjR₂ (by positivity)
      _ = _ := mul_one _
  constructor
  · have hη₁' : η1 ≤ Cstar * j := by
      refine hη₁.trans ?_
      calc
        _ = (Cstar * j) * (j * R ^ 2) := by ring
        _ ≤ (Cstar * j) * 1 := mul_le_mul_of_nonneg_left hjR₂ (by positivity)
        _ = _ := mul_one _
    rw [hg]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * η1), abs_of_nonneg hdG]
    refine (add_le_add (mul_le_mul_of_nonneg_left hη₁' (by norm_num)) hdG').trans ?_
    rw [← mul_assoc, ← add_mul]
    gcongr
    dsimp only [C]
    linarith only [hB.le, hCL.le, hCG, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hCV.le) (Real.sqrt_nonneg Cstar)]
  · have hv' : |FV| ≤ 6 * (CV * (Real.sqrt Cstar * j * R)) + 6 * (Cstar * j * R) + dV := by
      rw [hv]
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg hdV)))
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hvar0), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (hvar.trans (mul_le_mul_of_nonneg_left hrη hCV.le)) (by norm_num))
        (mul_le_mul_of_nonneg_left (hcov.trans hrcov) (by norm_num))
    have hfs' : |FS| ≤ (CG) * j * R + dS := by
      rw [hsf]
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg hdS)))
      rwa [abs_div, abs_of_nonneg hden]
    have hLoss : CL * j ≤ CL * j * R := le_mul_of_one_le_right (by positivity) hR
    calc
      _ ≤ 6 * (CV * (Real.sqrt Cstar * j * R)) + 6 * (Cstar * j * R) +
        (CG) * j * R + (dV + dS) := by linarith only [hv', hfs']
      _ ≤ 6 * (CV * (Real.sqrt Cstar * j * R)) + 6 * (Cstar * j * R) +
        (CG) * j * R + CL * j * R := add_le_add_right (hdVS.trans hLoss) _
      _ = (6 * CV * Real.sqrt Cstar + 6 * Cstar + CG + CL) * j * R := by ring
      _ ≤ C * j * R := by gcongr; dsimp only [C]; linarith only [hB.le, hCL.le]

private theorem stopped_scales {L : ℕ} {β : ℝ≥0} {ε : ℝ} (hε : ε ≤ 1 / 10)
    (hq : 0 < entryQJ L) (hχ : 0 < chiReal L β)
    (hstop : |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) :
    1 / 2 ≤ flowG L β ∧ 1 / 2 ≤ flowV L β ∧
      1 / 2 * entryQJ L * chiReal L β ≤ xiSqReal L β ∧
      xiSqReal L β ≤ 2 * entryQJ L * chiReal L β := by
  have hg := abs_nonneg (flowG L β - 1)
  have hv := abs_nonneg (flowV L β - 1)
  have hs := abs_nonneg (flowS L β / entryQJ L - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [neg_abs_le (flowG L β - 1), hv, hs, hstop, hε]
  · linarith only [neg_abs_le (flowV L β - 1), hg, hs, hstop, hε]
  · have h : 1 / 2 ≤ flowS L β / entryQJ L := by
      linarith only [neg_abs_le (flowS L β / entryQJ L - 1), hg, hv, hstop, hε]
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).mp h) hχ.le).trans_eq
      (div_mul_cancel₀ _ hχ.ne')
  · have h : flowS L β / entryQJ L ≤ 2 := by
      linarith only [le_abs_self (flowS L β / entryQJ L - 1), hg, hv, hstop, hε]
    exact (div_mul_cancel₀ _ hχ.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp h) hχ.le)

private theorem volume_loss_nonneg {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 ≤ lossQ L β ∧
      0 ≤ clusterAverageReal L β (finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) := by
  obtain ⟨_, _, _, hdef, _, _, _, _, hQ⟩ := deficit_positivity hL hβ
  refine ⟨hQ, integral_nonneg fun ω => div_nonneg ?_ ENNReal.toReal_nonneg⟩
  unfold finLift
  split_ifs with hfin
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hdef _ 1 1 le_rfl le_rfl))
      (hdef _ 1 2 le_rfl (by decide))
  · exact le_rfl

private theorem secondBiasedVar_nonneg {L : ℕ} {β : ℝ≥0} (f : Finset (Fin 6 → ℤ) → ℝ) :
    0 ≤ secondBiasedVar L β f := by
  unfold secondBiasedVar secondBiasedMean clusterAverageReal
  refine div_nonneg (integral_nonneg fun ω =>
    div_nonneg (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) ?_) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  unfold finLift
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem fourth_at_correlation_scale {L : ℕ} {β : ℝ≥0} {a M : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ entryQJ L) (hχ : 0 ≤ chiReal L β)
    (hξlo : 1 / 2 * entryQJ L * chiReal L β ≤ xiSqReal L β)
    (ha : a ≤ M * (entryQJ L * chiReal L β) ^ 2) :
    a ≤ (4 * M) * corrLength L β ^ 4 := by
  have hx : entryQJ L * chiReal L β ≤ 2 * xiSqReal L β := by linarith only [hξlo]
  have hs : (entryQJ L * chiReal L β) ^ 2 ≤ 4 * xiSqReal L β ^ 2 := by
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (mul_nonneg hq hχ) hx 2
  have he : corrLength L β ^ 4 = xiSqReal L β ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, corrLength_sq]
  calc
    _ ≤ M * (entryQJ L * chiReal L β) ^ 2 := ha
    _ ≤ M * (4 * xiSqReal L β ^ 2) := mul_le_mul_of_nonneg_left hs hM
    _ = _ := by rw [he]; ring

set_option linter.unusedVariables false in
theorem entry_stopped_forcing_before_variance_transient_of_inputs
    (h_entry_coarse_volume_variance_terms : ∀ (c₀ : ℝ) (hc₀ : 0 < c₀),
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        c₀ ≤ flowV L β →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ 2) →
        let D₁ := finLift (attachRate L β 1)
        let D₂ := finLift (attachRate L β 2)
        let Z := normalizedVolume L β
        let var := secondBiasedVar L β (attachRate L β 1)
        let EZ2 := volumeBiasedReal L β (fun A => Z A ^ 2)
        let En4 := volumeBiasedReal L β (fun A => (D₁ A - 1) ^ 4)
        let EZn2 := volumeBiasedReal L β (fun A => Z A * (D₁ A - 1) ^ 2)
        eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
        Integrable (fun p => Z p.1 ^ 2) (rootedLaw L β) ∧
        Integrable (fun p => (D₁ p.1 - 1) ^ 4) (rootedLaw L β) ∧
        Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
        Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
          (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
        var ≤ EZn2 ∧ EZn2 ≤ Real.sqrt EZ2 * Real.sqrt En4 ∧
        EZ2 ≤ 3 / flowV L β ^ 2 ∧ var ≤ C * Real.sqrt (eta1 L β).toReal ∧
        |vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤
          Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal))
    (h_entry_coarse_spatial_curvature : ∀ (C₀ : ℝ) (hC₀ : 0 < C₀),
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β →
        (β : ℝ≥0∞) < criticalIntensity L →
        let G := flowG L β
        let χ := chiReal L β
        let ξ2 := xiSqReal L β
        let F := markProfileF L β
        let gammaTerm := finLift fun A =>
          ((attachMoment L β A 1).toReal - G * χ * A.card) *
            ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2
        let Γ := 4 * clusterAverageReal L β gammaTerm
        1 / 2 ≤ G →
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
        twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
        sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
        (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
        0 < ξ2 ∧
        Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        ContDiff ℝ 4 F ∧ (∀ w, |iteratedDeriv 4 F w| ≤ C) ∧
        (∀ w, |F w| ≤ C * entryJ L ^ 2) ∧
        |iteratedDeriv 2 F 0| ≤ C * entryJ L ∧
        |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L)
    (h_exact_forcing_identities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_entry_positive_tree_contractions : ∀ (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀),
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let τ3 := τ ⋆ᵣ₊ τ2
        let K2 := J ⋆ᵣ₊ τ2
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let χ := chiReal L β
        let G := flowG L β
        let ξ2 := xiSqReal L β
        let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2
        let q₂ := clusterAverageReal L β D₂
        let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
        let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
        let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
        lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        interactionSquareDiagram L β < ⊤ ∧ ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
        scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
        volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
          24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal ∧
        (let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
        ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
          0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal) ∧
        (
        c₀ ≤ G → c₀ ≤ flowV L β →
        c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
          ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
          ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
        0 < ξ2 ∧ Summable wR ∧
        scalarLoss / (G ^ 2 * χ ^ 3) +
          volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
          (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L))
    (h_entry_stopped_variance_bounds_before_and_after_transient :
      ∃ εmax C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
      ∃ Cearly K : ℝ, 0 < Cearly ∧ 0 < K ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ T →
        let j := entryJ L
        let R := entryR L
        let τ := twoPoint L β
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z
        let A := ⨆ θ, markVariance L β θ
        H ≤ ENNReal.ofReal (Cearly * j * (1 + flowTime L β)) ∧
        A ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 4) ∧
        (te + K * R ≤ flowTime L β →
          A + eta1 L β ≤ ENNReal.ofReal (C * j ^ 2) ∧
          eta2 L β ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)))
    (h_entry_stopped_volume_and_spatial_moments :
      ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
      ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ T →
        let j := entryJ L
        let scale := entryQJ L * chiReal L β
        let μ := normalizedTwoPoint L β
        let Z := normalizedVolume L β
        let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
        let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
          (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
            ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
        let Ji (i : Fin 6) (n : ℕ) :=
          (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
            ((2 * n).factorial * scale ^ n)
        let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
          ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
            ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
        0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
        twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
        DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
        timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
        (∀ i : Fin 6,
          Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
          U i m β ≤ Cmk ∧
          (1 ≤ m →
            U i m 0 = 0 ∧
            (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
              Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
            DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
            timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
              (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
                if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
        (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
          ENNReal.ofReal C ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
        (1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk)
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
      ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
      ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C > (0 : ℝ),
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
        let τ := twoPoint L β
        let χ := chiReal L β
        let j := entryJ L
        let qJ := entryQJ L
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L γ → chiReal L γ ≤ χ →
          1 / 2 ≤ flowG L γ ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
          twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
          stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
        (let K1 := J ⋆ᵣ₊ τ
         let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
         let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
         (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
         (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
         (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
         (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
         (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
         0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (h_entry_coarse_bootstrap_setup :
      ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
      ∀ Cstar : ℝ, Cmin ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
          ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
        let T := sInf (insert (entryS0 L) exits)
        (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
        0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
        stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
        stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
        |gRate L βe| ≤ Cg * entryJ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
    :
    ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 2) →
      eta2 L β ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 4) →
      let χ := chiReal L β
      let G := flowG L β
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      |gRate L β| ≤ C * j ∧ |FV| + |FS| ≤ C * j * R := by
  obtain ⟨εv, Cvlate, hεv, hεvmax, hCvlate, variance⟩ :=
    h_entry_stopped_variance_bounds_before_and_after_transient
  obtain ⟨εm, Cm, cm, hεm, _, hCm, _, moments⟩ := h_entry_stopped_volume_and_spatial_moments
  obtain ⟨εd, Cd, hεd, _, hCd, dyadic⟩ := h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨εb, Cg, Cmin, hεb, _, _, _, setup⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨CV, hCV, volume⟩ := h_entry_coarse_volume_variance_terms (1/2) (by norm_num)
  obtain ⟨Cmk, _, moment⟩ := moments 1 1
  obtain ⟨Cs, hCs, sigma⟩ := transient_moment_bounds Cm hCm
  let D := max 1 (4 * max Cm Cs)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let Dlate := max D Cvlate
  have hDlate : 0 < Dlate := hD.trans_le (le_max_left _ _)
  obtain ⟨CC, hCC, curvature⟩ := h_entry_coarse_spatial_curvature Dlate hDlate
  obtain ⟨Ca, hCa, dyadicA⟩ := dyadic 1 1 2 2 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Cb, hCb, dyadicB⟩ := dyadic 0 2 1 3 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let ε := min εv (min εm (min εd εb))
  have hε : 0 < ε := lt_min hεv (lt_min hεm (lt_min hεd hεb))
  refine ⟨ε, hε, (min_le_left _ _).trans hεvmax, ?_⟩
  intro ε₀ Cstar hε₀ hε₀le hCstar
  have hε₀v : ε₀ ≤ εv := hε₀le.trans (min_le_left _ _)
  have hε₀m : ε₀ ≤ εm := hε₀le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀d : ε₀ ≤ εd := hε₀le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀b : ε₀ ≤ εb := hε₀le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Kstar := max 1 Cstar
  let Dloss := max 2 (max Kstar (max (Ca * Kstar ^ 2) (Cb * Kstar ^ 2)))
  have hDloss : 0 < Dloss := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  obtain ⟨CL, hCL, losses⟩ := h_entry_positive_tree_contractions (1/2) Dloss (by norm_num) hDloss
  obtain ⟨CT, hCT, transient⟩ := gamma_transient D Cstar hD hCstar
  obtain ⟨Ce, K, _, _, Lv, _, vAt⟩ := variance ε₀ Cstar hε₀ hε₀v hCstar
  obtain ⟨Lm, _, mAt⟩ := moment ε₀ Cstar hε₀ hε₀m hCstar
  obtain ⟨La, _, aAt⟩ := dyadicA ε₀ Kstar hε₀ hε₀d (le_max_left _ _)
  obtain ⟨Lb, _, bAt⟩ := dyadicB ε₀ Kstar hε₀ hε₀d (le_max_left _ _)
  obtain ⟨Linit, _, initAt⟩ := setup ε₀ hε₀ hε₀b Cmin le_rfl
  have hsmall := (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four 1).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨Ls, hs⟩ := eventually_atTop.1 hsmall
  let C := 1 + 8 * Cstar + 2 * CL + 6 * CV * Real.sqrt Cstar + (CC + CT)
  have hC : 0 < C := by dsimp only [C]; positivity
  let L₀ := max 1 (max Lv (max Lm (max La (max Lb (max Linit Ls)))))
  refine ⟨C, hC, L₀, le_max_left _ _, ?_⟩
  intro L hL₀
  have hL : 1 ≤ L := (le_max_left _ _).trans hL₀
  have hLv : Lv ≤ L := by dsimp only [L₀] at hL₀; omega
  have hLm : Lm ≤ L := by dsimp only [L₀] at hL₀; omega
  have hLa : La ≤ L := by dsimp only [L₀] at hL₀; omega
  have hLb : Lb ≤ L := by dsimp only [L₀] at hL₀; omega
  have hLinit : Linit ≤ L := by dsimp only [L₀] at hL₀; omega
  have hLs : Ls ≤ L := by dsimp only [L₀] at hL₀; omega
  have hsmallL : entryJ L * entryR L ^ 4 ≤ 1 := by
    simpa only [one_mul] using (show 1 * (entryJ L * entryR L ^ 4) < 1 from hs L hLs).le
  intro βe te J K4 stop₁ stop₂ stop₃ good T hte hT history β hβ hbte hbT j R hA heta₂
    χ G m₂ s₂ FV FS
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hχ : 0 < χ := chiReal_pos hβr
  have hχ₁ : 1 ≤ chiReal L β := one_le_chiReal hβr
  have hj : 0 < j := entryJ_pos hL
  have hR : 1 ≤ R := one_le_entryR hL
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hR₂ : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hjR₂ : j * R ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hR₂ hj.le).trans hsmallL
  have hinit := initAt L hLinit
  have htepos : 0 < te := hinit.2.1
  have hq : 0 < entryQJ L := hinit.2.2.2.2.1
  have hβ0 : 0 < β := NNReal.coe_pos.mp
    (Auxiliary755.pos_of_flowTime_pos β.coe_nonneg (htepos.trans_le hbte))
  have hgood := history β hβ hbte hbT
  have hstop : |G - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε₀ := hgood.1
  have hεsmall : ε₀ ≤ 1 / 10 := hε₀v.trans hεvmax
  obtain ⟨hGlo, hVlo, hξlo, hξhi₀⟩ := stopped_scales hεsmall hq hχ hstop
  have hG : 0 < G := (by norm_num : (0 : ℝ) < 1/2).trans_le hGlo
  have hξhi : xiSqReal L β ≤ Dloss * entryQJ L * χ :=
    hξhi₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le) hχ.le)
  have hξ : 0 < xiSqReal L β := lt_of_lt_of_le (by positivity) hξlo
  have hhistK (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (he : te ≤ flowTime L b) (ht : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧ stop₃ b ≤ ENNReal.ofReal (Kstar * j * chiReal L b) := by
    obtain ⟨h₁, h₂, h₃⟩ := history b hb he ht
    exact ⟨h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal (by
      have := chiReal_pos (β := (b : ℝ)) (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)
      gcongr
      exact le_max_right _ _))⟩
  -- The two dyadic products are K₂² and τ times the three-step kernel with two J factors.
  have ha := (aAt L hLa T hte hT hhistK β hβ hχ₁ hbT).2.2.1 (by norm_num)
  have hb := (bAt L hLb T hte hT hhistK β hβ hχ₁ hbT).2.2.1 (by norm_num)
  let τ := twoPoint L β
  let τ2 := τ ⋆ᵣ₊ τ
  let τ3 := τ ⋆ᵣ₊ τ2
  let K2 := J ⋆ᵣ₊ τ2
  have hwa : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
      ENNReal.ofReal (Dloss * j * entryQJ L * χ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (Ca * Kstar ^ 2 * j * entryQJ L * χ ^ 2) := by
        change (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z * K2 z) ≤
          ENNReal.ofReal (Ca * Kstar ^ 2 * j * entryQJ L ^ 1 * χ ^ 2) at ha
        simpa only [pow_one, pow_two, mul_assoc] using ha
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hj.le)
          hq.le) (sq_nonneg χ))
  have hwb : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z *
        ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤ ENNReal.ofReal (Dloss * j * entryQJ L * χ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (Cb * Kstar ^ 2 * j * entryQJ L * χ ^ 2) := by
        have h := hb
        change (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * (Auxiliary523.atm ⋆ᵣ₊ τ) z *
          ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤ _ at h
        simpa only [Auxiliary523.atm_conv, pow_one, show (1 + 3 + 1 - 3 : ℕ) = 2 by decide] using h
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hj.le)
          hq.le) (sq_nonneg χ))
  have hsq : stop₃ β ≤ ENNReal.ofReal (Dloss * j * χ) := by
    refine (hhistK β hβ hbte hbT).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨_, _, _, _, _, _, _, _, hRposz, hnorm⟩ := losses L hL β hβ
  obtain ⟨_, _, hLsum⟩ := hnorm hGlo hVlo hξlo hξhi hsq hwa hwb
  let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
    boundaryDeficit L β A 1 2
  let dG := ((lossP L β).toReal + 2 * lossQ L β) / (G ^ 2 * χ ^ 3)
  let dV := (3 * (lossP2 L β).toReal + 6 * clusterAverageReal L β D₂) /
    (G ^ 2 * χ ^ 3 * zetaReal L β)
  let dS := (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
    (G ^ 2 * χ ^ 3 * xiSqReal L β)
  change dG + dV + dS ≤ CL * j at hLsum
  obtain ⟨hQ, hq₂⟩ := volume_loss_nonneg hL hβ
  have hdG : 0 ≤ dG := div_nonneg
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) hQ)) (by positivity)
  have hdV : 0 ≤ dV := div_nonneg
    (add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (mul_nonneg (by norm_num) hq₂))
    (mul_nonneg (by positivity) ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_zetaReal hβr)))
  have hdS : 0 ≤ dS := div_nonneg
    (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hRposz z).2.2.1) (by positivity)
  have hη₁ := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ Cstar * j ^ 2 * R ^ 2)
    (show eta1 L β ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 2) from by
      rw [← eta1_at_zero hL hβ]
      exact (le_iSup (markVariance L β) 0).trans hA)
  have hη₂ := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ Cstar * j ^ 2 * R ^ 4) heta₂
  have hD₁ (A : Finset (Fin 6 → ℤ)) (_ : A.Nonempty) : attachRate L β 1 A ≤ 2 := by
    refine (Auxiliary49.attachRate_one_le_inv_flowG hL hβ hG A).trans ?_
    rw [← one_div, div_le_iff₀ hG]
    linarith only [hGlo]
  obtain ⟨_, _, _, _, _, _, _, _, _, hvar, hcov⟩ := volume L hL β hβ hVlo hD₁
  obtain ⟨_, _, _, _, hμsum, hμ, _, _, _⟩ := mAt L hLm T hte hT history β hβ hbte hbT
  obtain ⟨hσsum, hσ⟩ := sigma hL hβ hGlo hμ
  have hμ' : twoPointMoment L β 4 ≤ D * corrLength L β ^ 4 :=
    (fourth_at_correlation_scale hCm.le hq.le hχ.le hξlo hμ).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_left Cm Cs) (by norm_num)).trans (le_max_right _ _))
        (by positivity))
  have hσ' : sigmaMoment L β 4 ≤ D * corrLength L β ^ 4 :=
    (fourth_at_correlation_scale hCs.le hq.le hχ.le hξlo hσ).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_right Cm Cs) (by norm_num)).trans (le_max_right _ _))
        (by positivity))
  let Γ := 4 * clusterAverageReal L β (finLift fun A =>
    ((attachMoment L β A 1).toReal - G * χ * A.card) *
      ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) - ‖attachFirstMoment L β A‖ ^ 2)
  have hΓ : |Γ| / (G ^ 2 * χ ^ 3 * xiSqReal L β) ≤ (CC + CT) * j * R := by
    -- After damping the stronger variance bound fits the coarse curvature input directly.
    by_cases htK : te + K * R ≤ flowTime L β
    · have hlate := ((vAt L hLv T hte hT history β hβ hbte hbT).2.2.2 htK).1
      have hAlate : (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Dlate * j ^ 2) :=
        (le_self_add.trans hlate).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg j)))
      have h' := (curvature L hL β hβ0 hβ hGlo hμsum
        (hμ'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hσsum
        (hσ'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hAlate).2.2.2.2.2.2
      calc
        _ ≤ CC * j := h'
        _ ≤ (CC + CT) * j := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCT.le) hj.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
    · exact (transient hL hβ0 hβ hGlo hμ' hσ' hsmallL hA).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCC.le)
          hj.le) hRpos.le)
  obtain ⟨⟨_, _, _, _, hg⟩, ⟨hm, hdm, _, _, hv⟩, ⟨hsp, hdsp, _, _, hsf⟩⟩ :=
    h_exact_forcing_identities L hL β hβ0 hβ
  change gRate L β = 2 * (eta1 L β).toReal - dG at hg
  change FV = 6 * secondBiasedVar L β (attachRate L β 1) +
    6 * vbCov L β (attachRate L β 1) (attachRate L β 2) - dV at hv
  change FS = (Γ - ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
    (G ^ 2 * χ ^ 3 * xiSqReal L β) at hsf
  have hmfin := volumeSecondMoment_lt_top hβ
  have hsfin := spatialSecondMoment_lt_top hβ
  have hmpos : 0 < m₂ β := by
    have hχreal : (0 : ℝ) < (susceptibility L β).toReal := (chiReal_coe L β) ▸ hχ
    simpa only [m₂, Real.toNNReal_coe] using hχreal.trans_le
      (ENNReal.toReal_mono hmfin.ne (susceptibility_le_volumeSecondMoment L β))
  have hspos : 0 < s₂ β := by
    simpa only [s₂, Real.toNNReal_coe] using
      ENNReal.toReal_pos (spatialSecondMoment_pos hL hβ0).ne' hsfin.ne
  refine ⟨hmfin, hsfin, hG, hχ, hmpos, hspos, hm, hsp, hdm, hdsp, ?_⟩
  exact forcing_arithmetic hj hR hCstar hCV hCL (add_nonneg hCC.le hCT.le)
    hjR₂ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hη₁ hη₂ (secondBiasedVar_nonneg _) hvar hcov
    hdG hdV hdS hLsum hg hv (by rw [hsf, sub_div]) (by positivity) hΓ

end Z6
