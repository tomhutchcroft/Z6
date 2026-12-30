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
import Z6.Proofs.EntryInitialSpatialScale

/-!
# Coarse early forcing

The tree contractions control the sum of the three nonnegative losses. The volume variance and
spatial curvature estimates bound the centered terms of the exact forcing identities.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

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

private theorem coarse_forcing_bound
    {j C₀ CV CS CL η₁ η₂ var cov dG dV dS g FV FS Γ den : ℝ}
    (hj : 0 < j) (hj₁ : j ≤ 1) (hC₀ : 0 < C₀) (hCV : 0 < CV)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (he₁ : η₁ ≤ C₀ * j ^ 2)
    (he₂ : η₂ ≤ C₀ * j ^ 2 * Real.log (1 / j) ^ 2)
    (hvar₀ : 0 ≤ var) (hvar : var ≤ CV * Real.sqrt η₁)
    (hcov : |cov| ≤ Real.sqrt (η₁ * η₂))
    (hdG : 0 ≤ dG) (hdV : 0 ≤ dV) (hdS : 0 ≤ dS) (hloss : dG + dV + dS ≤ CL * j)
    (hg : g = 2 * η₁ - dG) (hv : FV = 6 * var + 6 * cov - dV)
    (hs : FS = Γ / den - dS) (hden : 0 ≤ den) (hΓ : |Γ| / den ≤ CS * j) :
    |g| + |FV| + |FS| ≤ (8 * C₀ + 6 * CV * Real.sqrt C₀ + CS + CL) * j := by
  have he₁' : η₁ ≤ C₀ * j := he₁.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right hj.le hj₁) hC₀.le)
  have he₂' : η₂ ≤ C₀ := by
    have hlog := Real.log_nonneg ((one_le_div hj).mpr hj₁)
    calc
      _ ≤ C₀ * j ^ 2 * Real.log (1 / j) ^ 2 := he₂
      _ ≤ C₀ * j ^ 2 * (1 / j) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog (Real.log_le_self (by positivity)) 2) (by positivity)
      _ = C₀ := by field_simp
  have hcov' : |cov| ≤ C₀ * j := by
    refine hcov.trans ((Real.sqrt_le_sqrt (mul_le_mul he₁ he₂' hη₂ (by positivity))).trans_eq ?_)
    rw [show C₀ * j ^ 2 * C₀ = (C₀ * j) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hvar' : var ≤ CV * (Real.sqrt C₀ * j) := by
    refine hvar.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he₁).trans_eq ?_) hCV.le)
    rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq hj.le]
  have hg' : |g| ≤ 2 * η₁ + dG := by
    rw [hg]
    simpa only [abs_of_nonneg hdG, abs_of_nonneg (by positivity : 0 ≤ 2 * η₁)]
      using abs_sub (2 * η₁) dG
  have hv' : |FV| ≤ 6 * var + 6 * |cov| + dV := by
    rw [hv]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (abs_of_nonneg hdV).le)
    rw [abs_of_nonneg (by positivity : 0 ≤ 6 * var), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have hs' : |FS| ≤ CS * j + dS := by
    rw [hs]
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg hdS).le)
    rwa [abs_div, abs_of_nonneg hden]
  linarith only [hg', hv', hs', he₁', hcov', hvar', hloss]

set_option linter.unusedVariables false in
/-- The square and weighted-loop premises are the instantaneous consequences used in the positive loss
bound. F_V and F_S use the exact intensity-derivative forms of base:forcings. The fourth moments
refer to μ and the joining-pair law σ. -/
theorem entry_coarse_early_forcing_of_inputs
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
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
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
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      1 / 2 ≤ G →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
      twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
      sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
      eta2 L β ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2 * (Real.log (1 / entryJ L)) ^ 2) →
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      0 < ξ2 ∧ volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < m₂ β ∧ 0 < s₂ β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      |gRate L β| + |FV| + |FS| ≤ C * entryJ L := by
  obtain ⟨CV, hCV, volume⟩ := h_entry_coarse_volume_variance_terms c₀ hc₀
  obtain ⟨CS, hCS, curvature⟩ := h_entry_coarse_spatial_curvature C₀ hC₀
  obtain ⟨CL, hCL, losses⟩ := h_entry_positive_tree_contractions c₀ C₀ hc₀ hC₀
  refine ⟨8 * C₀ + 6 * CV * Real.sqrt C₀ + CS + CL, by positivity, ?_⟩
  intro L hL β hβ J τ τ2 τ3 K2 K4 χ G ξ2 hGlo hVlo hξlo hξhi hsq hwa hwb
    hhalf hμsum hμ hσsum hσ hA heta₂ m₂ s₂ FV FS
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβr
  have hG : 0 < G := hc₀.trans_le hGlo
  have hj := entryJ_pos hL
  have hj₁ : entryJ L ≤ 1 := by
    have hcount : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
    exact inv_le_one_of_one_le₀ hcount
  -- Positive scale from the contractions excludes the zero-intensity endpoint.
  obtain ⟨_, _, _, _, _, _, _, _, hRposz, hnorm⟩ := losses L hL β hβ
  obtain ⟨hξ, _, hLsum⟩ := hnorm hGlo hVlo hξlo hξhi hsq hwa hwb
  have hS : 0 < flowS L β := div_pos hξ hχ
  have hβ0 : 0 < β := by
    refine NNReal.coe_pos.mp (lt_of_le_of_ne β.coe_nonneg ?_)
    intro he
    rw [← he, Auxiliary519.S_zero] at hS
    exact lt_irrefl _ hS
  have hD₁ (A : Finset (Fin 6 → ℤ)) (_ : A.Nonempty) : attachRate L β 1 A ≤ 2 := by
    refine (Auxiliary49.attachRate_one_le_inv_flowG hL hβ hG A).trans ?_
    rw [← one_div, div_le_iff₀ hG]
    linarith only [hhalf]
  obtain ⟨_, _, _, _, _, _, _, _, _, hvar, hcov⟩ := volume L hL β hβ hVlo hD₁
  have hΓ := (curvature L hL β hβ0 hβ hhalf hμsum hμ hσsum hσ
    (le_add_self.trans hA)).2.2.2.2.2.2
  obtain ⟨⟨hdG, _, _, _, hg⟩, ⟨hm, hdm, _, _, hv⟩, ⟨hs, hds, _, _, hsf⟩⟩ :=
    h_exact_forcing_identities L hL β hβ0 hβ
  have hmfin := volumeSecondMoment_lt_top hβ
  have hsfin := spatialSecondMoment_lt_top hβ
  have hmpos : 0 < m₂ β := by
    have hχreal : (0 : ℝ) < (susceptibility L β).toReal := (chiReal_coe L β) ▸ hχ
    simpa only [m₂, Real.toNNReal_coe] using hχreal.trans_le
      (ENNReal.toReal_mono hmfin.ne (susceptibility_le_volumeSecondMoment L β))
  have hspos : 0 < s₂ β := by
    simpa only [s₂, Real.toNNReal_coe] using
      ENNReal.toReal_pos (spatialSecondMoment_pos hL hβ0).ne' hsfin.ne
  -- G is nonzero, so the susceptibility derivative cannot be the default zero.
  have hdχ : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β := by
    by_contra hn
    apply hG.ne'
    rw [show G = flowG L β from rfl, flowG, derivWithin_zero_of_not_differentiableWithinAt hn,
      zero_div]
  have hdV : DifferentiableWithinAt ℝ (flowV L) (Ici 0) β :=
    ((hm.self_of_nhdsWithin β.coe_nonneg).div hdχ hχ.ne').div
      (hdχ.pow 2) (pow_ne_zero 2 hχ.ne')
  have hdS : DifferentiableWithinAt ℝ (flowS L) (Ici 0) β :=
    ((hs.self_of_nhdsWithin β.coe_nonneg).div hdχ hχ.ne').div hdχ hχ.ne'
  refine ⟨hξ, hmfin, hsfin, hmpos, hspos, hdχ.log hχ.ne', hdG.log hG.ne',
    hdV.log (hc₀.trans_le hVlo).ne', hdS.log hS.ne', hm, hs, hdm, hds, ?_⟩
  -- Separate the three normalized losses as in EntryStoppedForcingBeforeVarianceTransient.
  let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
    boundaryDeficit L β A 1 2
  let dG := ((lossP L β).toReal + 2 * lossQ L β) / (G ^ 2 * χ ^ 3)
  let dV := (3 * (lossP2 L β).toReal + 6 * clusterAverageReal L β D₂) /
    (G ^ 2 * χ ^ 3 * zetaReal L β)
  let dS := (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) / (G ^ 2 * χ ^ 3 * ξ2)
  obtain ⟨hQ, hq₂⟩ := volume_loss_nonneg hL hβ
  have hdG₀ : 0 ≤ dG := div_nonneg
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) hQ)) (by positivity)
  have hdV₀ : 0 ≤ dV := div_nonneg
    (add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (mul_nonneg (by norm_num) hq₂))
    (mul_nonneg (by positivity) ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_zetaReal hβr)))
  have hdS₀ : 0 ≤ dS := div_nonneg
    (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hRposz z).2.2.1) (by positivity)
  have hη₁ := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ C₀ * entryJ L ^ 2)
    (show eta1 L β ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) from le_self_add.trans hA)
  have hη₂ := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ C₀ * entryJ L ^ 2 *
    Real.log (1 / entryJ L) ^ 2) heta₂
  rw [sub_div] at hsf
  exact coarse_forcing_bound hj hj₁ hC₀ hCV ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hη₁ hη₂ (secondBiasedVar_nonneg _) hvar hcov hdG₀ hdV₀ hdS₀ hLsum hg hv hsf
    (by positivity) hΓ

end Z6
