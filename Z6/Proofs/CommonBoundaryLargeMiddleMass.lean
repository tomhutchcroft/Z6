module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Foundations.Brackets
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-!
# Common-boundary mass of large middle clusters

With the middle attachment rate at most two, the middle marginal controls the contribution with
two large exterior rates. Conditioning on the middle cluster compares the large-rate expectation
with the normalized square-rate loss. The small-rate overlap estimate controls the other
contribution in both orientations.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev BoundaryTriple := Finset Site × Set Site × Set Site

private noncomputable def exteriorSquare (L : ℕ) (C : Finset Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A ^ 2

private theorem measurable_exteriorSquare (L : ℕ) (C : Finset Site) :
    Measurable (exteriorSquare L C) := by
  have h (ω : Bond → Bool) :
      exteriorSquare L C ω =
        ∑' v : {v : Site // v ∉ C}, ENNReal.ofReal (attachWeight L C v) *
          (((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v)) := by
    calc
      _ = ∑' A : clustersOff C ω, ∑' v : (A : Set Site),
          ENNReal.ofReal (attachWeight L C v) *
            (((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A) := by
        unfold exteriorSquare
        refine tsum_congr fun A => ?_
        rw [ENNReal.tsum_mul_right, ← Auxiliary49.mergeRate_finite_left, pow_two]
        ac_rfl
      _ = _ := by
        rw [Auxiliary49.tsum_clustersOff_vertices C ω (fun A v =>
          ENNReal.ofReal (attachWeight L C v) * ((A.encard : ℝ≥0∞) * mergeRate L C A))]
        exact tsum_congr fun v => by rw [clusterOff_of_notMem v.property]
  simp_rw [show exteriorSquare L C = _ from funext h]
  exact Measurable.tsum fun v =>
    ((Bridge.measurable_coe_encard.mul (Auxiliary2966.mergeRate_measurable L C)).comp
      (Auxiliary47.measurable_clusterOff' C v)).const_mul _

private theorem lossP_eq_exterior_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP L β = ∑' C : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
        ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β := by
  let F (ω : Bond → Bool) (A : Set Site) : ℝ≥0∞ :=
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * mergeRate L A B.1
  have hrow : lossP L β = ∫⁻ ω, F ω (cluster ω 0) ∂percolationMeasure L β := by
    rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (mergeRate L)]
    unfold lossP
    congr 1
    funext ω A
    exact tsum_congr fun B => by simp only [pow_two, mul_assoc]
  rw [hrow, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F)]
  have hind (C : Finset Site) :
      {ω | cluster ω 0 = (C : Set Site)}.indicator (fun ω => F ω (C : Set Site)) =
        {ω | cluster ω 0 = (C : Set Site)}.indicator (exteriorSquare L C) := by
    funext ω
    by_cases hω : cluster ω 0 = (C : Set Site)
    · have hm : ω ∈ {ω | cluster ω 0 = (C : Set Site)} := hω
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      unfold exteriorSquare
      rw [Auxiliary49.clustersOff_eq_of_root_cluster_eq ω C hω]
      exact tsum_congr fun B => by rw [pow_two, mul_assoc]
    · have hm : ω ∉ {ω | cluster ω 0 = (C : Set Site)} := hω
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
  simp_rw [hind]
  rw [lintegral_tsum fun C => ((measurable_exteriorSquare L C).indicator
    (measurableSet_cluster_eq 0 C)).aemeasurable]
  refine tsum_congr fun C => ?_
  have hclose (ω : Bond → Bool) : exteriorSquare L C (closeAt C ω) = exteriorSquare L C ω := by
    unfold exteriorSquare
    rw [Auxiliary49.clustersOff_closeAt]
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β C 0
    (fun _ hE => cluster_conditioning_indep L β C 0 hE)
    (exteriorSquare L C) (measurable_exteriorSquare L C)
  simp_rw [hclose, mul_comm _ (percolationMeasure L β _)] at h
  rw [← h]
  exact lintegral_congr fun ω => by
    by_cases hω : ω ∈ {ω | cluster ω 0 = (C : Set Site)} <;> simp [Set.indicator, hω]

private theorem large_tail_le_loss {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) :
    let G := flowG L β
    let x := chiReal L β
    let H (C : Finset Site) :=
      (∫⁻ ω, ∑' A : clustersOff C ω,
        if mergeRate L C A / ENNReal.ofReal (G * x) ∈ Set.Ioi 1
        then ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A else 0
        ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
    volumeBiased L β (finLift H) ≤ lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3) := by
  intro G x H
  let a := ENNReal.ofReal (G * x)
  have hx : 0 < x := chiReal_pos (by simpa using hβ)
  have hGx : 0 < G * x := mul_pos hG hx
  have ha₀ : a ≠ 0 := (ENNReal.ofReal_pos.mpr hGx).ne'
  have ha_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hχ : ENNReal.ofReal x = susceptibility L β := by
    dsimp only [x]
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hnorm : ENNReal.ofReal (G ^ 2 * x ^ 3) = (a * a) * susceptibility L β := by
    change ENNReal.ofReal (G ^ 2 * x ^ 3) =
      (ENNReal.ofReal (G * x) * ENNReal.ofReal (G * x)) * susceptibility L β
    rw [← hχ, ← ENNReal.ofReal_mul hGx.le, ← ENNReal.ofReal_mul (mul_nonneg hGx.le hGx.le)]
    congr 1
    ring
  let S (C : Finset Site) := ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β
  have hH (C : Finset Site) :
      H C ≤ (S C / a) / (a * (C.card : ℝ≥0∞)) := by
    have hden : ENNReal.ofReal (G * x * (C.card : ℝ)) = a * (C.card : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul hGx.le]
      simp [a]
    dsimp only [H]
    rw [hden]
    apply ENNReal.div_le_div_right
    apply (ENNReal.le_div_iff_mul_le (.inl ha₀) (.inl ha_top)).2
    rw [mul_comm, ← lintegral_const_mul' _ _ ha_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← ENNReal.tsum_mul_left]
    unfold exteriorSquare
    refine tsum_le_tsum fun A => ?_
    split_ifs with hA
    · have hW : a ≤ mergeRate L C A := by
        have hY : 1 < mergeRate L C A / a := hA
        exact le_of_lt (by
          simpa only [one_mul] using (ENNReal.lt_div_iff_mul_lt (.inl ha₀) (.inl ha_top)).mp hY)
      calc
        _ = (a * mergeRate L C A) * ((A : Set Site).encard : ℝ≥0∞) := by ac_rfl
        _ ≤ (mergeRate L C A * mergeRate L C A) * ((A : Set Site).encard : ℝ≥0∞) :=
          mul_le_mul_left (mul_le_mul_left hW _) _
        _ = _ := by rw [pow_two, mul_comm]
    · rw [mul_zero]
      exact zero_le
  have hdiv (w b : ℝ≥0∞) : w / (a * a * b) = w / (a * a) / b := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (.inl (mul_ne_zero ha₀ ha₀))
      (.inl (ENNReal.mul_ne_top ha_top ha_top))]
    simp only [div_eq_mul_inv, mul_assoc]
  rw [volumeBiased_eq_tsum hβ, hnorm, hdiv, lossP_eq_exterior_sum hβ]
  apply ENNReal.div_le_div_right
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun C => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_assoc]
  apply mul_le_mul_right
  by_cases hC : C.card = 0
  · simp [hC]
  · have hc : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC
    calc
      (C.card : ℝ≥0∞) * H C ≤ (C.card : ℝ≥0∞) * ((S C / a) / (a * (C.card : ℝ≥0∞))) :=
        mul_le_mul_right (hH C) _
      _ = (C.card : ℝ≥0∞) * ((S C / (a * a)) / (C.card : ℝ≥0∞)) := by
        rw [← hdiv]
        simp only [div_eq_mul_inv, ENNReal.mul_inv (.inl ha₀) (.inl ha_top), mul_assoc]
      _ = S C / (a * a) := by
        rw [ENNReal.mul_div_cancel hc (ENNReal.natCast_ne_top _)]

set_option linter.unusedVariables false in
/-- This split is on `D ≤ 2`. The preceding marginal bound handles `D > 2`. Large rate means that both
exterior rates exceed one. -/
theorem common_boundary_large_middle_mass_of_inputs
    (h_common_boundary_middle_cluster_marginal :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let μ := boundaryMeasure L β
            let D := attachRate L β 1
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → H Set.univ C = ENNReal.ofReal (D C)) ∧
            μ {q | 2 < D q.1} ≤ 4 * eta1 L β ∧
            ∀ E : Set (Finset (Fin 6 → ℤ)),
              μ {q | q.1 ∈ E} =
                volumeBiased L β (finLift fun C => if C ∈ E then ENNReal.ofReal (D C ^ 2) else 0) ∧
              μ {q | q.1 ∈ E ∧ D q.1 ≤ 2} ≤
                4 * volumeBiased L β (finLift fun C => if C ∈ E then 1 else 0) ∧
              ∀ ℓ : ℝ, 0 ≤ ℓ →
                μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ ENNReal.ofReal ℓ < Y q.1 q.2.1 ∧
                  ENNReal.ofReal ℓ < Y q.1 q.2.2} =
                  volumeBiased L β (finLift fun C =>
                    if C ∈ E ∧ D C ≤ 2 then H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 else 0))
    (h_common_boundary_small_rate_overlap :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let μ := boundaryMeasure L β
            let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
                (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
            ∀ (R ℓ : ℝ), 0 < R → 0 ≤ ℓ →
            ∀ E : Set (Finset (Fin 6 → ℤ)), (∀ C ∈ E, R < (C.card : ℝ)) →
            let g (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
              ∫⁻ ω, ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v)
                ∂percolationMeasure L β
            let gSmall (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
              ∫⁻ ω, if Y C (clusterOff C ω v) ≤ ENNReal.ofReal ℓ then
                ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v) else 0
                ∂percolationMeasure L β
            let gSum := clusterAverage L β (finLift fun C =>
              if R < (C.card : ℝ) then
                ∑' v : {v : Fin 6 → ℤ // v ∉ C}, ENNReal.ofReal (attachWeight L C v) * g C v else 0)
            let bound := ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2 / R) * p₂
            (∀ (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ), gSmall C v ≤ ENNReal.ofReal (ℓ * G * x ^ 2)) ∧
            gSum = clusterAverage L β (finLift fun C =>
              if R < (C.card : ℝ) then
                ∫⁻ ω, ∑' A : clustersOff C ω,
                  ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A ^ 2
                  ∂percolationMeasure L β else 0) ∧
            gSum ≤ ENNReal.ofReal (G ^ 2 * x ^ 3 / R) * p₂ ∧
            (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound ∧
            (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let D := attachRate L β 1
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        let R (r : ℝ) := (G * x * r) ^ 2
        let high := volumeBiased L β (finLift (H (Set.Ioi 1)))
        let E := {q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) |
          R (1 / 8) < (q.1.card : ℝ) ∧ D q.1 ≤ 2}
        (∫⁻ q in {q ∈ E | 1 < Y q.1 q.2.1 ∧ 1 < Y q.1 q.2.2}, P q ∂μ) ≤ 2 * high ∧
        2 * high ≤ 2 * p₂ ∧
        (∫⁻ q in {q ∈ E | Y q.1 q.2.1 ≤ 1 ∨ Y q.1 q.2.2 ≤ 1}, P q ∂μ) ≤
            ENNReal.ofReal (C₁ / G) * p₂ ∧
        (∫⁻ q in E, P q ∂μ) ≤ 2 * high + ENNReal.ofReal (C₁ / G) * p₂ := by
  obtain ⟨Lm, hm⟩ := h_common_boundary_middle_cluster_marginal δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lo, ho⟩ := h_common_boundary_small_rate_overlap δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, Lw, hw⟩ := stopped_history_availability_of_inputs
    stopped_reciprocal_coupling stopped_growth_lower_bound
    (fun L hL => Auxiliary2967.chi_bijection_from_mean hL (fun _ hβ => Auxiliary415.hmean_of hL hβ))
    0 le_rfl δ M c₀ K K' hc₀ hc₀₁
  refine ⟨256, max 1 (max Lm (max Lo Lw)), ?_⟩
  intro L hL T hhistory β hβ hentry hT G x μ D p₂ Y P H R high E
  simp only [max_le_iff] at hL
  obtain ⟨hL₁, hLm, hLo, hLw⟩ := hL
  have hs₀ : 0 ≤ entryS0 L := sq_nonneg _
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [hs₀, hentry]
  have hβ₂ : (β : ℝ) ≤ 2 := ((hw L hLw T hhistory).2 β hβ hhalf hT).2.1
  have hβreal : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := Auxiliary49.flowG_pos_of_mean_one hβ (Auxiliary415.hmean_of hL₁ hβ)
  have hx : 0 < x := chiReal_pos hβreal
  have hR : 0 < R (1 / 8) := sq_pos_of_pos (mul_pos (mul_pos hG hx) (by norm_num))
  let U := {C : Finset Site | R (1 / 8) < (C.card : ℝ)}
  let V := {C : Finset Site | C ∈ U ∧ D C ≤ 2}
  let Ehigh := {q ∈ E | 1 < Y q.1 q.2.1 ∧ 1 < Y q.1 q.2.2}
  let Elow := {q ∈ E | Y q.1 q.2.1 ≤ 1 ∨ Y q.1 q.2.2 ≤ 1}
  let El := {q : BoundaryTriple | q.1 ∈ V ∧ Y q.1 q.2.1 ≤ 1}
  let Er := {q : BoundaryTriple | q.1 ∈ V ∧ Y q.1 q.2.2 ≤ 1}
  -- Specializing the interval lets Lean use decidable membership in `Ioi 1`.
  let H₁ (C : Finset Site) :=
    (∫⁻ ω, ∑' A : clustersOff C ω,
      if Y C A ∈ Set.Ioi (1 : ℝ≥0∞)
      then ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A else 0
      ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
  have hH₁ : H (Set.Ioi 1) = H₁ := by
    funext C
    dsimp only [H, H₁]
    congr 1
    apply lintegral_congr
    intro ω
    refine tsum_congr fun A => ?_
    by_cases hA : Y C A ∈ Set.Ioi 1
    · rw [ite_eq_left hA, ite_eq_left hA]
    · rw [ite_eq_right hA, ite_eq_right hA]
  obtain ⟨hHtotal, _, hmarginal⟩ := hm L hLm T hhistory β hβ hentry hT
  have hμ : μ Ehigh = volumeBiased L β (finLift fun C =>
      if C ∈ U ∧ D C ≤ 2 then H (Set.Ioi 1) C ^ 2 else 0) := by
    simpa only [ENNReal.ofReal_one, Ehigh, E, U, μ, D, hH₁, H₁, Y, G, x, Set.mem_ofPred_eq,
      and_assoc] using (hmarginal U).2.2 1 zero_le_one
  have hHle (C : Finset Site) : H (Set.Ioi 1) C ≤ H Set.univ C := by
    dsimp only [H]
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro ω
    apply tsum_le_tsum
    intro A
    simp only [Set.mem_univ, ite_true]
    split_ifs <;> simp
  have hfit (C : Finset Site) :
      (if C ∈ U ∧ D C ≤ 2 then H (Set.Ioi 1) C ^ 2 else 0) ≤ 2 * H (Set.Ioi 1) C := by
    split_ifs with hC
    · have hcard : (0 : ℝ) < C.card := hR.trans hC.1
      have hnonempty : C.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
      have htwo : H (Set.Ioi 1) C ≤ 2 := calc
        _ ≤ H Set.univ C := hHle C
        _ = ENNReal.ofReal (D C) := hHtotal C hnonempty
        _ ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hC.2
      rw [pow_two]
      exact mul_le_mul_left htwo _
    · exact zero_le
  have hμle : μ Ehigh ≤ 2 * high := by
    rw [hμ, ← volumeBiased_const_mul hβ, volumeBiased, volumeBiased]
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro ω
    dsimp only
    apply mul_le_mul_right
    unfold finLift
    split_ifs with hK
    · exact hfit _
    · simp
  have hhigh : (∫⁻ q in Ehigh, P q ∂μ) ≤ 2 * high := calc
    _ ≤ ∫⁻ _ in Ehigh, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro q
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_nonneg _))
    _ = μ Ehigh := setLIntegral_one _
    _ ≤ _ := hμle
  have hp₂ : 2 * high ≤ 2 * p₂ := by
    simpa only [high, hH₁, H₁, Y, G, x, p₂] using
      mul_le_mul_right (large_tail_le_loss hβ hG) (2 : ℝ≥0∞)
  let bnd := ENNReal.ofReal ((β : ℝ) * 1 * G * x ^ 2 / R (1 / 8)) * p₂
  obtain ⟨_, _, _, hleft, hright⟩ :=
    ho L hLo T hhistory β hβ hentry hT (R (1 / 8)) 1 hR zero_le_one V (fun _ hC => hC.1)
  have hl : (∫⁻ q in El, P q ∂μ) ≤ bnd := by simpa only [ENNReal.ofReal_one] using hleft
  have hr : (∫⁻ q in Er, P q ∂μ) ≤ bnd := by simpa only [ENNReal.ofReal_one] using hright
  have hgain : (β : ℝ) * 1 * G * x ^ 2 / R (1 / 8) = 64 * (β : ℝ) / G := by
    dsimp only [R]
    field_simp [hG.ne', hx.ne']
    ring
  have hcoeff :
      ENNReal.ofReal ((β : ℝ) * 1 * G * x ^ 2 / R (1 / 8)) +
        ENNReal.ofReal ((β : ℝ) * 1 * G * x ^ 2 / R (1 / 8)) ≤ ENNReal.ofReal (256 / G) := by
    rw [hgain, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_div, div_le_div_iff_of_pos_right hG]
    linarith
  have hlow : (∫⁻ q in Elow, P q ∂μ) ≤ ENNReal.ofReal (256 / G) * p₂ := calc
    _ = ∫⁻ q in El ∪ Er, P q ∂μ := by
      rw [show Elow = El ∪ Er from Set.ext fun _ => and_or_left]
    _ ≤ (∫⁻ q in El, P q ∂μ) + (∫⁻ q in Er, P q ∂μ) := lintegral_union_le P El Er
    _ ≤ bnd + bnd := add_le_add hl hr
    _ ≤ _ := by
      dsimp only [bnd]
      rw [← add_mul]
      exact mul_le_mul_left hcoeff _
  refine ⟨hhigh, hp₂, hlow, ?_⟩
  have hsplit : Ehigh ∪ Elow = E := by
    ext q
    change (_ ∧ (_ < _ ∧ _ < _)) ∨ (_ ∧ (_ ≤ _ ∨ _ ≤ _)) ↔ q ∈ E
    by_cases h₁ : 1 < Y q.1 q.2.1
    · by_cases h₂ : 1 < Y q.1 q.2.2
      · simp [h₁, h₂]
      · simp [le_of_not_gt h₂]
    · simp [le_of_not_gt h₁]
  calc
    _ = ∫⁻ q in Ehigh ∪ Elow, P q ∂μ := by rw [hsplit]
    _ ≤ (∫⁻ q in Ehigh, P q ∂μ) + (∫⁻ q in Elow, P q ∂μ) := lintegral_union_le P Ehigh Elow
    _ ≤ _ := add_le_add hhigh hlow

end Z6
