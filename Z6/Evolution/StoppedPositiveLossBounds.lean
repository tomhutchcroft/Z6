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
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # Stopped positive loss bounds -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem pair_loss_bracket_div (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ 0) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          (mergeRate L A C / c)) = lossP L β / c := by
  have hsum (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) :
      (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          (mergeRate L A C / c)) =
      (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C ^ 2) *
          c⁻¹ := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun C => ?_
    simp only [div_eq_mul_inv, pow_two]
    ac_rfl
  simp_rw [lossP, rootBracket, hsum, div_eq_mul_inv]
  simp_rw [mul_right_comm _ c⁻¹]
  exact lintegral_mul_const' c⁻¹ _ (ENNReal.inv_ne_top.mpr hc)

set_option linter.unusedVariables false in
/-- The sharp loss bounds in H4 are absent from EntryHistory; on its interval the provisional variance
and slope bounds also yield them from the exact forcing identity. -/
theorem stopped_positive_loss_bounds_of_inputs
    (h_g_forcing_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_deficit_positivity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
        0 ≤ offDeficit L β U k l x y) ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ),
        0 ≤ vertexDeficit L β U x x' y y') ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
        Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
        offDeficit L β U 1 1 x y =
          ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
      (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
      (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
      ∑' z, lossPDisp L β z = lossP L β ∧
      Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
      0 ≤ lossQ L β)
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
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β := by
  refine ⟨1, ?_⟩
  intro L hL T history β hβ hstart hstop
  dsimp only
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (h_moment_generator L hL β hβ).2.1
  obtain ⟨_, hδ, _, hpb⟩ := history.1
  obtain ⟨hgSlope, _, _, hvar, _⟩ := hpb β β.coe_nonneg hβ' hstart hstop
  have hLambda : 0 < flowLambda L β := by
    have hLambda_nonneg : 0 ≤ flowLambda L β := by
      unfold flowLambda continuumC4 flowS xiSqReal
      positivity
    refine lt_of_le_of_ne hLambda_nonneg ?_
    intro hzero
    rw [← hzero] at hgSlope
    norm_num at hgSlope
    linarith only [hgSlope, hδ]
  have hη : (eta1 L β).toReal ≤ flowLambda L β := by
    have hη_en : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
      simpa only [Real.toNNReal_coe] using (le_add_right (le_add_right le_rfl)).trans hvar
    simpa only [ENNReal.toReal_ofReal hLambda.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hη_en
  have hg : -4 * flowLambda L β ≤ gRate L β :=
    (le_div_iff₀ hLambda).mp (by linarith only [(abs_le.mp hgSlope).1, hδ])
  have hden := mul_pos (pow_pos hG 2) (pow_pos hχ 3)
  obtain ⟨_, hP, _, _, hforcing⟩ := h_g_forcing_identity L hL β hβ
  obtain ⟨_, _, _, _, _, _, _, _, hQ⟩ := h_deficit_positivity L hL β hβ
  have hp_nonneg := div_nonneg (ENNReal.toReal_nonneg (a := lossP L β)) hden.le
  have hq_nonneg := div_nonneg hQ hden.le
  rw [add_div, mul_div_assoc] at hforcing
  have hcontact : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hE :
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    rw [pair_loss_bracket_div L β _ hcontact]
    have hproduct : ENNReal.ofReal (flowG L β * chiReal L β) *
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
      rw [← ENNReal.ofReal_mul (mul_pos hG hχ).le]
      congr 1
      ring
    rw [← hproduct]
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcontact) (Or.inl ENNReal.ofReal_ne_top),
      mul_assoc]
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact ENNReal.div_lt_top hP.ne (ENNReal.ofReal_pos.mpr hden).ne'
  · rw [hE, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le]
  · linarith only [hforcing, hη, hg, hq_nonneg]
  · linarith only [hforcing, hη, hg, hp_nonneg]

end Z6

end
