module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Foundations.FlowVariables
public import Z6.Defs.Sec5
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Pair-law consequence of the size coupling

The pair bracket of the second deficit is at most twice the cutoff times the pair bracket of the
first deficit plus the tail constant, using the total pair mass bound `pair 1 ≤ 1`.
-/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate Topology

@[expose] public section

namespace Z6
namespace Auxiliary534

noncomputable def pn (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C * F A C)

theorem pn_mono {L : ℕ} {β : ℝ≥0} {F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, F A C ≤ F' A C) : pn L β F ≤ pn L β F' := by
  unfold pn rootBracket
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  exact tsum_le_tsum fun C => mul_le_mul_right (h _ _) _

theorem pn_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pn L β (fun A C => F A C + G A C) = pn L β F + pn L β G := by
  unfold pn
  have := Auxiliary45.rootBracket_pair_add (L := L) (β := β) hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)
  simp only [mul_add]
  exact this

theorem pn_one_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    pn L β (fun _ _ => 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ 1 := by
  obtain ⟨hfin, hd, -⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL1 hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  set R := rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) with hR
  have hpn : pn L β (fun _ _ => 1) = R := by
    unfold pn
    simp only [mul_one, hR]
  have hG : flowG L β * chiReal L β ^ 2 = R.toReal := by
    unfold flowG
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hχ.ne')
  rw [hpn, hG, ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.div_self_le_one

theorem pairNum_const_mul {L : ℕ} {β : ℝ≥0} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pn L β (fun A C => c * F A C) = c * pn L β F := by
  unfold pn rootBracket
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun C => ?_
  ring

/-- Pointwise bound on the second deficit, for arbitrary sets. -/
theorem Md_pointwise {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (h : ℝ) (hh : 0 < h) (j : ℕ) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hV : (volumeMoment L β (j + 2)).toReal ≤ Cm * (chiReal L β * zetaReal L β ^ (j + 1)))
    (A F : Set (Fin 6 → ℤ)) :
    finLift (fun A' => finLift (clockPairDeficit L β 2 A') F) A ≤
      2 * h * finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A +
        Cm * (flowG L β ^ 2)⁻¹ * h ^ (-(j : ℤ)) := by
  have hK0 : 0 ≤ Cm * (flowG L β ^ 2)⁻¹ * h ^ (-(j : ℤ)) := by positivity
  by_cases hA : A.Finite
  · by_cases hF : F.Finite
    · simp only [finLift, hA, hF, dite_true]
      by_cases hAe : hA.toFinset.Nonempty
      · by_cases hFe : hF.toFinset.Nonempty
        · exact clock_pair_bound hβ hζ _ _ hAe hFe h hh j Cm hCm hV
        · rw [Finset.not_nonempty_iff_eq_empty] at hFe
          simp [hFe, clockPairDeficit]
          positivity
      · rw [Finset.not_nonempty_iff_eq_empty] at hAe
        simp [hAe, clockPairDeficit]
        positivity
    · simp [finLift, hF]
      positivity
  · simp [finLift, hA]
    positivity

theorem pair_second_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (h : ℝ) (hh : 0 < h) (j : ℕ) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hV : (volumeMoment L β (j + 2)).toReal ≤ Cm * (chiReal L β * zetaReal L β ^ (j + 1))) :
    pn L β (fun A F => ENNReal.ofReal
        (finLift (fun A' => finLift (clockPairDeficit L β 2 A') F) A)) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (2 * h) * (pn L β (fun A F => ENNReal.ofReal
        (finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A)) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) +
      ENNReal.ofReal (Cm * (flowG L β ^ 2)⁻¹ * h ^ (-(j : ℤ))) := by
  set D := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  set K0 := Cm * (flowG L β ^ 2)⁻¹ * h ^ (-(j : ℤ))
  have hK0 : 0 ≤ K0 := by positivity
  have hpt := Md_pointwise hβ hζ h hh j Cm hCm hV
  have h1 : pn L β (fun A F => ENNReal.ofReal
        (finLift (fun A' => finLift (clockPairDeficit L β 2 A') F) A)) ≤
      pn L β (fun A F => ENNReal.ofReal (2 * h) * ENNReal.ofReal
        (finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A) +
        ENNReal.ofReal K0 * 1) := by
    refine pn_mono fun A F => ?_
    calc _ ≤ ENNReal.ofReal (2 * h * finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A +
          K0) := ENNReal.ofReal_le_ofReal (hpt A F)
      _ ≤ ENNReal.ofReal (2 * h * finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A) +
          ENNReal.ofReal K0 := ENNReal.ofReal_add_le
      _ ≤ _ := by
          rw [mul_one]
          refine add_le_add ?_ le_rfl
          rcases le_or_gt 0 (finLift (fun A' => finLift (clockPairDeficit L β 1 A') F) A) with hn | hn
          · rw [ENNReal.ofReal_mul (by positivity)]
          · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)]
            exact zero_le
  refine (ENNReal.div_le_div_right h1 D).trans ?_
  rw [pn_add hβ, pairNum_const_mul _ ENNReal.ofReal_ne_top,
    pairNum_const_mul (L := L) (β := β) _ ENNReal.ofReal_ne_top (fun _ _ => 1), ENNReal.add_div,
    mul_div_assoc]
  refine add_le_add le_rfl ?_
  calc _ = ENNReal.ofReal K0 * (pn L β (fun _ _ => 1) / D) := by
        rw [mul_div_assoc]
    _ ≤ ENNReal.ofReal K0 * 1 := by
        gcongr
        exact pn_one_le hL1 hβ
    _ = _ := mul_one _

/-- The final power bookkeeping: cutoff `lam^(-ν/2)`, tail order with `4 ≤ ν j`. -/
theorem final_arith (ν : ℝ) (hν : 0 < ν) (lam G c Λ C₁ C₃ : ℝ) (j : ℕ) (hj : 4 ≤ ν * j)
    (hlam : 0 < lam) (hΛ : lam ≤ Λ) (hc : 0 < c) (hG : c * lam ^ (0.287 : ℝ) ≤ G)
    (hC₁ : 0 ≤ C₁) (_hC₃ : 0 ≤ C₃) :
    2 * lam ^ (-(ν / 2)) * (C₃ * lam ^ (1 - ν / 2)) +
        C₁ * (G ^ 2)⁻¹ * (lam ^ (-(ν / 2))) ^ (-(j : ℤ)) ≤
      (2 * C₃ + C₁ * (c ^ 2)⁻¹ * Λ ^ (ν * j / 2 - 0.574 - (1 - ν))) * lam ^ (1 - ν) := by
  have hE : 0 ≤ ν * j / 2 - 0.574 - (1 - ν) := by linarith
  have e1 : lam ^ (-(ν / 2)) * lam ^ (1 - ν / 2) = lam ^ (1 - ν) := by
    rw [← Real.rpow_add hlam]; congr 1; ring
  have e2 : (lam ^ (-(ν / 2))) ^ (-(j : ℤ)) = lam ^ (ν * j / 2) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg hlam.le]
    congr 1; ring
  have hp : 0 < lam ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hlam _
  have hGpos : 0 < c * lam ^ (0.287 : ℝ) := mul_pos hc hp
  have hG2 : c ^ 2 * lam ^ (0.574 : ℝ) ≤ G ^ 2 := by
    have : c ^ 2 * lam ^ (0.574 : ℝ) = (c * lam ^ (0.287 : ℝ)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (lam ^ (0.287 : ℝ)) 2, ← Real.rpow_mul hlam.le]
      norm_num
    rw [this]
    exact pow_le_pow_left₀ hGpos.le hG 2
  have hinv : (G ^ 2)⁻¹ ≤ (c ^ 2 * lam ^ (0.574 : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hG2
  have hlE : lam ^ (ν * j / 2 - 0.574 - (1 - ν)) ≤ Λ ^ (ν * j / 2 - 0.574 - (1 - ν)) :=
    Real.rpow_le_rpow hlam.le hΛ hE
  have hsplit : lam ^ (ν * j / 2) = lam ^ (0.574 : ℝ) * lam ^ (1 - ν) *
      lam ^ (ν * j / 2 - 0.574 - (1 - ν)) := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
  have h2 : C₁ * (G ^ 2)⁻¹ * (lam ^ (-(ν / 2))) ^ (-(j : ℤ)) ≤
      C₁ * (c ^ 2)⁻¹ * Λ ^ (ν * j / 2 - 0.574 - (1 - ν)) * lam ^ (1 - ν) := by
    rw [e2, hsplit]
    have hq : 0 < lam ^ (0.574 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hr : 0 < lam ^ (1 - ν) := Real.rpow_pos_of_pos hlam _
    have : (G ^ 2)⁻¹ * (lam ^ (0.574 : ℝ) * lam ^ (1 - ν) * lam ^ (ν * j / 2 - 0.574 - (1 - ν))) ≤
        (c ^ 2)⁻¹ * Λ ^ (ν * j / 2 - 0.574 - (1 - ν)) * lam ^ (1 - ν) := by
      calc _ ≤ (c ^ 2 * lam ^ (0.574 : ℝ))⁻¹ *
            (lam ^ (0.574 : ℝ) * lam ^ (1 - ν) * lam ^ (ν * j / 2 - 0.574 - (1 - ν))) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (c ^ 2)⁻¹ * lam ^ (ν * j / 2 - 0.574 - (1 - ν)) * lam ^ (1 - ν) := by
            field_simp
        _ ≤ _ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this hC₁]
  have h1 : 2 * lam ^ (-(ν / 2)) * (C₃ * lam ^ (1 - ν / 2)) = 2 * C₃ * lam ^ (1 - ν) := by
    rw [← e1]; ring
  rw [h1]
  nlinarith [h2]

end Auxiliary534
end Z6

end
