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
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryInitialVolumeDriftAux

/-!
# Entry initial volume drift: the exact drift formula

From `Ê D₂ = 1 + v/3`, the second attachment deletion loss and the energy first moment we get `v =
3 ((1 - G) - w) / G` with `0 ≤ w ≤ 2 K₃(0) + 2 K₄(0) / (χ V)`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary520

theorem cardinal_mul_attachRate_two {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) :
    (A.card : ℝ) * attachRate L β 2 A =
      (attachMoment L β A 2).toReal /
        (flowG L β * (volumeMoment L β 2).toReal) := by
  by_cases hA : A.card = 0
  · have hS : attachMoment L β A 2 = 0 := by
      have h := Auxiliary49.attachMoment_le hL β A 2
      simpa [hA] using h
    simp [attachRate, hA, hS]
  · have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
    have hm : 0 < (volumeMoment L β 2).toReal := by
      rw [volumeMoment_two L β, volumeSecondMoment_toReal_eq hβ]
      exact mul_pos (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ))
        (lt_of_lt_of_le zero_lt_one (one_le_zetaReal
          (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)))
    unfold attachRate
    field_simp

theorem tsum_attachMoment_two_toReal_eq_integral {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        attachMoment L β A 2).toReal =
      ∫ ω, (finLift (fun A => attachMoment L β A 2) (cluster ω 0)).toReal
        ∂percolationMeasure L β := by
  have hm := aemeasurable_comp_cluster' hβ
    (finLift fun A => attachMoment L β A 2)
  have hf : ∀ᵐ ω ∂percolationMeasure L β,
      finLift (fun A => attachMoment L β A 2) (cluster ω 0) < ⊤ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfinite : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    simp only [finLift, dite_eq_left hfinite]
    exact lt_of_le_of_lt (Auxiliary49.attachMoment_le hL β hfinite.toFinset 2)
      (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2))
  rw [integral_toReal hm hf,
    lintegral_comp_cluster_eq_tsum hβ (finLift fun A => attachMoment L β A 2)]
  congr 1
  apply tsum_congr
  intro A
  simp [finLift]

theorem volumeBiasedReal_attachRate_two_eq_tsum {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L β (finLift (attachRate L β 2)) =
      (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          attachMoment L β A 2).toReal /
        (flowG L β * (volumeMoment L β 2).toReal * chiReal L β) := by
  rw [volumeBiasedReal]
  have heq : (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      finLift (attachRate L β 2) (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => (finLift (fun A => attachMoment L β A 2) (cluster ω 0)).toReal /
        (flowG L β * (volumeMoment L β 2).toReal) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfinite : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    simp only [finLift, dite_eq_left hfinite]
    simpa only [hfinite.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ENNReal.toReal_natCast] using
      cardinal_mul_attachRate_two hL hβ hfinite.toFinset
  rw [integral_congr_ae heq, integral_div,
    ← tsum_attachMoment_two_toReal_eq_integral hL hβ]
  ring

/-- The root-cluster size average of `|K|` as a sum over finite sets. -/
theorem tsum_card_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} * (A.card : ℝ≥0∞) =
      susceptibility L β := by
  have h := lintegral_comp_cluster_eq_tsum hβ (fun K => (K.encard : ℝ≥0∞))
  rw [← volumeMoment_one L β, volumeMoment]
  simp only [pow_one]
  rw [h]
  refine tsum_congr fun A => ?_
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

/-- The exact drift formula `v = 3 ((1 - G) - w) / G`, `0 ≤ w ≤ 2 K₃(0) + 2 K₄(0) / (χ V)`. -/
theorem drift_formula {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hD2 : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (hloss : ∀ A : Finset (Fin 6 → ℤ),
      attachMoment L β A 2 ≤ (A.card : ℝ≥0∞) * volumeMoment L β 2 ∧
      (A.card : ℝ≥0∞) * volumeMoment L β 2 - attachMoment L β A 2 ≤
        pairEnergySum (fun z => 2 * (volumeMoment L β 2 *
          ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ twoPoint L β) z +
          susceptibility L β * ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
            volumeMarkedTwoPoint L β) z)) A)
    (hh : ∀ z, volumeMarkedTwoPoint L β z ≤
      susceptibility L β * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z)
    (hK3 : ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 ≠ ⊤)
    (hK4 : ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
      ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 ≠ ⊤) :
    0 < flowG L β ∧ 0 < flowV L β ∧ ∃ w : ℝ, 0 ≤ w ∧
      w ≤ 2 * (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal +
        2 * (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal /
          (chiReal L β * flowV L β) ∧
      vRate L β = 3 * ((1 - flowG L β) - w) / flowG L β := by
  set J : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z) with hJ
  set τ := twoPoint L β with hτ
  set K3 := (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) 0 with hK3def
  set K4 := (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) 0 with hK4def
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 < flowG L β := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 1 ≤ zetaReal L β := one_le_zetaReal hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  refine ⟨hG, hV, ?_⟩
  set χ := susceptibility L β with hχdef
  set m2 := volumeMoment L β 2 with hm2def
  have hχt : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hm2t : m2 ≠ ⊤ := (volumeMoment_lt_top hβ 2).ne
  set P : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A =>
    percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} with hP
  set X := ∑' A, P A * attachMoment L β A 2 with hX
  set k2 : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => 2 * (m2 * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
    with hk2
  set Y := ∑' A, P A * pairEnergySum k2 A with hY
  have hX1 : X ≤ χ * m2 := by
    calc X ≤ ∑' A, P A * ((A.card : ℝ≥0∞) * m2) :=
          tsum_le_tsum fun A => mul_le_mul_right (hloss A).1 _
      _ = χ * m2 := by
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, tsum_card_mul hβ]
  have hX2 : χ * m2 ≤ Y + X := by
    calc χ * m2 = ∑' A, P A * ((A.card : ℝ≥0∞) * m2) := by
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right, tsum_card_mul hβ]
      _ ≤ ∑' A, (P A * pairEnergySum k2 A + P A * attachMoment L β A 2) := by
          refine tsum_le_tsum fun A => ?_
          rw [← mul_add]
          refine mul_le_mul_right ?_ _
          exact tsub_le_iff_right.1 (hloss A).2
      _ = Y + X := tsum_add
  have hY1 : Y ≤ χ * (2 * m2 * K3 + 2 * χ * χ * K4) := by
    calc Y ≤ χ * contractedPairKernel L β k2 0 := energy_first_moment hβ k2
      _ ≤ _ := mul_le_mul_right (kernel_bound L β J _ m2 χ hh) _
  have hYt : Y ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hY1
    exact ENNReal.mul_ne_top hχt (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) hm2t) hK3, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hχt) hχt) hK4⟩)
  have hXt : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hχt hm2t) hX1
  -- real versions
  have hcr : chiReal L β = χ.toReal := chiReal_coe L β
  have hm2r : m2.toReal = chiReal L β * (chiReal L β ^ 2 * flowV L β) := by
    rw [hm2def, volumeMoment_two L β, volumeSecondMoment_toReal_eq hβ]
    unfold flowV
    field_simp
  have hm2pos : 0 < m2.toReal := by
    rw [hm2r]
    positivity
  have r1 : X.toReal ≤ χ.toReal * m2.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hχt hm2t) hX1
    rwa [ENNReal.toReal_mul] at this
  have r2 : χ.toReal * m2.toReal ≤ Y.toReal + X.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hYt, hXt⟩) hX2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add hYt hXt] at this
  have r3 : Y.toReal ≤ χ.toReal * (2 * m2.toReal * K3.toReal +
      2 * χ.toReal * χ.toReal * K4.toReal) := by
    have hrt : χ * (2 * m2 * K3 + 2 * χ * χ * K4) ≠ ⊤ :=
      ENNReal.mul_ne_top hχt (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) hm2t) hK3, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hχt) hχt) hK4⟩)
    have := ENNReal.toReal_mono hrt hY1
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) hm2t) hK3) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hχt) hχt) hK4)] at this
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using this
  have hform := volumeBiasedReal_attachRate_two_eq_tsum hL hβ
  rw [hD2] at hform
  change (1 + vRate L β / 3) = X.toReal / (flowG L β * m2.toReal * chiReal L β) at hform
  rw [← hcr] at r1 r2 r3
  refine ⟨(chiReal L β * m2.toReal - X.toReal) / (m2.toReal * chiReal L β), ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith) (by positivity)
  · have hpos : 0 < m2.toReal * chiReal L β := by positivity
    calc (chiReal L β * m2.toReal - X.toReal) / (m2.toReal * chiReal L β)
        ≤ Y.toReal / (m2.toReal * chiReal L β) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
      _ ≤ (chiReal L β * (2 * m2.toReal * K3.toReal +
            2 * chiReal L β * chiReal L β * K4.toReal)) / (m2.toReal * chiReal L β) :=
          div_le_div_of_nonneg_right r3 hpos.le
      _ = 2 * K3.toReal + 2 * K4.toReal / (chiReal L β * flowV L β) := by
          rw [hm2r]
          field_simp
  · have hv : vRate L β = 3 * (X.toReal / (flowG L β * m2.toReal * chiReal L β) - 1) := by
      linarith
    rw [hv]
    field_simp
    ring

end Auxiliary520
end Z6
