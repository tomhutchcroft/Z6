module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Means and variance of the second attachment equation

The two powers of the volume in the cluster bracket give the volume-biased law after division by
the susceptibility. This applies both to the marked means and to the square of the second
residual.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary909

/-- Undo the normalization of an attachment rate, including on the empty set. -/
private theorem recover_moment {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (m : ℕ) (hm : 0 < (volumeMoment L β m).toReal) (A : Finset (Fin 6 → ℤ)) :
    (attachMoment L β A m).toReal =
      flowG L β * (volumeMoment L β m).toReal * A.card * attachRate L β m A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [attachMoment, attachWeight]
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [attachRate, mul_right_comm (flowG L β) _ (A.card : ℝ),
    mul_div_cancel₀ _ (mul_pos (mul_pos hG ha) hm).ne']

/-- Extract a constant and two powers of the volume from a finite-set score. -/
private theorem scaled_bracket (L : ℕ) (β : ℝ≥0) (F f : Finset (Fin 6 → ℤ) → ℝ)
    (C : ℝ) (hF : ∀ A, F A = C * ((A.card : ℝ) ^ 2 * f A)) :
    clusterAverageReal L β (finLift F) / chiReal L β =
      C * volumeBiasedReal L β (finLift f) := by
  have hlift : finLift F = fun K =>
      C * ((K.encard : ℝ≥0∞).toReal ^ 2 * finLift f K) := by
    funext K
    by_cases h : K.Finite
    · simp [finLift, h, h.encard_eq_coe_toFinset_card, hF]
    · simp [finLift, h]
  rw [hlift, volumeBiasedReal_eq, ← mul_div_assoc]
  unfold clusterAverageReal
  simp only [mul_div_assoc, integral_const_mul]

/-- The real second centred moment agrees with the extended-valued definition of η₂. -/
private theorem eta2_real {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L β (finLift fun A => centredD2 L β A ^ 2) = (eta2 L β).toReal := by
  let F := finLift fun A => ENNReal.ofReal (centredD2 L β A ^ 2)
  have hF (K : Set (Fin 6 → ℤ)) :
      (F K).toReal = finLift (fun A => centredD2 L β A ^ 2) K := by
    by_cases h : K.Finite <;> simp [F, finLift, h, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hm := aemeasurable_comp_cluster' hβ fun K => (K.encard : ℝ≥0∞) * F K
  have ht : ∀ᵐ ω ∂percolationMeasure L β, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) < ⊤ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    apply ENNReal.mul_lt_top hω.lt_top
    by_cases h : (cluster ω 0).Finite <;> simp [F, finLift, h]
  rw [volumeBiasedReal, eta2, volumeBiased, ENNReal.toReal_div, chiReal_coe,
    ← integral_toReal hm ht]
  simp only [ENNReal.toReal_mul, hF]

end Auxiliary909

/-- The marked means, pointwise residuals and second residual variance, conditional on the means under
the two marked laws. -/
theorem second_attachment_means_and_variance_of_inputs
    (h_marked_attachment_means : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
      volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let G := flowG L β
    let χ := chiReal L β
    let m₂ := (volumeSecondMoment L β).toReal
    c β 1 = G * χ ∧
    c β 2 = G * m₂ * (1 + vRate L β / 3) ∧
    (∀ A : Finset Site, e β 1 A = G * χ * a A * (attachRate L β 1 A - 1)) ∧
    (∀ A : Finset Site, e β 2 A = G * m₂ * a A * centredD2 L β A) ∧
    br (fun A => e β 2 A ^ 2) = G ^ 2 * m₂ ^ 2 * χ * (eta2 L β).toReal := by
  intro Site a S c e br G χ m₂
  obtain ⟨_, hD₂, hD₁⟩ := h_marked_attachment_means L hL β hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hm₂ : 0 < m₂ := by
    unfold m₂
    rw [volumeSecondMoment_toReal_eq hβ]
    exact mul_pos hχ (zero_lt_one.trans_le (one_le_zetaReal hβ'))
  have hS₁ (A : Finset Site) : S β 1 A = G * χ * a A * attachRate L β 1 A := by
    have hm : 0 < (volumeMoment L β 1).toReal := by
      rw [volumeMoment_one, ← chiReal_coe]
      exact hχ
    simpa only [volumeMoment_one, ← chiReal_coe] using Auxiliary909.recover_moment hG 1 hm A
  have hS₂ (A : Finset Site) : S β 2 A = G * m₂ * a A * attachRate L β 2 A := by
    have hm : 0 < (volumeMoment L β 2).toReal := by
      rw [volumeMoment_two]
      exact hm₂
    simpa only [volumeMoment_two] using Auxiliary909.recover_moment hG 2 hm A
  have mean (m : ℕ) (M : ℝ)
      (hS : ∀ A : Finset Site, S β m A = G * M * a A * attachRate L β m A) :
      c β m = G * M * volumeBiasedReal L β (finLift (attachRate L β m)) := by
    apply Auxiliary909.scaled_bracket
    intro A
    rw [hS]
    unfold a
    ring
  have hc₁ : c β 1 = G * χ := by rw [mean 1 χ hS₁, hD₁, mul_one]
  have hc₂ : c β 2 = G * m₂ * (1 + vRate L β / 3) := by rw [mean 2 m₂ hS₂, hD₂]
  have he₁ (A : Finset Site) : e β 1 A = G * χ * a A * (attachRate L β 1 A - 1) := by
    unfold e
    rw [hS₁, hc₁, mul_sub, mul_one]
  have he₂ (A : Finset Site) : e β 2 A = G * m₂ * a A * centredD2 L β A := by
    unfold e centredD2
    rw [hS₂, hc₂, hD₂]
    ring
  refine ⟨hc₁, hc₂, he₁, he₂, ?_⟩
  have hv : br (fun A => e β 2 A ^ 2) / χ =
      G ^ 2 * m₂ ^ 2 * volumeBiasedReal L β (finLift fun A => centredD2 L β A ^ 2) := by
    apply Auxiliary909.scaled_bracket
    intro A
    rw [he₂]
    unfold a
    ring
  rw [Auxiliary909.eta2_real hβ] at hv
  rw [(div_eq_iff hχ.ne').mp hv, mul_right_comm (G ^ 2 * m₂ ^ 2)]

end Z6
