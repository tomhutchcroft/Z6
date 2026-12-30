module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Cross brackets of the second attachment residual

Both exterior scores have the same scale after writing the extra volume in the first residual as ζ
times the normalized volume. The two remaining factors of the root volume give the volume-biased
expectation.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary915

/-- For real marks the entire exterior sum is a complex cast. This lets us
undo the contact normalization without exchanging a sum and an integral. -/
private theorem real_contact {L : ℕ} {β : ℝ≥0} (A : Finset (Fin 6 → ℤ))
    (hA : flowG L β * chiReal L β * A.card ≠ 0)
    (r : ℝ) (f : Finset (Fin 6 → ℤ) → ℝ) (F : Set (Fin 6 → ℤ) → ℝ)
    (hf : ∀ C : Finset (Fin 6 → ℤ), f C = r * C.card * F C) :
    (∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
      ∂percolationMeasure L β) =
      r * (flowG L β * chiReal L β * A.card) *
        (contactOperator L β (fun C => (F C : ℂ)) A).re := by
  have lift (C : Set (Fin 6 → ℤ)) :
      finLift f C = r * (C.encard : ℝ≥0∞).toReal * F C := by
    by_cases h : C.Finite
    · obtain ⟨B, rfl⟩ : ∃ B : Finset (Fin 6 → ℤ), (B : Set (Fin 6 → ℤ)) = C :=
        ⟨_, h.coe_toFinset⟩
      simp [finLift_coe, hf]
    · simp [finLift, h, Set.encard_eq_top h]
  have term (C : Set (Fin 6 → ℤ)) :
      (mergeRate L A C).toReal * finLift f C =
        r * ((C.encard : ℝ≥0∞).toReal * (mergeRate L A C).toReal * F C) := by
    rw [lift]
    ring
  rw [contactOperator, finLift_coe]
  simp only [term, tsum_mul_left, integral_const_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum, integral_complex_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [mul_assoc r, mul_inv_cancel_left₀ hA]

end Auxiliary915

/-- The brackets of the second attachment residual `e₂` with `e₁`, with `T e₂` and with `T (a e₁)`,
in terms of the normalized residuals `n₁ = D₁ - 1` and `n₂ = centredD2`, conditional on the formulas
for `e₁` and `e₂`. -/
theorem second_attachment_cross_brackets_of_residuals {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let G := flowG L β
    let χ := chiReal L β
    let m₂ := (volumeSecondMoment L β).toReal
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    (∀ A : Finset Site, e β 1 A = G * χ * a A * (attachRate L β 1 A - 1)) →
    (∀ A : Finset Site, e β 2 A = G * m₂ * a A * centredD2 L β A) →
    br (fun A => e β 2 A * e β 1 A) = G ^ 2 * m₂ * χ ^ 2 * volumeBiasedReal L β cross₁ ∧
    br (fun A => e β 2 A * T A (e β 2)) = G ^ 3 * m₂ ^ 2 * χ ^ 2 * volumeBiasedReal L β quad ∧
    br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) =
      G ^ 3 * m₂ ^ 2 * χ ^ 2 * volumeBiasedReal L β
        (fun A => n₂ A * (contactOperator L β (fun C => ((Z C * n₁ C : ℝ) : ℂ)) A).re) := by
  intro Site a S c e T br G χ m₂ n₁ n₂ Tn₂ Z cross₁ quad he₁ he₂
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  -- Only nonempty root clusters occur, so the second factor may be
  -- specified just there, where the contact normalization is invertible.
  have mixed (f : Finset Site → ℝ) (F : Set Site → ℝ) (d : ℝ)
      (hf : ∀ A : Finset Site, A.Nonempty → f A = d * a A * F A) :
      br (fun A => e β 2 A * f A) =
        G * m₂ * d * χ * volumeBiasedReal L β (fun A => n₂ A * F A) := by
    rw [volumeBiasedReal, mul_assoc (G * m₂ * d) χ, mul_div_cancel₀ _ hχ.ne']
    unfold br clusterAverageReal
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have h : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp fun ht =>
      hω (by rw [ht]; rfl)
    obtain ⟨A, hA⟩ : ∃ A : Finset Site, cluster ω 0 = (A : Set Site) :=
      ⟨_, h.coe_toFinset.symm⟩
    have hne : A.Nonempty := ⟨0, show 0 ∈ (A : Set Site) by
      rw [← hA]
      exact mem_cluster_self ω 0⟩
    have ha : 0 < (A.card : ℝ) := by exact_mod_cast hne.card_pos
    unfold n₂
    rw [hA, finLift_coe, finLift_coe, he₂, hf A hne]
    simp only [a, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    field_simp
  -- The two scores entering T have the common coefficient G m₂.
  have exterior (f : Finset Site → ℝ) (F : Set Site → ℝ)
      (hf : ∀ C : Finset Site, f C = G * m₂ * a C * F C)
      (A : Finset Site) (hne : A.Nonempty) :
      T A f = G ^ 2 * m₂ * χ * a A *
        (contactOperator L β (fun C => (F C : ℂ)) A).re := by
    have ha : 0 < a A := by
      unfold a
      exact_mod_cast hne.card_pos
    have hd : G * χ * a A ≠ 0 := (mul_pos (mul_pos hG hχ) ha).ne'
    exact (Auxiliary915.real_contact A hd (G * m₂) f F hf).trans (by
      change G * m₂ * (G * χ * a A) * _ = _
      ring)
  refine ⟨?_, ?_, ?_⟩
  · have hfirst (A : Finset Site) (_ : A.Nonempty) :
        e β 1 A = G * χ * a A * n₁ A := by
      unfold n₁
      rw [he₁, finLift_coe]
    rw [mixed _ n₁ (G * χ) hfirst]
    unfold cross₁
    ring
  · have hsecond (C : Finset Site) : e β 2 C = G * m₂ * a C * n₂ C := by
      unfold n₂
      rw [he₂, finLift_coe]
    rw [mixed _ Tn₂ _ (exterior _ n₂ hsecond)]
    unfold quad
    ring
  · have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
    have hmarked (C : Finset Site) : a C * e β 1 C = G * m₂ * a C * (Z C * n₁ C) := by
      have hm : m₂ = χ * zetaReal L β := volumeSecondMoment_toReal_eq hβ
      unfold n₁
      rw [he₁, hm, finLift_coe]
      simp [Z, normalizedVolume, a]
      field_simp
    rw [mixed _ (fun A => (contactOperator L β (fun C => ((Z C * n₁ C : ℝ) : ℂ)) A).re)
      (G ^ 2 * m₂ * χ) (exterior _ (fun C => Z C * n₁ C) hmarked)]
    ring

end Z6
