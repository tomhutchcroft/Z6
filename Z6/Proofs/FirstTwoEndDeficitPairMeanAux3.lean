module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.Brackets
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.DeficitPositivityAux

/-!
# First two-end deficit: from cluster pairs to ordered path tuples (auxiliary)

loss:two-end-deficit
-/

@[expose] public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

theorem pathWeight_two (L : ℕ) (A : Fin 2 → Finset Site) :
    pathWeight L A = mergeRate L (A 0 : Set Site) (A 1 : Set Site) := by
  have h : (Finset.univ.erase (Fin.rev (0 : Fin 2))) = {0} := by decide
  have h2 : finRotate 2 0 = 1 := by decide
  unfold pathWeight
  rw [h, Finset.prod_singleton, h2]

theorem pathUnion_two (A : Fin 2 → Finset Site) : pathUnion A = A 0 ∪ A 1 := by
  ext x
  simp [pathUnion, Fin.exists_fin_two]

theorem rev_zero_two : Fin.rev (0 : Fin 2) = 1 := by decide

theorem term_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (K0 F0 : Finset Site) (hK : K0.Nonempty) (hF : F0.Nonempty) :
    ((K0 : Set Site).encard : ℝ≥0∞) * ((F0 : Set Site).encard : ℝ≥0∞) *
      mergeRate L (K0 : Set Site) (F0 : Set Site) *
      ENNReal.ofReal (clockPairDeficit L β 1 K0 F0) =
    mergeRate L (K0 : Set Site) (F0 : Set Site) *
      ENNReal.ofReal (∑' x : Site, ∑' y : Site,
        attachWeight L K0 x * attachWeight L F0 y * offDeficit L β (K0 ∪ F0) 1 1 x y) *
      (ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2))⁻¹ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hD : 0 < (flowG L β * chiReal L β) ^ 2 := by positivity
  have ha : (0 : ℝ) < K0.card := by exact_mod_cast hK.card_pos
  have hb : (0 : ℝ) < F0.card := by exact_mod_cast hF.card_pos
  simp only [Set.encard_coe_eq_coe_finsetCard]
  unfold clockPairDeficit
  set S := ∑' x : Site, ∑' y : Site,
        attachWeight L K0 x * attachWeight L F0 y * offDeficit L β (K0 ∪ F0) 1 1 x y
  have hS : 0 ≤ S := tsum_nonneg fun x => tsum_nonneg fun y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L K0 x) (attachWeight_nonneg L F0 y))
      (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _)
  have h1 : ((K0.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal (K0.card : ℝ) := (ENNReal.ofReal_natCast _).symm
  have h2 : ((F0.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal (F0.card : ℝ) := (ENNReal.ofReal_natCast _).symm
  have h3 : (K0.card : ℝ) * F0.card * (S / ((flowG L β * chiReal L β) ^ 2 * K0.card * F0.card *
      zetaReal L β ^ (((1 : ℕ+) : ℕ) - 1))) = S / (flowG L β * chiReal L β) ^ 2 := by
    simp only [PNat.one_coe, Nat.sub_self, pow_zero, mul_one]
    field_simp
  calc ((K0.card : ℕ) : ℝ≥0∞) * ((F0.card : ℕ) : ℝ≥0∞) * mergeRate L (K0 : Set Site) (F0 : Set Site) *
        ENNReal.ofReal (S / ((flowG L β * chiReal L β) ^ 2 * K0.card * F0.card *
          zetaReal L β ^ (((1 : ℕ+) : ℕ) - 1)))
      = mergeRate L (K0 : Set Site) (F0 : Set Site) *
        ENNReal.ofReal ((K0.card : ℝ) * F0.card * (S / ((flowG L β * chiReal L β) ^ 2 * K0.card *
          F0.card * zetaReal L β ^ (((1 : ℕ+) : ℕ) - 1)))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le, ← h1, ← h2]
        ring
    _ = _ := by
        rw [h3, ENNReal.ofReal_div_of_pos hD, ENNReal.div_eq_inv_mul]
        ring

/-- The ordered-tuple integrand of the path bracket at rank two. -/
noncomputable def leftInt (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (K : Set Site) : ℝ≥0∞ :=
  ∑' A : {A : Fin 2 → Finset Site // (fun j => (A j : Set Site)) ∈ cycleTuples 2 ω K},
    pathWeight L A.val * 1 *
      ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), psiE L β (pathUnion A.val) b c

theorem mem_tuple_iff (ω : Bond → Bool) (K0 F0 : Finset Site) :
    (fun j => ((![K0, F0] : Fin 2 → Finset Site) j : Set Site)) ∈ cycleTuples 2 ω (K0 : Set Site) ↔
      (K0 : Set Site) ∈ clusters ω ∧ (F0 : Set Site) ∈ clusters ω ∧ (F0 : Set Site) ≠ K0 := by
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨h1 0, h1 1, fun h => ?_⟩
    have := @h2 1 0 (by simpa using h)
    exact absurd this (by decide)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => ?_, fun i j hij => ?_, rfl⟩
    · fin_cases j <;> simpa
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (by simpa using hij.symm) h3
      · exact absurd (by simpa using hij) h3
      · rfl

theorem tuple_apply (ω : Bond → Bool) (K : Set Site) (A : {A : Fin 2 → Finset Site //
    (fun j => (A j : Set Site)) ∈ cycleTuples 2 ω K}) :
    A.val = ![A.val 0, A.val 1] := by
  funext j
  fin_cases j <;> rfl

theorem pair_integrand {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ω : Bond → Bool) :
    (∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) (cluster ω 0))) =
    leftInt L β ω (cluster ω 0) * (ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2))⁻¹ := by
  unfold leftInt
  by_cases hK : (cluster ω 0).Finite
  · obtain ⟨K0, hK0⟩ := hK.exists_finset_coe
    have hK0' : cluster ω 0 = (K0 : Set Site) := hK0.symm
    have hKne : K0.Nonempty := ⟨0, by
      have := mem_cluster_self ω 0
      rw [hK0'] at this
      exact_mod_cast this⟩
    rw [← ENNReal.tsum_mul_right]
    -- the term of a finite cluster `F0` against the tuple `![K0, F0]`
    have hgen : ∀ (F0 : Finset Site), (F0 : Set Site) ∈ clusters ω →
        ((cluster ω 0).encard : ℝ≥0∞) * ((F0 : Set Site).encard : ℝ≥0∞) *
          mergeRate L (cluster ω 0) (F0 : Set Site) *
          ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
            (F0 : Set Site)) (cluster ω 0)) =
        (pathWeight L (![K0, F0] : Fin 2 → Finset Site) * 1 *
          ∑ b ∈ (![K0, F0] : Fin 2 → Finset Site) 0, ∑ c ∈ (![K0, F0] : Fin 2 → Finset Site)
            (Fin.rev 0), psiE L β (pathUnion (![K0, F0] : Fin 2 → Finset Site)) b c) *
          (ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2))⁻¹ := by
      intro F0 hF0
      obtain ⟨y, hy⟩ := hF0
      have hF0ne : F0.Nonempty := ⟨y, by
        have := mem_cluster_self ω y
        rw [hy] at this
        exact_mod_cast this⟩
      rw [hK0', finLift_coe, finLift_coe, term_eq hL hβ K0 F0 hKne hF0ne, pathWeight_two,
        pathUnion_two, rev_zero_two, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sum_psi hβ]
    refine tsum_eq_tsum_of_ne_zero_bij (fun A => ⟨(A.1.1 1 : Set Site), ⟨A.1.2.1 1, fun h => ?_⟩⟩)
      ?_ ?_ ?_
    · have := A.1.2.2.1 (a₁ := 1) (a₂ := 0) (h.trans A.1.2.2.2.symm)
      exact absurd this (by decide)
    · intro A A' h
      have h1 : A.1.1 1 = A'.1.1 1 := Finset.coe_injective (congrArg Subtype.val h)
      have h0 : A.1.1 0 = A'.1.1 0 := by
        apply Finset.coe_injective
        have e0 : ((A.1.1 0 : Finset Site) : Set Site) = cluster ω 0 := A.1.2.2.2
        have e0' : ((A'.1.1 0 : Finset Site) : Set Site) = cluster ω 0 := A'.1.2.2.2
        rw [e0, e0']
      apply Subtype.ext
      apply Subtype.ext
      funext j
      fin_cases j
      · exact h0
      · exact h1
    · rintro ⟨Fs, hFs⟩ hF
      have hfin : Fs.Finite := by
        by_contra hinf
        apply hF
        show _ = (0 : ℝ≥0∞)
        simp [finLift, hinf]
      obtain ⟨F0, hF0⟩ := hfin.exists_finset_coe
      subst hF0
      have hcl : (F0 : Set Site) ∈ clusters ω := hFs.1
      have hmem : (fun j => ((![K0, F0] : Fin 2 → Finset Site) j : Set Site)) ∈
          cycleTuples 2 ω (cluster ω 0) := by
        rw [hK0']
        exact (mem_tuple_iff ω K0 F0).2 ⟨by rw [← hK0']; exact ⟨0, rfl⟩, hcl, by
          rw [← hK0']; exact hFs.2⟩
      refine ⟨⟨⟨![K0, F0], hmem⟩, ?_⟩, ?_⟩
      · intro h0
        apply hF
        exact (hgen F0 hcl).trans h0
      · rfl
    · intro A
      have hA := tuple_apply ω (cluster ω 0) A.1
      have hA0 : A.1.1 0 = K0 := by
        apply Finset.coe_injective
        have e0 : ((A.1.1 0 : Finset Site) : Set Site) = cluster ω 0 := A.1.2.2.2
        rw [e0, hK0']
      have hAeq : A.1.1 = ![K0, A.1.1 1] := by
        conv_lhs => rw [hA]
        rw [hA0]
      have key : (pathWeight L A.1.1 * 1 * ∑ b ∈ A.1.1 0, ∑ c ∈ A.1.1 (Fin.rev 0),
          psiE L β (pathUnion A.1.1) b c) =
          (pathWeight L (![K0, A.1.1 1] : Fin 2 → Finset Site) * 1 *
            ∑ b ∈ (![K0, A.1.1 1] : Fin 2 → Finset Site) 0, ∑ c ∈ (![K0, A.1.1 1] :
              Fin 2 → Finset Site) (Fin.rev 0), psiE L β (pathUnion
                (![K0, A.1.1 1] : Fin 2 → Finset Site)) b c) := by
        conv_lhs => rw [hAeq]
      exact (hgen (A.1.1 1) (A.1.2.1 1)).trans (congrArg (· * _) key.symm)
  · have hz : ∀ F : {F : Set Site // F ∈ clusters ω ∧ F ≠ cluster ω 0},
        ((cluster ω 0).encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) (cluster ω 0)) = 0 := fun F => by
      simp [finLift, hK]
    simp only [hz, tsum_zero]
    have hE : IsEmpty {A : Fin 2 → Finset Site //
        (fun j => (A j : Set Site)) ∈ cycleTuples 2 ω (cluster ω 0)} :=
      ⟨fun A => hK (by rw [← A.2.2.2]; exact (A.1 0).finite_toSet)⟩
    simp

end Auxiliary533
end Z6

end
