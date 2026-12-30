module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
import Z6.Foundations.TreeGraphBounds

/-!
# Marked transform tree limit and volume moments

The conditional form of `marked_transform_tree_limit_and_volume_moments`: the three-leaf limit
covers `n = 1`, the pendant induction covers `n ≥ 2`, and the volume-biased moments are the third
input.
-/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary784

private theorem prod_sub_eq' (S : Finset (Finset (Fin 2)))
    (hS : S = {{0}, {1}, Finset.univ}) (g : ↥S → ℝ) :
    ∏ A, g A = g ⟨{0}, by simp [hS]⟩ * g ⟨{1}, by simp [hS]⟩ * g ⟨Finset.univ, by simp [hS]⟩ := by
  subst hS
  have h1 : ∏ A, g A = ∏ A ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))),
      (if h : A ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) then g ⟨A, h⟩ else 1) := by
    rw [← Finset.prod_coe_sort ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2)))
      (fun A => if h : A ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) then
        g ⟨A, h⟩ else 1)]
    exact Finset.prod_congr rfl fun A _ => by simp
  rw [h1]
  have n1 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have n2 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have n3 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  rw [Finset.prod_insert (by simp [n1, n2]), Finset.prod_pair n3]
  simp [mul_assoc]

private theorem tree_sum_one (w : Fin 3 → EuclideanSpace ℝ (Fin 6)) (hw : ∑ i, w i = 0)
    (hcard : (trivalentTrees 1).card = 1) :
    (∑ T : ↥(trivalentTrees 1), ∏ A : ↥T.1,
        profilePsi (trivalentEdgeFrequency w T A) : ℝ) = ∏ i, profilePsi (w i) := by
  have hc : (Finset.univ : Finset ↥(trivalentTrees 1)).card = 1 := by
    rw [Finset.card_univ, Fintype.card_coe]; exact hcard
  obtain ⟨T0, hT0⟩ := Finset.card_eq_one.1 hc
  rw [hT0, Finset.sum_singleton]
  rw [prod_sub_eq' T0.1 (Auxiliary13.shape_two T0)
    (fun A => profilePsi (trivalentEdgeFrequency w T0 A))]
  simp only [trivalentEdgeFrequency, Fin.prod_univ_three]
  have h0 : w 0 = -(w 1 + w 2) := by
    rw [Fin.sum_univ_three] at hw
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hw)
  have e : profilePsi (w 0) = profilePsi (w 1 + w 2) := by
    unfold profilePsi; rw [h0, norm_neg]
  rw [e]
  simp [Fin.sum_univ_two]
  ring

end Auxiliary784

theorem marked_transform_tree_limit_and_volume_moments_of_inputs
    (h_three_mark_pendant_quotient_tends_to_one :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ R ≥ (0 : ℝ),
      (∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          0 < corrLength L βt ∧
          (∀ v ∈ Set.Icc (0 : ℝ) H, ∃ βs : ℝ≥0, βs ≤ βt ∧
            flowTime L βs = flowTime L βt - v ∧
            |corrLength L βs / corrLength L βt - Real.exp (-v / 2)| < ε) ∧
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let Y := fun b : ℝ≥0 =>
                  markedTransform L b h hh / ((∏ i, F22.psiAtFrequency L b (h i) : ℝ) : ℂ)
                ‖Y βt - Y βs‖ < ε) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
          (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧
            let P : ℂ := ((∏ i, profilePsi (w i) : ℝ) : ℂ)
            ‖markedTransform L β h hh / P - 1‖ < ε ∧ ‖markedTransform L β h hh - P‖ < ε)
    (h_marked_transform_tree_limit_by_pendant_induction :
    (∀ n : ℕ, 2 ≤ n → ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6))
        (T : ↥(trivalentTrees n)),
      let E := T.1.attach.filter fun A => 2 ≤ A.1.card ∧ A.1 ≠ univ
      let m := n - 1
      let p := fun (r : ℝ) (A : ↥T.1) =>
        profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)
      let f := fun (r : ℝ) => r ^ (m - 1) * (∏ A ∈ E, p r A) * (∑ A ∈ E, p r A)
      E.card = m ∧
      (∀ r > (0 : ℝ), HasDerivAt (fun r => r ^ m * ∏ A ∈ E, p r A) (f r) r) ∧
      IntervalIntegrable f volume 0 1 ∧ (∫ r in (0 : ℝ)..1, f r) = ∏ A ∈ E, p 1 A) ∧
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 2 ≤ n → ∀ R ≥ (0 : ℝ),
      (∃ C > (0 : ℝ), ∀ H ≥ (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
                let a := fun b : ℝ =>
                  ((n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * ∑ i, (1 - ψ b i)) *
                    (flowG L b * chiReal L b)
                let Y := markedTransform L βs h hh / ((∏ i, ψ βs i : ℝ) : ℂ)
                IntervalIntegrable a volume (βs : ℝ) (βt : ℝ) ∧
                ‖Real.exp (-(∫ b in (βs : ℝ)..(βt : ℝ), a b)) • Y‖ ≤
                  C * Real.exp (-((n : ℝ) - 1) * H)) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε)
    (h_volume_biased_moments_tend_to_odd_double_factorial :
    (∀ j : ℕ, (trivalentTrees j).card = (2 * j - 1)‼) ∧
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
        M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      (∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε) ∧
      ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
          M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε := by
  obtain ⟨L1, hL1⟩ := h_three_mark_pendant_quotient_tends_to_one
  obtain ⟨L2, hL2⟩ := h_marked_transform_tree_limit_by_pendant_induction.2
  obtain ⟨L3, hL3⟩ := h_volume_biased_moments_tend_to_odd_double_factorial.2
  refine ⟨max L1 (max L2 L3), fun L hL => ⟨?_, ?_⟩⟩
  · intro n hn R hR ε hε
    rcases Nat.eq_or_lt_of_le hn with h1 | h2
    · subst h1
      obtain ⟨t₀, ht⟩ := (hL1 L (le_trans (le_max_left _ _) hL) R hR).2 ε hε
      refine ⟨t₀, fun β hβ hβt w hw hwR => ?_⟩
      obtain ⟨hh, hpos, -, hP⟩ := ht β hβ hβt w hw hwR
      refine ⟨hh, hpos, ?_⟩
      have hcard : (trivalentTrees 1).card = 1 := by
        rw [h_volume_biased_moments_tend_to_odd_double_factorial.1 1]
        decide
      rw [Auxiliary784.tree_sum_one w hw hcard]
      exact hP
    · exact (hL2 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) n h2 R hR).2 ε hε
  · intro j ε hε
    exact hL3 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) j ε hε

end Z6
