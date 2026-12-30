module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Polynomial covariant merger factorization

Truncate both tests at a large normalized volume `H` (uniform truncation), then apply the
bounded-test factorization to the truncated, still covariant, tests.
-/

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary804

open scoped Pointwise

theorem encard_vadd_eq (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    (x +ᵥ A).encard = A.encard := by
  rw [← Set.image_vadd]
  exact (add_right_injective x).injOn.encard_image

theorem normalizedVolume_vadd (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    normalizedVolume L β (x +ᵥ A) = normalizedVolume L β A := by
  simp only [normalizedVolume, encard_vadd_eq]

theorem isCovariant_cut (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (H : ℝ)
    (f : Set (Fin 6 → ℤ) → ℂ) (hf : IsCovariant θ f) :
    IsCovariant θ (fun A => if normalizedVolume L β A ≤ H then f A else 0) := by
  intro A hA x
  simp only [normalizedVolume_vadd, hf A hA x]
  by_cases h : normalizedVolume L β A ≤ H <;> simp [h]

end Auxiliary804

theorem polynomial_covariant_merger_factorization_of_inputs
    (h_bounded_covariant_merger_factorization :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (R Bf Bg : ℝ), 0 ≤ R → 0 ≤ Bf → 0 ≤ Bg →
        ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β → ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
          ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
            (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ Bf ∧ ‖g A‖ ≤ Bg) →
            let X := fourierMark θ
            let inner := clusterInner L β
            ‖inner f (contactOperator L β g) - inner f X * inner X g‖ < ε)
    (h_polynomial_merger_forms_uniformly_truncatable :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ, ∃ t₀ : ℝ,
        let Site := Fin 6 → ℤ
        let D (b : ℝ≥0) := finLift (attachRate L b 1)
        let B (b : ℝ≥0) (f : Set Site → ℂ) :=
          volumeBiased L b (fun A => ENNReal.ofReal (D b A) * ‖f A‖ₑ ^ 2)
        let U (b : ℝ≥0) (f : Set Site → ℂ) := volumeBiased L b (fun A => ‖f A‖ₑ ^ 4)
        let envelope (b : ℝ≥0) (f g : Set Site → ℂ) :=
          ∀ A : Finset Site, ‖f A‖ ≤ 1 + normalizedVolume L b A ^ m ∧
            ‖g A‖ ≤ 1 + normalizedVolume L b A ^ m
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ θ f g, IsCovariant θ f → IsCovariant θ g → envelope β f g →
            let p := clusterInner L β f (contactOperator L β g)
            eta1 L β < ⊤ ∧ B β f < ⊤ ∧ B β g < ⊤ ∧ U β f < ⊤ ∧ U β g < ⊤ ∧
            ‖p‖ₑ ≤ B β f ^ (1 / 2 : ℝ) * B β g ^ (1 / 2 : ℝ) ∧
            B β f ^ (1 / 2 : ℝ) * B β g ^ (1 / 2 : ℝ) ≤
              (1 + eta1 L β) ^ (1 / 2 : ℝ) * U β f ^ (1 / 4 : ℝ) * U β g ^ (1 / 4 : ℝ)) ∧
        ∀ ε > (0 : ℝ), ∃ H₀ : ℝ, ∀ H ≥ H₀,
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ θ f g, IsCovariant θ f → IsCovariant θ g → envelope β f g →
            let cut (a : Set Site → ℂ) (A : Set Site) := if normalizedVolume L β A ≤ H then a A else 0
            let T := contactOperator L β
            let inner := clusterInner L β
            let X := fourierMark θ
            ‖inner f (T g) - inner (cut f) (T g)‖ +
              ‖inner (cut f) (T g) - inner (cut f) (T (cut g))‖ +
              ‖inner f X * inner X g - inner (cut f) X * inner X g‖ +
              ‖inner (cut f) X * inner X g - inner (cut f) X * inner X (cut g)‖ < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
        ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
          (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m ∧
            ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
          let X := fourierMark θ
          let inner := clusterInner L β
          ‖inner f (contactOperator L β g) - inner f X * inner X g‖ < ε := by
  obtain ⟨L₁, hL₁⟩ := h_bounded_covariant_merger_factorization
  obtain ⟨L₂, hL₂⟩ := h_polynomial_merger_forms_uniformly_truncatable
  refine ⟨max L₁ L₂, fun L hL m R hR ε hε => ?_⟩
  obtain ⟨t₂, hT, hTr⟩ := hL₂ L (le_trans (le_max_right _ _) hL) m
  obtain ⟨H₀, hH₀⟩ := hTr (ε / 2) (by positivity)
  set H : ℝ := max H₀ 0 with hHdef
  have hH0 : 0 ≤ 1 + H ^ m := by positivity
  obtain ⟨t₁, ht₁⟩ := hL₁ L (le_trans (le_max_left _ _) hL) R (1 + H ^ m) (1 + H ^ m) hR hH0 hH0
    (ε / 2) (by positivity)
  refine ⟨max t₁ t₂, fun β hβ ht θ hθ f g hf hg henv => ?_⟩
  have ht1 : t₁ ≤ flowTime L β := le_trans (le_max_left _ _) ht
  have ht2 : t₂ ≤ flowTime L β := le_trans (le_max_right _ _) ht
  have hS := hH₀ H (le_max_left _ _) β hβ ht2 θ f g hf hg henv
  have hcf := Auxiliary804.isCovariant_cut L β θ H f hf
  have hcg := Auxiliary804.isCovariant_cut L β θ H g hg
  have hB := ht₁ β hβ ht1 θ hθ _ _ hcf hcg (by
    intro A
    have hnn := Auxiliary214.normalizedVolume_nonneg hβ (A : Set (Fin 6 → ℤ))
    have key : ∀ a : Set (Fin 6 → ℤ) → ℂ, ‖a A‖ ≤ 1 + normalizedVolume L β A ^ m →
        ‖(if normalizedVolume L β (A : Set (Fin 6 → ℤ)) ≤ H then a A else 0)‖ ≤ 1 + H ^ m := by
      intro a ha
      split_ifs with h
      · exact ha.trans (by gcongr)
      · simpa using hH0
    exact ⟨key f (henv A).1, key g (henv A).2⟩)
  simp only [] at hS hB ⊢
  set inner := clusterInner L β
  set X := fourierMark θ
  set T := contactOperator L β
  set cf : Set (Fin 6 → ℤ) → ℂ := fun A => if normalizedVolume L β A ≤ H then f A else 0
  set cg : Set (Fin 6 → ℤ) → ℂ := fun A => if normalizedVolume L β A ≤ H then g A else 0
  have e : inner f (T g) - inner f X * inner X g =
      (inner f (T g) - inner cf (T g)) + (inner cf (T g) - inner cf (T cg)) +
      (inner cf (T cg) - inner cf X * inner X cg) +
      (inner cf X * inner X cg - inner cf X * inner X g) -
      (inner f X * inner X g - inner cf X * inner X g) := by ring
  rw [e]
  calc _ ≤ ‖inner f (T g) - inner cf (T g)‖ + ‖inner cf (T g) - inner cf (T cg)‖ +
      ‖inner cf (T cg) - inner cf X * inner X cg‖ +
      ‖inner cf X * inner X cg - inner cf X * inner X g‖ +
      ‖inner f X * inner X g - inner cf X * inner X g‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ < ε := by
        have h4 : ‖inner cf X * inner X cg - inner cf X * inner X g‖ =
            ‖inner cf X * inner X g - inner cf X * inner X cg‖ := norm_sub_rev _ _
        rw [h4]
        linarith [norm_nonneg (inner cf X * inner X cg - inner cf X * inner X g)]

end Z6
