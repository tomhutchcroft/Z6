module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Triple-contact pair moments -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary242

/-- For `L` large the stopped scale `λ` is at most one. -/
theorem lambda_le_one {L : ℕ} (hL : 1 ≤ L) {c₀ : ℝ} (hLc : ⌈c₀⁻¹⌉₊ ≤ L)
    {δ M : ℝ} {K K' : ℕ → ℝ} {T : ℝ} (H : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β)
    (hT : flowTime L β ≤ T) : 0 < flowLambda L β ∧ flowLambda L β ≤ 1 := by
  obtain ⟨hb, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  refine ⟨flowLambda_pos hL (by linarith) hβ', hlam.trans ?_⟩
  have hr : (L : ℝ) ≤ (rangeCount L : ℝ) := by
    exact_mod_cast (by have := two_mul_le_rangeCount L; omega : L ≤ rangeCount L)
  have hrpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hc : c₀⁻¹ ≤ (rangeCount L : ℝ) :=
    (Nat.le_ceil _).trans (((by exact_mod_cast hLc : (⌈c₀⁻¹⌉₊ : ℝ) ≤ L)).trans hr)
  rw [entryJ, ← div_eq_mul_inv, div_le_one hrpos]
  exact hc

end Auxiliary242

theorem triple_contact_pair_moments_of_inputs
    (h_triple_contact_exponent_gains :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let κ : ℝ := 11/5000
            let κS : ℝ := 23/1000
            let ι₀ : ℝ := 1/100000
            let ι₁ : ℝ := 1/500
            let ι₂ : ℝ := 3/2000
            let θ := 2/7 + 8*δ
            2*κ - ι₀ = 0.00439 ∧
            κS - 6*κ - 7*ι₀ - ι₁ - 2*ι₂ = 0.00473 ∧
            0.0051 < 1 - 3*θ - 8*κ - 5*κS - 7*ι₀ - ι₁ - 2*ι₂ ∧
            pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)))
    (h_higher_triple_contact_pair_moment :
      ∀ (j : ℕ) (_ : 2 < j)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (C * d ^ (1 + 1/500 : ℝ)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧
        pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)) := by
  obtain ⟨C, hC, L₁, hL₁⟩ := h_triple_contact_exponent_gains δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C, hC, fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl | hj2
  · refine ⟨C, hC, max (max L₁ 1) ⌈c₀⁻¹⌉₊, fun L hL T H β hβ hs ht => ?_⟩
    have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
    have hL2 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
    have hL3 : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans hL
    obtain ⟨_, _, _, h⟩ := hL₁ L hL1 T H β hβ hs ht
    obtain ⟨hpos, hle⟩ := Auxiliary242.lambda_le_one hL2 hL3 H hβ hs ht
    refine ⟨h, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num)
  · obtain ⟨Cj, hCj, L₂, hL₂⟩ :=
      h_higher_triple_contact_pair_moment j hj2 δ M c₀ K K' hδ hc₀ hc₀₁
    refine ⟨Cj, hCj, max L₁ L₂, fun L hL T H β hβ hs ht => ?_⟩
    obtain ⟨_, _, _, h⟩ := hL₁ L ((le_max_left _ _).trans hL) T H β hβ hs ht
    exact ⟨h, hL₂ L ((le_max_right _ _).trans hL) T H β hβ hs ht⟩

end Z6

end
