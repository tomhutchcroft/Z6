/-
Copyright (c) 2026 Tom Hutchcroft. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hutchcroft
-/
module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Polynomial tests of one and two contacts (conditional form) -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem polynomial_tests_of_one_and_two_contacts_of_inputs
    (h_one_contact_weighted_polynomial_threshold : ∀ (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
      (s : ℕ) (hs : 4 / ε ≤ (s : ℝ))
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                  ENNReal.ofReal (interaction L ((c : Site) - b)) *
                    ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
          let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
            let q := (pivotalDist ω c y : ℝ) /
              (clockScale L β * Real.sqrt (normalizedVolume L β F))
            ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
              (1 + finLift (shapeSpread L β) A) ^ j₂ *
              (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
          one (fun ω A F c y => Y A F * g ω A F c y) ≤
            ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ∧
          ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ≤
            ENNReal.ofReal ((6 + C) * lam ^ (1 - ε / 2)))
    (h_two_contact_polynomial_reduction_to_one : ∀ (j₁ j₂ j₃ j₄ : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
              (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                  (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                    f ω A F v w (fun j => x j) (fun j => y j)) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                  ENNReal.ofReal (interaction L ((c : Site) - b)) *
                    ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
          let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
            let q := (pivotalDist ω c y : ℝ) /
              (clockScale L β * Real.sqrt (normalizedVolume L β F))
            ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
              (1 + finLift (shapeSpread L β) A) ^ j₂ *
              (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
          (∀ (ω : Bond → Bool) (c₁ c₂ y : Site), c₂ ∈ cluster ω c₁ → y ∈ cluster ω c₁ →
            pivotalDist ω c₁ c₂ ≤ pivotalDist ω c₁ y + pivotalDist ω c₂ y) ∧
          two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤
            (2 : ℝ≥0∞) ^ (j₄ + 1) * one (fun ω A F c y => Y A F * g ω A F c y))
    (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) ∧
        one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) := by
  obtain ⟨C₁, hC₁, L₁, hL₁⟩ :=
    h_one_contact_weighted_polynomial_threshold ε hε j₁ j₂ j₃ j₄ ⌈4 / ε⌉₊ (Nat.le_ceil _)
      δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L₂, hL₂⟩ := h_two_contact_polynomial_reduction_to_one j₁ j₂ j₃ j₄ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨N, hN⟩ := exists_nat_ge c₀⁻¹
  refine ⟨2 ^ (j₄ + 1) * (6 + C₁), by positivity, max (max L₁ L₂) (max 1 N), ?_⟩
  intro L hLL T H β hβ hs hTβ
  have h1 : L₁ ≤ L := le_trans (le_trans (le_max_left L₁ L₂) (le_max_left _ (max 1 N))) hLL
  have h2 : L₂ ≤ L := le_trans (le_trans (le_max_right L₁ L₂) (le_max_left _ (max 1 N))) hLL
  have h3 : 1 ≤ L := le_trans (le_trans (le_max_left 1 N) (le_max_right _ _)) hLL
  have h4 : N ≤ L := le_trans (le_trans (le_max_right 1 N) (le_max_right _ _)) hLL
  intro Site G χ lam two one Y g
  have hthr := hL₁ L h1 T H β hβ hs hTβ
  have hred := (hL₂ L h2 T H β hβ hs hTβ).2
  obtain ⟨hHalf, hLamLe⟩ := Z6.Auxiliary269.lambda_le_of_stopped h3 H hβ hs hTβ
  have hβpos : (0 : ℝ) < (β : ℝ) := by linarith
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hβ
  have hlampos : 0 < lam := flowLambda_pos h3 hβpos hβ'
  have hD : (0 : ℝ) < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos h3
  have hNL : N ≤ rangeCount L := by
    have := two_mul_le_rangeCount L
    omega
  have hcount : c₀⁻¹ ≤ (rangeCount L : ℝ) := hN.trans (by exact_mod_cast hNL)
  have hle1 : lam ≤ 1 := by
    refine hLamLe.trans ?_
    rw [entryJ, ← div_eq_mul_inv, div_le_one hD]
    exact hcount
  have hpow : lam ^ (1 - ε / 2) ≤ lam ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hlampos hle1 (by linarith)
  have hOne : one (fun ω A F c y => Y A F * g ω A F c y) ≤
      ENNReal.ofReal ((6 + C₁) * lam ^ (1 - ε / 2)) :=
    hthr.1.trans hthr.2
  have hpowcast : (2 : ℝ≥0∞) ^ (j₄ + 1) = ENNReal.ofReal (2 ^ (j₄ + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hmulcast : ∀ X : ℝ, (2 : ℝ≥0∞) ^ (j₄ + 1) * ENNReal.ofReal X =
      ENNReal.ofReal (2 ^ (j₄ + 1) * X) := by
    intro X
    rw [ENNReal.ofReal_mul (by positivity), hpowcast]
  have h2pow : (1 : ℝ) ≤ 2 ^ (j₄ + 1) := one_le_pow₀ (by norm_num)
  have hp6 : 0 ≤ (6 + C₁) * lam ^ (1 - ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hlampos.le _)
  have hmon : (6 + C₁) * lam ^ (1 - ε / 2) ≤ (6 + C₁) * lam ^ (1 - ε) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  have hkey2 : (2 : ℝ) ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε / 2)) ≤
      2 ^ (j₄ + 1) * (6 + C₁) * lam ^ (1 - ε) := by
    have hm : (2 : ℝ) ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε / 2)) ≤
        (2 : ℝ) ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_left hmon (by positivity)
    calc (2 : ℝ) ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε / 2))
        ≤ (2 : ℝ) ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε)) := hm
      _ = 2 ^ (j₄ + 1) * (6 + C₁) * lam ^ (1 - ε) := by ring
  have hstep : (2 : ℝ≥0∞) ^ (j₄ + 1) * one (fun ω A F c y => Y A F * g ω A F c y) ≤
      (2 : ℝ≥0∞) ^ (j₄ + 1) * ENNReal.ofReal ((6 + C₁) * lam ^ (1 - ε / 2)) := by
    gcongr
  have hfinal : (2 : ℝ≥0∞) ^ (j₄ + 1) * ENNReal.ofReal ((6 + C₁) * lam ^ (1 - ε / 2)) ≤
      ENNReal.ofReal (2 ^ (j₄ + 1) * (6 + C₁) * lam ^ (1 - ε)) := by
    rw [hmulcast]
    exact ENNReal.ofReal_le_ofReal hkey2
  have hm2 : (6 + C₁) * lam ^ (1 - ε) ≤ 2 ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε)) :=
    le_mul_of_one_le_left hp6 h2pow
  refine ⟨?_, ?_⟩
  · exact hred.trans (hstep.trans hfinal)
  · refine hOne.trans (ENNReal.ofReal_le_ofReal ?_)
    calc (6 + C₁) * lam ^ (1 - ε / 2) ≤ (6 + C₁) * lam ^ (1 - ε) := hmon
      _ ≤ 2 ^ (j₄ + 1) * ((6 + C₁) * lam ^ (1 - ε)) := hm2
      _ = 2 ^ (j₄ + 1) * (6 + C₁) * lam ^ (1 - ε) := by ring

end Z6

end
