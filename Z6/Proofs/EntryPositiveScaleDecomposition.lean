module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-!
# Positive scale decomposition (conditional on the dyadic inputs)

The conclusion is combined from them by taking the sum of the constants of the two bounds that
depend on the orders.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- An upper bound `ofReal (C₁ * X)` is monotone in the nonnegative constant `C₁`. -/
private lemma ofReal_le_ofReal_of_mul_eq {C₁ C₂ X E₁ E₂ : ℝ} (h0 : 0 ≤ C₁) (h : C₁ ≤ C₂)
    (e₁ : E₁ = C₁ * X) (e₂ : E₂ = C₂ * X) :
    ENNReal.ofReal E₁ ≤ ENNReal.ofReal E₂ := by
  subst e₁ e₂
  rcases le_total 0 X with hX | hX
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hX)
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    exact zero_le

theorem entry_positive_scale_decomposition_of_inputs
    (h_entry_dyadic_positive_pieces :
      ∀ (c C₀ : ℝ), 0 < c → 0 < C₀ → ∀ (a r : ℕ), 1 ≤ r → r ≤ 3 →
      ∃ C : ℝ, 0 < C ∧
      ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let χ := chiReal L β
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        c ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
        (let τγ := twoPoint L γ
         let τγ2 := τγ ⋆ᵣ₊ τγ
         (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
           ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) +
            ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')))
    (h_entry_dyadic_weighted_loop :
      ∀ (c C₀ : ℝ), 0 < c → 0 < C₀ → ∀ (a b r s m : ℕ), 1 ≤ r → r ≤ 3 → 1 ≤ s →
      s ≤ 3 → 1 ≤ m → m ≤ 2 → 3 < r + s + m →
      ∃ C : ℝ, 0 < C ∧
      ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let χ := chiReal L β
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        c ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
        (let τγ := twoPoint L γ
         let τγ2 := τγ ⋆ᵣ₊ τγ
         (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
           ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)))
    (h_entry_dyadic_kernel_norms :
      ∀ (c C₀ : ℝ), 0 < c → 0 < C₀ →
      ∃ Cnorm : ℝ, 0 < Cnorm ∧
      ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let χ := chiReal L β
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        c ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
        (let τγ := twoPoint L γ
         let τγ2 := τγ ⋆ᵣ₊ τγ
         (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
           ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
      let K1 := J ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
      let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
      (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
      (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
      (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
      (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2))
    (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) :
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
    (3 < r + s + m →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
    (let K1 := J ⋆ᵣ₊ τ
     let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
     let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
     (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
     (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
     (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
       ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
     (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
     (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)) := by
  obtain ⟨Cnorm, hCnorm, hK⟩ := h_entry_dyadic_kernel_norms c C₀ hc hC₀
  refine ⟨Cnorm, hCnorm, fun a b r s m hr hr' hs hs' hm hm' => ?_⟩
  obtain ⟨Cp, hCp, hP⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ a r hr hr'
  by_cases h3 : 3 < r + s + m
  · obtain ⟨Cw, hCw, hW⟩ :=
      h_entry_dyadic_weighted_loop c C₀ hc hC₀ a b r s m hr hr' hs hs' hm hm' h3
    have hpC : Cp ≤ Cp + Cw := le_add_of_nonneg_right hCw.le
    have hwC : Cw ≤ Cp + Cw := le_add_of_nonneg_left hCp.le
    refine ⟨Cp + Cw, add_pos hCp hCw, fun L hL β hβ => ?_⟩
    intro J τ χ atom convPow H
    refine ⟨?_, fun _ => ?_, ?_⟩
    · obtain ⟨pieces, h1, h2⟩ := hP L hL β hβ H
      refine ⟨pieces, h1, fun n hn => ?_⟩
      dsimp only
      obtain ⟨e1, e2, e3⟩ := h2 n hn
      refine ⟨le_trans e1 (ofReal_le_ofReal_of_mul_eq hCp.le hpC
        (X := ((2 : ℝ) ^ n) ^ r) (by ring) (by ring)), ?_, fun m' hm1 hm2 => ?_⟩
      · exact le_trans e2 (ofReal_le_ofReal_of_mul_eq hCp.le hpC
          (X := entryJ L * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3) (by ring) (by ring))
      · exact le_trans (e3 m' hm1 hm2) (ofReal_le_ofReal_of_mul_eq hCp.le hpC
          (X := ((2 : ℝ) ^ n) ^ r * (entryQJ L * (2 : ℝ) ^ n) ^ m') (by ring) (by ring))
    · exact le_trans (hW L hL β hβ H) (ofReal_le_ofReal_of_mul_eq hCw.le hwC
        (X := entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)) (by ring) (by ring))
    · exact hK L hL β hβ H
  · refine ⟨Cp, hCp, fun L hL β hβ => ?_⟩
    intro J τ χ atom convPow H
    exact ⟨hP L hL β hβ H, fun h => absurd h h3, hK L hL β hβ H⟩

end Z6
