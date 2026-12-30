module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Foundations.EntryParameters

/-!
# Entry initial walk comparison

The constants are the maxima of those of the inputs.
-/

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

public section

namespace Z6

theorem entry_initial_walk_comparison_of_inputs
    (h_entry_walk_heat_kernel :
      ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
      ∀ L : ℕ, 1 ≤ L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
        let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d θ := 1 - (Jhat θ).re
        (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
          ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
        Integrable (fun θ => ‖Jhat θ‖) volume ∧
        (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
        (∀ θ, torusFreqNorm θ ≤ radius / L →
          c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
          d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ))
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_entry_walk_initial_scalar_limits :
      let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      (∀ L : ℕ, 1 ≤ L →
        (βe L : ℝ≥0∞) < criticalIntensity L ∧ 0 < entryQJ L ∧
        0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
      Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0)) :
    ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
      let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d θ := 1 - (Jhat θ).re
      (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
        ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
      Integrable (fun θ => ‖Jhat θ‖) volume ∧
      (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
      (∀ θ, torusFreqNorm θ ≤ radius / L →
        c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
        d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
      (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
      (∀ β : ℝ≥0, β ≤ βe L →
        let χ := chiReal L β
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
      0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0) := by
  obtain ⟨C1, c, r, hC1, hc, hr, H1⟩ := h_entry_walk_heat_kernel
  obtain ⟨C2, hC2, H2⟩ := h_entry_walk_initial_bounds
  obtain ⟨Hs1, Hs2, Hs3, Hs4, Hs5⟩ := h_entry_walk_initial_scalar_limits
  have hCle1 : C1 ≤ max C1 C2 := le_max_left _ _
  have hCle2 : C2 ≤ max C1 C2 := le_max_right _ _
  have hCpos : 0 < max C1 C2 := lt_of_lt_of_le one_pos (hC2.trans hCle2)
  refine ⟨max C1 C2, c, r, hC2.trans hCle2, hc, hr, ?_⟩
  intro βe
  refine ⟨?_, Hs2, Hs3, Hs4, Hs5⟩
  intro L hL J atom Jpow Jhat d
  obtain ⟨a1, a2, a3, a4, a5⟩ := H1 L hL
  have hb := H2 L hL
  have hJ := entryJ_pos hL
  refine ⟨?_, a2, ?_, ?_, a5, ?_, (Hs1 L hL).2⟩
  · intro n hn
    refine (a1 n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCle1 hJ.le) (by positivity)
  · exact a3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCle1 hJ.le) (by positivity))
  · intro θ hθ
    exact ⟨(a4 θ hθ).1, (a4 θ hθ).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle1 (by positivity))
        (by positivity))⟩
  · intro β hβ χ τ τ2
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hb β hβ
    have hJr : 0 < entryJ L ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hJ _
    have hβlt : (β : ℝ) < 1 := by
      have : (β : ℝ) ≤ ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal : ℝ) := by exact_mod_cast hβ
      have h2 : ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal : ℝ) < 1 := by
        rw [Real.coe_toNNReal']
        exact max_lt (by linarith) one_pos
      linarith
    have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
    have hinv : 0 ≤ (1 - (β : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
    have hlog : 0 ≤ Real.log ((1 - (β : ℝ))⁻¹) := by
      apply Real.log_nonneg
      rw [one_le_inv₀ (by linarith)]
      linarith
    have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
    refine ⟨b1, b2, b3, ?_, ?_, ?_, ?_, b13, ?_⟩
    · exact b6.trans' (mul_le_mul_of_nonneg_right
        (inv_anti₀ (lt_of_lt_of_le one_pos hC2) hCle2) hinv)
    · exact b7.trans (mul_le_mul_of_nonneg_right hCle2 hinv)
    · have hlb : 0 ≤ C2 * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) :=
        mul_nonneg (mul_nonneg (by linarith) hJ.le) (by linarith)
      have hK3 : ((J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) 0).toReal ≤
          C2 * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) :=
        ENNReal.toReal_le_of_le_ofReal hlb (le_trans (le_iSup _ 0) b11)
      exact b10.trans (hK3.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCle2 hJ.le) (by linarith)))
    · exact b12.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle2 hJ.le) hχ))
    · exact b14.trans (mul_le_mul_of_nonneg_right hCle2 (sq_nonneg _))
