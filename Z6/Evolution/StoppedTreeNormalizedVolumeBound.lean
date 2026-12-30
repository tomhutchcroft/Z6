module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.TreeGraph
import Z6.Foundations.FlowVariables

/-! # Stopped tree normalized volume bound -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem stopped_tree_normalized_volume_bound_of_inputs
    (h_exploration_score : ∀ (L : ℕ) (hL : 1 ≤ L),
      (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
          (Y : List (Bond × Bool) → ℝ),
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω, next (run ω N) = none) →
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∃ C, ∀ T, |Y T| ≤ C) →
        ∀ β : ℝ, 0 < β →
          HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
            (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
          ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
          ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
            β⁻¹ ^ 2 *
              ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        (β : ℝ) ≤ flowB L β)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              (let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧
                lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
              (let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
                flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
                c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
          (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
            |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
            (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
              flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
                flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
            (∀ βs : ℝ≥0, βs ≤ βt →
              flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
              let d := flowLambda L βt
              let ε := Cw * d * Real.log (1 / d)
              let h := flowTime L βt - flowTime L βs
              flowLambda L βs ≤ 2 * d ∧
                |flowG L βs / flowG L βt - 1| ≤ ε ∧
                |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
                |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
            (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
              flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
              flowTime L β ≤ Ct / flowLambda L β ∧
              c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
              (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
              (let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
              let E := rootBracket L β (fun ω A =>
                ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                    (mergeRate L A C / ENNReal.ofReal (G * χ))) /
                  ENNReal.ofReal (G * χ ^ 2)
              lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧ p₂ ≤ 6 * flowLambda L β ∧
                lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
              (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := flowG L β * chiReal L β / aβ
              nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
                Ca * flowLambda L β ^ a))
    (k : ℕ) (hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      z βt k ≤ C / flowG L βt ^ (2 * (k - 1)) := by
  let D : ℝ := (Nat.doubleFactorial (2 * k - 3) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨c, hc, Ct, _, Cw, _, Ca, _, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  refine ⟨(D + 1) * 4 ^ (k - 1), by positivity, max L₀ 1, ?_⟩
  intro L hL T hhist β hβ hstart hT
  obtain ⟨hβlo, _, _, hGlow, hV, _⟩ :=
    (hwindow L ((le_max_left _ _).trans hL) T hhist).2.2 β hβ hstart hT
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hsub
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hlambda := flowLambda_pos ((le_max_right _ _).trans hL) (by linarith : 0 < (β : ℝ)) hsub
  have hG := (mul_pos hc (Real.rpow_pos_of_pos hlambda _)).trans_le hGlow
  have htree := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne)) (volumeMoment_le_tree L β hk)
  have hm : (volumeMoment L β k).toReal ≤ D * chiReal L β ^ (2 * k - 1) := by
    simpa only [D, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      chiReal_coe] using htree
  have hβsq : (1 / 2 : ℝ) ^ 2 ≤ (β : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hβlo _
  have hscale : chiReal L β ^ 2 * flowG L β ^ 2 ≤ 4 * zetaReal L β := by
    unfold flowV at hV
    have hb := (le_div_iff₀ (sq_pos_of_pos hχ)).mp hV
    have hlo := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβsq (sq_nonneg (flowG L β))) (sq_nonneg (chiReal L β))
    nlinarith only [hlo, hb]
  apply (div_le_div_iff₀ (mul_pos hχ (pow_pos hζ _)) (pow_pos hG _)).mpr
  calc
    _ ≤ (D * chiReal L β ^ (2 * k - 1)) * flowG L β ^ (2 * (k - 1)) :=
      mul_le_mul_of_nonneg_right hm (pow_nonneg hG.le _)
    _ = D * chiReal L β * (chiReal L β ^ 2 * flowG L β ^ 2) ^ (k - 1) := by
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, mul_pow, ← pow_mul,
        ← pow_mul]
      ring
    _ ≤ (D + 1) * chiReal L β * (4 * zetaReal L β) ^ (k - 1) := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow]; ring

end Z6
