module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Bridge.Moments
import PercLib.Percolation.Bond.Intensity

/-!
# Switching weight below the pivotal cap

The collapse identity identifies the weight in the path integral. The statement here already
displays that weight, so the pointwise estimate does not need to apply the integral identity.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

-- and the integral identity which are not needed for this pointwise bound.
set_option linter.unusedVariables false in
/-- The switching factor cancels the denominator in the clock scale. -/
theorem deficit_path_switching_weight_below_pivotal_cap_of_inputs
    (h_path_switching_collapse_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (hn : NeZero n),
        let Site := Fin 6 → ℤ
        let shift (x : Site) (e : Bond) : Bond :=
          ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
        let exteriorTest {E : Type} [MeasurableSpace E]
            (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
          (∀ F b c, Measurable (ψ F b c)) ∧
          (∀ F b c (ω : Bond → Bool) x,
            ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
        let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              pathWeight L A.val * mark A.val *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
        let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : Finset Site → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
        let switch := switchingFactor L β
        (∀ ψ, exteriorTest ψ →
          left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
          ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
            ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
        ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
          let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
          right absTest (fun _ => 1) < ⊤ →
          let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              (pathWeight L A.val).toReal *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
          let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
          left absTest (fun _ => 1) < ⊤ ∧
          Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
    (α : ℝ) (hα : 0 < α) (n : ℕ) [NeZero n]
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        0 < lam ∧ G ^ (n + 2) * χ ^ (n + 3) = G * χ * cycleUnitU L β (n + 1) / lam ∧
        ∀ (ω : Bond → Bool) (b c : Site), c ∈ cluster ω b →
          (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β →
          switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
            (G * χ * lam ^ (-α)) ^ (n - 1) := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ hs _ Site G χ lam
  have ht : 0 < flowTime L β :=
    lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) 2) hs
  have hβ₀ : 0 < (β : ℝ) := by
    refine lt_of_le_of_ne β.coe_nonneg ?_
    intro hz
    simp [← hz, flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero] at ht
  have hlam : 0 < lam :=
    flowLambda_pos hL hβ₀ (by rwa [ENNReal.ofReal_coe_nnreal])
  refine ⟨hlam, ?_, ?_⟩
  · rw [eq_div_iff hlam.ne', cycleUnitU, mul_pow]
    change G ^ (n + 2) * χ ^ (n + 3) * lam =
      G * χ * (χ * (G ^ (n + 1) * χ ^ (n + 1)) * lam)
    ring
  · intro ω b c _ hcap
    have hj := entryJ_pos hL
    have hsw : 0 < switchingFactor L β :=
      div_pos hj (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ₀ hj)))
    have hdist : switchingFactor L β * (pivotalDist ω b c : ℝ) ≤ G * χ * lam ^ (-α) := by
      refine (mul_le_mul_of_nonneg_left hcap hsw.le).trans_eq ?_
      rw [mul_left_comm, clockScale, mul_div_cancel₀ _ hsw.ne', mul_comm]
    have hchoose : ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
        (pivotalDist ω b c : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.choose_le_pow (pivotalDist ω b c) (n - 1)
    refine (mul_le_mul_of_nonneg_left hchoose (pow_nonneg hsw.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hsw.le (Nat.cast_nonneg _)) hdist _

end Z6

end
