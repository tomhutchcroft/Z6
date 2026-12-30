module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.PathSwitchingCollapseIdentity

/-! # Assembly of the switching weight bound below the pivotal cap -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

private theorem collapsePremise
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (hn : NeZero n) :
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
      rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs := by
  exact @path_switching_collapse_identity L hL β hβ₀ hβ n hn

/-- The collapsed weight is exactly the switching factor times the binomial multiplicity from
loss:collapse. The cap is on the pivotal distance in the merged cluster. -/
theorem deficit_path_switching_weight_below_pivotal_cap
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
  exact deficit_path_switching_weight_below_pivotal_cap_of_inputs
    collapsePremise α hα n δ M c₀ K K' hδ hc₀ hc₀₁

end Z6

end
