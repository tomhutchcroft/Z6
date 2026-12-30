module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux
import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux2
import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux3

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-! # Odd-first comparison, odd root -/

public section

namespace Z6

set_option linter.unusedVariables false in
theorem odd_first_distinct_graph_comparison_c2_1 (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      g.odd root = true →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2 := by

  intro Shape Labels state cut Inv b hb f hf hf1 F hroot
  have hFi : Auxiliary164.Ex.Internal F := by
    intro η η' A ℓ v he
    simp only [F, state]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ext e
    simp only [Set.mem_ofPred_eq]
    exact and_congr_left fun hi => by rw [he i e hi]
  have hF1 : ∀ η A ℓ v, F η A ℓ v ≤ 1 := fun η A ℓ v =>
    mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 i _ _)
  have hcutF : ∀ η A ℓ v, cut F η A ℓ v ≤ withCutoff L β g a γ (fun _ _ _ _ => 1) η A ℓ v :=
    fun η A ℓ v => mul_le_mul_right (hF1 η A ℓ v) _
  have hci : Auxiliary164.Ex.Internal (cut F) := Auxiliary164.withCutoff_internal L β g a γ F hFi
  have key := (Auxiliary2412.jo_le_same L β hβ g hg root hroot a γ b f hf hci).trans
    (Auxiliary2412.same_le L β g root a γ (cut F) hci hcutF)
  -- finiteness of the right side
  have conn := Auxiliary164.conn_of_hg g hg
  have hfin1 : ∀ (R : Auxiliary164.Env g.n → Auxiliary164.Tuple g.n → Prop), (∀ ω A, R ω A →
      ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) → ∀ H : LabelledTest g a,
      (∀ η A ℓ v, H η A ℓ v ≤ 1) → exposureSum L β g root R (fun ω _ _ => ω none) a H ≠ ⊤ := by
    intro R hR H hH
    refine (lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ a H (fun _ _ _ _ => 1)
      (fun η A ℓ v => hH η A ℓ v)) ?_).ne
    refine Auxiliary164.raw_finite hβ g root a conn R _ Finset.univ fun ω A hA => ⟨fun i _ => hR ω A hA i, ?_⟩
    intro i hi
    exact absurd (Finset.mem_univ i) hi
  have hG := hfin1 (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
      Function.Injective A) (fun ω A h => h.1) (cut F) fun η A ℓ v =>
    Auxiliary164.withCutoff_le_one L β g a γ F hF1 η A ℓ v
  have hID : ∀ π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true),
      exposureSum L β g root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            ∀ i j, A i = A j ↔
              (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p))
          (fun ω _ _ => ω none) a (withCutoff L β g a γ fun _ _ _ _ => 1) ≠ ⊤ :=
    fun π => hfin1 (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            ∀ i j, A i = A j ↔
              (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p))
      (fun ω A h => h.1) _ (Auxiliary164.withCutoff_le_one L β g a γ _ fun _ _ _ _ => le_rfl)
  have hu := Auxiliary164.exposureUnit_nonneg hβ g a
  unfold exposureJo exposureG identifiedG
  rw [← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hu
  rw [← ENNReal.toReal_sum fun π _ => hID π, ← ENNReal.toReal_add hG
    (ENNReal.sum_ne_top.2 fun π _ => hID π)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hG, ENNReal.sum_ne_top.2 fun π _ => hID π⟩) key

end Z6
