module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo

/-!
# Frame relabel of the G-law exposure sum on the cycle

Relabelling the cycle by `finRotate (2k)` does not change the G-law exposure sum.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6.Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound

/-- The mark-vertex sum factors as a product of cluster cardinalities. -/
private lemma aux34_vsum {ι : Type} [Fintype ι] (a : ι → ℕ) (A : ι → Finset (Fin 6 → ℤ)) :
    (∑' v : (i : ι) → Fin (a i) → Fin 6 → ℤ,
      ∏ i, ∏ s, (open Classical in if v i s ∈ A i then (1 : ℝ≥0∞) else 0)) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ (a i) := by
  classical
  let S : Finset ((i : ι) → Fin (a i) → Fin 6 → ℤ) :=
    Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (a i) => A i
  have hsupp : ∀ v ∉ S, (∏ i, ∏ s, (open Classical in if v i s ∈ A i then (1 : ℝ≥0∞) else 0)) = 0 := by
    intro v hv
    simp only [S, Fintype.mem_piFinset, not_forall] at hv
    obtain ⟨i, s, hs⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]))
  rw [tsum_eq_sum (s := S) hsupp]
  have : ∀ v ∈ S, (∏ i, ∏ s, (open Classical in if v i s ∈ A i then (1 : ℝ≥0∞) else 0)) = 1 := by
    intro v hv
    simp only [S, Fintype.mem_piFinset] at hv
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun s _ => ?_
    simp [hv i s]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S, Fintype.card_piFinset]
  push_cast
  simp [Finset.prod_const]

/-- A test that ignores the vertex labels gives a weight with the mark factor split off. -/
private lemma aux34_weight (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (H : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g a (fun η A ℓ _ => H η A ℓ) η A =
      (∑' ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ),
        (∏ e, (open Classical in if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
          ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0)) * H η A ℓ) *
        ∏ i, ((A i).card : ℝ≥0∞) ^ (a i) := by
  classical
  unfold labelledWeight
  rw [← aux34_vsum a A, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  ring

theorem aux30_exposureSum_cycle_rotate {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (i₀ : Fin (2 * k)) (a : Fin (2 * k) → ℕ)
    (G : (Fin (2 * k) → Bond → Bool) → (Fin (2 * k) → Finset Site) →
      (Fin (2 * k) → Site × Site) → ℝ≥0∞) :
    let g := ContactGraph.cycle k
    let ρ := finRotate (2 * k)
    let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
      fun cfg A => (∀ i, (A i : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A
    exposureSum L β g (ρ i₀) law (fun cfg _ _ => cfg none) (a ∘ ρ.symm)
        (fun η A ℓ _ => G (η ∘ ρ) (A ∘ ρ) (ℓ ∘ ρ)) =
      exposureSum L β g i₀ law (fun cfg _ _ => cfg none) a (fun η A ℓ _ => G η A ℓ) := by
  intro g ρ law
  classical
  unfold exposureSum
  refine lintegral_congr fun ω => ?_
  let ρ' : Fin g.n ≃ Fin g.n := ρ
  let e : (Fin g.n → Finset Site) ≃ (Fin g.n → Finset Site) :=
    Equiv.arrowCongr ρ' (Equiv.refl _)
  refine Eq.trans (Equiv.tsum_eq e _).symm ?_
  refine tsum_congr fun B => ?_
  have hA : e B ∘ ρ' = B := by
    funext i; simp [e, Equiv.arrowCongr]
  have hlaw : law ω (e B) ↔ law ω B := by
    simp only [law]
    refine and_congr ?_ ?_
    · constructor
      · intro h i
        have := h (ρ' i)
        simpa [e, Equiv.arrowCongr] using this
      · intro h i
        simpa [e, Equiv.arrowCongr] using h (ρ'.symm i)
    · constructor
      · intro h
        have := h.comp ρ'.injective
        have h2 : e B ∘ ρ' = B := hA
        rwa [h2] at this
      · intro h
        have : Function.Injective (B ∘ ρ'.symm) := h.comp ρ'.symm.injective
        simpa [e, Equiv.arrowCongr] using this
  have hB0 : ∀ j, e B (ρ' j) = B j := by
    intro j
    simp only [e, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
    rw [Equiv.symm_apply_apply]
  let ρm : Fin g.m ≃ Fin g.m := ρ
  let eℓ : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    Equiv.arrowCongr ρm (Equiv.refl _)
  have hℓ : ∀ ℓ', eℓ ℓ' ∘ ρm = ℓ' := by
    intro ℓ'; funext i
    simp only [eℓ, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
    rw [Equiv.symm_apply_apply]
  have key : labelledWeight L g (a ∘ ρ.symm)
      (fun η A ℓ _ => G (η ∘ ρ) (A ∘ ρ) (ℓ ∘ ρ)) (fun _ => ω none) (e B) =
      labelledWeight L g a (fun η A ℓ _ => G η A ℓ) (fun _ => ω none) B := by
    rw [aux34_weight L g (a ∘ ρ.symm) (fun η A ℓ => G (η ∘ ρ) (A ∘ ρ) (ℓ ∘ ρ)),
      aux34_weight L g a (fun η A ℓ => G η A ℓ)]
    congr 1
    · refine Eq.trans (Equiv.tsum_eq eℓ _).symm ?_
      refine tsum_congr fun ℓ' => ?_
      have hG : G ((fun _ => ω none) ∘ ρ) (e B ∘ ρ) (eℓ ℓ' ∘ ρ) =
          G (fun _ => ω none) B ℓ' := by
        rw [show (eℓ ℓ' ∘ ρ) = ℓ' from hℓ ℓ', show e B ∘ ρ = B from hA]
        rfl
      refine congrArg₂ (· * ·) ?_ hG
      rw [← Equiv.prod_comp ρm]
      refine Finset.prod_congr rfl fun j _ => ?_
      have c1 : eℓ ℓ' (ρm j) = ℓ' j := congrFun (hℓ ℓ') j
      have c2 : e B (g.ends (ρm j)).1 = B j := hB0 j
      have c3 : e B (g.ends (ρm j)).2 = B (g.ends j).2 := hB0 (ρ' j)
      erw [c1, c2, c3]
      rfl
    · rw [← Equiv.prod_comp ρ']
      refine Finset.prod_congr rfl fun j _ => ?_
      have h3 : ((a ∘ ρ.symm) (ρ' j)) = a j := by
        exact congrArg a (ρ.symm_apply_apply j)
      exact congrArg₂ (fun (x : Finset Site) (n : ℕ) => (x.card : ℝ≥0∞) ^ n) (hB0 j) h3
  have hmem : (0 : Fin 6 → ℤ) ∈ e B (ρ' i₀) ↔ (0 : Fin 6 → ℤ) ∈ B i₀ := by
    rw [hB0 i₀]
  have hcard : ((e B (ρ' i₀)).card : ℝ≥0∞) = ((B i₀).card : ℝ≥0∞) := by
    rw [hB0 i₀]
  by_cases h : law ω B ∧ (0 : Fin 6 → ℤ) ∈ B i₀
  · have h' : law ω (e B) ∧ (0 : Fin 6 → ℤ) ∈ e B (ρ i₀) := ⟨hlaw.2 h.1, hmem.2 h.2⟩
    simp only [h, h', and_self, ↓reduceIte]
    exact congrArg₂ (· / ·) key hcard
  · have h' : ¬ (law ω (e B) ∧ (0 : Fin 6 → ℤ) ∈ e B (ρ i₀)) :=
      fun hh => h ⟨hlaw.1 hh.1, hmem.1 hh.2⟩
    simp only [h, h', ↓reduceIte]

end Z6.Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound
