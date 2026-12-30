module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstDistinctGraphComparisonC22Aux2
import Z6.Proofs.OddFirstDistinctGraphComparisonC21

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Odd-first comparison, root of either parity under translation invariance

Under `Inv F` the three exposure sums do not depend on the root position, so this case reduces to
the odd-root case at an odd position; the one-position path (no odd position) has `J^o = G` and no
identification.
-/

public section

namespace Z6
namespace Auxiliary2414

theorem odd_or_single (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) :
    (∃ r', g.odd r' = true) ∨ ((∀ i, g.odd i = false) ∧ ∀ i j : Fin g.n, i = j) := by
  by_cases h : ∃ r', g.odd r' = true
  · exact Or.inl h
  right
  simp only [not_exists] at h
  have hodd : ∀ i, g.odd i = false := fun i => by simpa using h i
  refine ⟨hodd, ?_⟩
  rcases hg with ⟨k, rfl⟩ | ⟨n, c, rfl⟩
  · exfalso
    have hr : root.val < 2 * k := root.isLt
    have hk : 1 < 2 * k := by omega
    have := hodd ⟨1, hk⟩
    simp [ContactGraph.cycle] at this
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro i j
      have hi : i.val < 0 + 1 := i.isLt
      have hj : j.val < 0 + 1 := j.isLt
      exact Fin.ext (by omega)
    · exfalso
      have h0 := hodd ⟨0, show 0 < n + 1 by omega⟩
      have h1 := hodd ⟨1, show 1 < n + 1 by omega⟩
      cases c <;> simp [ContactGraph.path] at h0 h1

/-- The comparison with a root of either parity, from the odd-root case: re-root `J^o`, `G` and the
identified sums at an odd position. -/
theorem c2_2_of_c2_1
    (h21 : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (_hγ : 0 < γ)
        (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
        (root : Fin g.n) (a : Fin g.n → ℕ),
        let Shape := Finset (Fin 6 → ℤ) × Set Bond
        let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
        let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
          (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
        let cut := withCutoff L β g a γ
        let _Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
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
                identifiedG L β g root a γ π.1 π.2)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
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
      Inv F →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2 := by
  intro Shape Labels state cut Inv b hb f hf hf1 F hInv
  have hFi : Auxiliary164.Ex.Internal F := by
    intro η η' A ℓ v h
    have hs : ∀ i, state η A i = state η' A i := by
      intro i
      refine Prod.ext rfl (Set.ext fun e => ?_)
      exact ⟨fun ⟨h1, h2⟩ => ⟨(h i e h2) ▸ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h i e h2).symm ▸ h1, h2⟩⟩
    show b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i) = b (ℓ, v) * ∏ i, f i (ℓ, v) (state η' A i)
    simp only [hs]
  have hFv : InvT F := hInv
  have hci := internal_cut L β γ F hFi
  have hcv := inv_cut L β γ F hFv
  have h1i : Auxiliary164.Ex.Internal (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) :=
    fun _ _ _ _ _ _ => rfl
  have h1v : InvT (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) := fun _ _ _ _ _ => rfl
  rcases odd_or_single g hg root with ⟨r', hr'⟩ | ⟨hodd, hsub⟩
  · have key := h21 L hL β hβ γ hγ g hg r' a b hb f hf hf1 hr'
    have eJ : exposureJo L β g root a (cut F) = exposureJo L β g r' a (cut F) := by
      unfold exposureJo
      rw [jo_reroot L β root r' _ hci hcv]
    have eG : exposureG L β g root a (cut F) = exposureG L β g r' a (cut F) := by
      unfold exposureG
      rw [g_reroot L β root r' _ hci hcv]
    have eI : ∀ π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true),
        identifiedG L β g root a γ π.1 π.2 = identifiedG L β g r' a γ π.1 π.2 := by
      intro π
      unfold identifiedG
      rw [id_reroot L β root r' _ (internal_cut L β γ _ h1i) (inv_cut L β γ _ h1v)]
    rw [eJ, eG, Finset.sum_congr rfl fun π _ => eI π]
    exact key
  · have eJ : exposureJo L β g root a (cut F) = exposureG L β g root a (cut F) := by
      unfold exposureJo exposureG
      rw [jo_eq_g_single L β root _ hodd hsub]
    rw [eJ]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro π hπ
    exfalso
    rw [Finset.mem_filter] at hπ
    obtain ⟨p, -, h2⟩ := hπ.2.1
    have hp : p.card ≤ 1 :=
      (Finset.card_le_card (Finset.subset_univ p)).trans
        (Finset.card_le_one.mpr fun i _ j _ => hsub i j)
    omega

end Auxiliary2414

theorem odd_first_distinct_graph_comparison_c2_2 (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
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
      Inv F →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2 := by
  exact Auxiliary2414.c2_2_of_c2_1 odd_first_distinct_graph_comparison_c2_1 L hL β hβ γ hγ g hg root a

end Z6
