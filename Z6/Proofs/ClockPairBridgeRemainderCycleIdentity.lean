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
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.ClockPairBridgeRemainderCycleRotate
import Z6.Proofs.ClockPairBridgeRemainderLabelledCount
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitch

/-!
# The clock-tested remainder cycle identity

Composes the seed-switch identity (at index 0), the labelled count and the frame rotation of the
cycle.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6

private theorem aux33_rot_val (N m k : ℕ) (hN : N = m + 1) (hk : k < N) :
    (finRotate N ⟨k, hk⟩ : ℕ) = if k = m then 0 else k + 1 := by
  subst hN
  split_ifs with h
  · subst h
    exact congrArg Fin.val (finRotate_last' (n := k))
  · exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))

private theorem aux33_exposureG_rotate {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (i₀ : Fin (2 * k)) (a₀ : Fin (2 * k) → ℕ)
    (G : (Fin (2 * k) → Bond → Bool) → (Fin (2 * k) → Finset Site) →
      (Fin (2 * k) → Site × Site) → ℝ≥0∞)
    (a' : Fin (2 * k) → ℕ) (ha : a' = a₀ ∘ (finRotate (2 * k)).symm)
    (root' : Fin (2 * k)) (hroot : root' = finRotate (2 * k) i₀)
    (test' : LabelledTest (ContactGraph.cycle k) a')
    (htest : ∀ η A ℓ v, test' η A ℓ v = G (η ∘ finRotate (2 * k)) (A ∘ finRotate (2 * k))
      (ℓ ∘ finRotate (2 * k)))
    (test₀ : LabelledTest (ContactGraph.cycle k) a₀)
    (h₀ : ∀ η A ℓ v, test₀ η A ℓ v = G η A ℓ) :
    exposureG L β (ContactGraph.cycle k) root' a' test' =
      exposureG L β (ContactGraph.cycle k) i₀ a₀ test₀ := by
  subst ha hroot
  have e1 : test' = fun η A ℓ _ => G (η ∘ finRotate (2 * k)) (A ∘ finRotate (2 * k))
      (ℓ ∘ finRotate (2 * k)) := by
    funext η A ℓ v; exact htest η A ℓ v
  have e0 : test₀ = fun η A ℓ _ => G η A ℓ := by
    funext η A ℓ v; exact h₀ η A ℓ v
  subst e1 e0
  have H1 := Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_exposureSum_cycle_rotate (k := k) L β i₀ a₀ G
  unfold exposureG
  have hs : ∑ i : Fin (ContactGraph.cycle k).n, (a₀ ∘ (finRotate (2 * k)).symm) i =
      ∑ i : Fin (ContactGraph.cycle k).n, a₀ i :=
    Equiv.sum_comp (finRotate (2 * k)).symm a₀
  have hu : exposureUnit L β (ContactGraph.cycle k) (a₀ ∘ (finRotate (2 * k)).symm) =
      exposureUnit L β (ContactGraph.cycle k) a₀ := by
    have key : ∀ b c : Fin (ContactGraph.cycle k).n → ℕ, ∑ i, b i = ∑ i, c i →
        exposureUnit L β (ContactGraph.cycle k) b = exposureUnit L β (ContactGraph.cycle k) c :=
      fun b c h => by unfold exposureUnit; rw [h]
    exact key _ _ hs
  exact congrArg₂ (fun S U => ENNReal.toReal S / U) H1 hu

theorem Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_remainder_cycle_identity
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (q : ℕ) (hq : IsClockCutOrder q) (z : ℝ)
    (hn : 0 < clockScale L β) (hz : 0 ≤ z) (hzn : z ≤ clockScale L β)
    (hu : 0 < cycleUnitU L β 2) :
    let n := clockScale L β
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    let O (f : ℕ → ℝ≥0∞) :=
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    let R (z : ℝ) (N : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun e =>
          e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
    let r := 2 * (q / 2 + 1)
    let g := ContactGraph.cycle (q / 2 + 1)
    let index (i : ℕ) (hi : i < r) : Fin g.n := ⟨i, hi⟩
    let low := hq.2.2
    let root := index 1 (by dsimp [r]; omega)
    let j := index 5 (by dsimp [r]; omega)
    let a := markVector [index 2 (by dsimp [r]; omega), index 0 (by dsimp [r]; omega)]
    let test : LabelledTest g a := fun η _ ℓ _ => ENNReal.ofReal (clockTest n z
      (pivotalDist (η j) (ℓ ((finRotate r).symm j)).2 (ℓ j).1))
    let mass := O (fun N => ENNReal.ofReal (R z N))
    mass < ⊤ ∧ mass.toReal = exposureG L β g root a test := by
  intro n bridges O R r g index low root j a test mass
  have h2 := Z6.Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_remainder_cycle_identity_seed0_of_count
    Z6.Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_labelled_count
    hL hβ hb q hq z hn hz hzn hu
  refine ⟨h2.1, h2.2.trans ?_⟩
  have hq2 : 2 * (q / 2 + 1) = q + 2 := by have := Nat.even_iff.mp hq.1; omega
  have hlt' : ∀ i, i < q + 2 → i < r := fun i hi => by dsimp [r]; omega
  have hlt : ∀ i, i < 6 → i < r := fun i hi => by dsimp [r]; omega
  refine (aux33_exposureG_rotate (k := q / 2 + 1) L β ⟨0, hlt 0 (by omega)⟩
    (markVector [index 1 (hlt 1 (by omega)), index (q + 1) (by dsimp [r]; omega)])
    (fun η _ ℓ => ENNReal.ofReal (clockTest n z
      (pivotalDist (η ⟨4, hlt 4 (by omega)⟩) (ℓ ⟨3, hlt 3 (by omega)⟩).2
        (ℓ ⟨4, hlt 4 (by omega)⟩).1))) a ?_ root ?_ test ?_ _ ?_).symm
  · funext i
    have hρ1 : finRotate (2 * (q / 2 + 1)) (index 1 (hlt 1 (by omega))) = index 2 (hlt 2 (by omega)) := by
      apply Fin.ext
      show (finRotate _ ⟨1, _⟩ : ℕ) = 2
      rw [aux33_rot_val _ (q + 1) 1 (by omega)]
      split_ifs <;> omega
    have hρ2 : finRotate (2 * (q / 2 + 1)) (index (q + 1) (by dsimp [r]; omega)) =
        index 0 (hlt 0 (by omega)) := by
      apply Fin.ext
      show (finRotate _ ⟨q + 1, _⟩ : ℕ) = 0
      rw [aux33_rot_val _ (q + 1) (q + 1) (by omega)]
      split_ifs <;> omega
    have hl : ([index 2 (hlt 2 (by omega)), index 0 (hlt 0 (by omega))] : List (Fin g.n)) =
        [index 1 (hlt 1 (by omega)), index (q + 1) (by dsimp [r]; omega)].map
          (finRotate (2 * (q / 2 + 1))) := by
      show _ = [finRotate (2 * (q / 2 + 1)) (index 1 (hlt 1 (by omega))),
        finRotate (2 * (q / 2 + 1)) (index (q + 1) (by dsimp [r]; omega))]
      rw [hρ1, hρ2]
      rfl
    simp only [a, markVector, Function.comp]
    rw [hl]
    conv_lhs => rw [← (finRotate (2 * (q / 2 + 1))).apply_symm_apply i]
    exact List.count_map_of_injective _ _ (finRotate (2 * (q / 2 + 1))).injective _
  · apply Fin.ext
    have h := aux33_rot_val (2 * (q / 2 + 1)) (q + 1) 0 (by omega) (by omega)
    have h' : (finRotate (2 * (q / 2 + 1)) ⟨0, by omega⟩ : ℕ) = 1 := by
      rw [h]; split_ifs <;> omega
    exact h'.symm
  · intro η A ℓ v
    have hs : ∀ k (hk : k < q + 1), finRotate (2 * (q / 2 + 1)) (index k (hlt' k (by omega))) =
        index (k + 1) (hlt' (k + 1) (by omega)) := fun k hk => by
      apply Fin.ext
      have h := aux33_rot_val (2 * (q / 2 + 1)) (q + 1) k (by omega) (by omega)
      exact h.trans (by show _ = k + 1; split_ifs <;> omega)
    have h4 := hs 4 (by omega)
    have h3 := hs 3 (by omega)
    have h5 : (finRotate r).symm j = index 4 (hlt 4 (by omega)) :=
      (Equiv.symm_apply_eq _).mpr h4.symm
    have e4 : η (finRotate r (index 4 (hlt 4 (by omega)))) = η j := congrArg η h4
    have e3 : ℓ (finRotate r (index 3 (hlt 3 (by omega)))) = ℓ (index 4 (hlt 4 (by omega))) :=
      congrArg ℓ h3
    have e4' : ℓ (finRotate r (index 4 (hlt 4 (by omega)))) = ℓ j := congrArg ℓ h4
    show ENNReal.ofReal (clockTest n z (pivotalDist (η j)
      (ℓ ((finRotate r).symm j)).2 (ℓ j).1)) =
      ENNReal.ofReal (clockTest n z (pivotalDist (η (finRotate r (index 4 (hlt 4 (by omega)))))
        (ℓ (finRotate r (index 3 (hlt 3 (by omega))))).2
        (ℓ (finRotate r (index 4 (hlt 4 (by omega))))).1))
    rw [e4, e3, e4', h5]
  · intro η A ℓ v
    rfl

end Z6
