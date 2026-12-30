module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux9

/-!
# Pointwise cut count

For one configuration, the switched integrand at root 0, summed over the piece patterns of the
labelled seed vertices, equals the rank-2 genuine integrand of the uncut seed.
-/

public section

open Classical MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace ClockClosureCutCycleIdentification

theorem closure_cut_pointwise (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool)
    (hfin : ∀ x : Site, (cluster cfg x).Finite)
    (hrate : ∀ e : Bond, cfg e = true → bondRate L e = entryJ L) :
    let g := ContactGraph.cycle k
    let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
    let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
        ℕ :=
      if p.val = 0 then 0 else
        pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
    let r0 : Fin g.n := ⟨0, show 0 < 2 * k by omega⟩
    let Inside := {e : Fin g.m // 0 < e.val ∧ e.val + 1 < g.m}
    let opened (π : Fin i → Fin (2 * k)) : ℝ≥0∞ :=
      ∑' A : Fin g.n → Finset Site,
        if (0 : Site) ∈ A r0 ∧ Function.Injective A then
          ∑' ℓ : Fin g.m → Site × Site,
            ∑' v : (l : Fin g.n) → Fin (marks π l) → Site,
              ∑' R : Inside ↪ Bond,
                let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                    (∀ e : Inside, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                      (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                    (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) ∧
                    (∀ l s, v l s ∈ A l) then
                  (∏ e : Fin g.m, if 0 < e.val ∧ e.val + 1 < g.m then 1 else
                    ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                    Φ (cycleGaps (fun _ => closed) ℓ) π / ((A r0).card : ℝ≥0∞)
                else 0
        else 0
    let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
      (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
        pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
    let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
      if p.val = 0 then 0 else
        ((Finset.range N).filter fun e =>
          e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
    let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
      ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let G (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) : ℝ≥0∞ :=
      ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
        Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site)))
    let g₁ := ContactGraph.cycle 1
    let _law₁ : (Option (Fin g₁.n) → Bond → Bool) → (Fin g₁.n → Finset Site) → Prop :=
      fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A
    let a₂ : Fin g₁.n → ℕ := fun l => if l.val = 0 then 2 else 0
    let i0 : Fin g₁.n := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let i1 : Fin g₁.n := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let c0 : Fin g₁.m := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let c1 : Fin g₁.m := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let T : LabelledTest g₁ a₂ := fun η A ℓ _ =>
      G (A i1) ((TreeWitnesses.toBonds (A i1).sym2).filter fun e => η i1 e = true)
        (ℓ c0).2 (ℓ c1).1 (pivotalDist (η i1) (ℓ c0).2 (ℓ c1).1)
    (∑ π : Fin i → Fin (2 * k), if ∀ s, (π s).val ≠ 0 then opened π else 0) =
      ∑' A : Fin g₁.n → Finset Site,
        if ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
            (0 : Site) ∈ A i0 then
          labelledWeight L g₁ a₂ T (fun _ => cfg) A / ((A i0).card : ℝ≥0∞)
        else 0 := by
  intro g marks cycleGaps r0 Inside opened chainPos seedGaps seedPos G g₁ _law₁ a₂ i0 i1 c0 c1 T
  exact (b1b_lhs L k hk i Φ cfg).trans ((b1b_mid L k hk i Φ cfg hfin hrate).trans
    (b1b_rhs L k hk i Φ cfg).symm)

end ClockClosureCutCycleIdentification
end Z6
