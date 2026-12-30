module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux5

/-! # Flattening the switched integrand -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

/-- The interior contacts of the cycle. -/
@[expose] def Inside (k : ℕ) : Type :=
  {e : Fin (ContactGraph.cycle k).m // 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m}

/-- The configuration with the chosen internal bonds closed. -/
@[expose] def closedBy (k : ℕ) (cfg : Bond → Bool) (R : Inside k ↪ Bond) : Bond → Bool :=
  fun e => if e ∈ Set.range R then false else cfg e

/-- The conditions of the summand of the switched integrand. -/
@[expose] def Tcond (L k : ℕ) (r : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) (cfg : Bond → Bool)
    (A : Fin (ContactGraph.cycle k).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle k).m → Site × Site)
    (v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site) (R : Inside k ↪ Bond) : Prop :=
  (0 ∈ A r ∧ Function.Injective A) ∧
  ((∀ l, (A l : Set Site) ∈ clusters (closedBy k cfg R)) ∧
    (∀ e : Inside k, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
      (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
    (∀ e : Fin (ContactGraph.cycle k).m,
      (ℓ e).1 ∈ A ((ContactGraph.cycle k).ends e).1 ∧
        (ℓ e).2 ∈ A ((ContactGraph.cycle k).ends e).2) ∧
    ∀ l s, v l s ∈ A l)

/-- The value of the summand of the switched integrand. -/
@[expose] def Tval (L k : ℕ) (r : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (cfg : Bond → Bool) (A : Fin (ContactGraph.cycle k).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle k).m → Site × Site)
    (v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site) (R : Inside k ↪ Bond) : ℝ≥0∞ :=
  (∏ e : Fin (ContactGraph.cycle k).m,
      if 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m then 1
      else ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
    F (fun _ => closedBy k cfg R) A ℓ v / ((A r).card : ℝ≥0∞)

theorem Tint_eq_nested (L k : ℕ) (r : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (cfg : Bond → Bool) :
    Tint L k r a F cfg = ∑' A, ∑' ℓ, ∑' v, ∑' R : Inside k ↪ Bond,
      if Tcond L k r a cfg A ℓ v R then Tval L k r a F cfg A ℓ v R else 0 := by
  unfold Tint
  refine tsum_congr fun A => ?_
  by_cases hP : 0 ∈ A r ∧ Function.Injective A
  · simp only [hP]
    refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
    unfold Tcond Tval closedBy
    simp only [hP, true_and]
    congr!
  · simp only [hP, ↓reduceIte, Tcond, false_and, tsum_zero]

theorem Tint_eq_prod (L k : ℕ) (r : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (cfg : Bond → Bool) :
    Tint L k r a F cfg =
      ∑' z : (Fin (ContactGraph.cycle k).n → Finset Site) ×
          ((Fin (ContactGraph.cycle k).m → Site × Site) ×
            (((i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site) × (Inside k ↪ Bond))),
        if Tcond L k r a cfg z.1 z.2.1 z.2.2.1 z.2.2.2 then
          Tval L k r a F cfg z.1 z.2.1 z.2.2.1 z.2.2.2 else 0 := by
  rw [Tint_eq_nested]
  symm
  rw [tsum_prod']
  refine tsum_congr fun A => ?_
  rw [tsum_prod']
  refine tsum_congr fun ℓ => ?_
  rw [tsum_prod']

end
end SeedSwitch
end Auxiliary2986
end Z6
