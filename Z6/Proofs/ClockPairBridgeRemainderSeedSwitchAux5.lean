module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux4

/-! # The opened integrand of the switched cycle -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

/-- The integrand of the switched exposure sum of the cycle, as in the switching identity. -/
@[expose] def Tint (L k : ℕ) (r : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (cfg : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : Fin (ContactGraph.cycle k).n → Finset Site,
    if 0 ∈ A r ∧ Function.Injective A then
      ∑' (ℓ : Fin (ContactGraph.cycle k).m → Site × Site)
        (v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site)
        (R : {e : Fin (ContactGraph.cycle k).m // 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m} ↪ Bond),
        if (∀ l, (A l : Set Site) ∈ clusters fun e => if e ∈ Set.range R then false else cfg e) ∧
            (∀ e : {e : Fin (ContactGraph.cycle k).m // 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m},
              cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
            (∀ e : Fin (ContactGraph.cycle k).m,
              (ℓ e).1 ∈ A ((ContactGraph.cycle k).ends e).1 ∧
                (ℓ e).2 ∈ A ((ContactGraph.cycle k).ends e).2) ∧
            ∀ l s, v l s ∈ A l then
          (∏ e : Fin (ContactGraph.cycle k).m,
              if 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m then 1
              else ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
            F (fun _ e => if e ∈ Set.range R then false else cfg e) A ℓ v / ((A r).card : ℝ≥0∞)
        else 0
    else 0

end
end SeedSwitch
end Auxiliary2986
end Z6
