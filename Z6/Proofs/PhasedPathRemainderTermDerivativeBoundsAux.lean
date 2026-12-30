module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec10
import Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux

/-!
# Rayleigh factor derivatives for the phased path remainder terms

On the unit frequency ball the Rayleigh quotient `r_k` has directional derivatives of order `l ≤
m` bounded by a constant times `ξ ^ l`. The bound is the quotient estimate `rayleigh_mul` of the
coarse-history module applied to the constant function one.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

/-- The physical-frequency Rayleigh quotient has controlled directional derivatives
on the unit frequency ball, with constant `amp m (1 + C) ^ (m + 1)`. -/
theorem rayleigh_jet {L : ℕ} {β : ℝ≥0} {C : ℝ} (m : ℕ) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hξ : 0 < corrLength L β) (hC : 0 ≤ C) (k : EuclideanSpace ℝ (Fin 6))
    (hk : ‖k‖ * corrLength L β ≤ 1)
    (hmom : twoPointMoment L β m + sigmaMoment L β m ≤ C * corrLength L β ^ m) :
    ContDiffAt ℝ m (fun k : EuclideanSpace ℝ (Fin 6) =>
        markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))) k ∧
      ∀ e : Fin 6, ∀ l : ℕ, l ≤ m →
        ‖iteratedDeriv l (fun z : ℝ => markRayleigh L β
          (fun i => (((k + z • EuclideanSpace.single e (1 : ℝ)) i / (2 * Real.pi) : ℝ) :
            UnitAddCircle))) 0‖ ≤ (1 + 4 * 2 ^ m * (1 + C)) ^ (m + 1) * corrLength L β ^ l := by
  have hone : Jet m (corrLength L β) k (fun _ => (1 : ℂ)) 1 := by
    refine ⟨contDiffAt_const, fun e i hi => ?_⟩
    have he : ((fun _ : Space => (1 : ℂ)) ∘ line k e) = fun _ => (1 : ℂ) := rfl
    rw [he, iteratedDeriv_const]
    split_ifs with h
    · subst h
      simp
    · simp only [norm_zero, one_mul]
      positivity
  have h := rayleigh_mul hL hb hG hξ zero_le_one hC hk hmom hone
  have hfun : (fun x : Space => markRayleigh L β (F19.rescaledTorusFrequency 1 x) * 1) =
      fun k : EuclideanSpace ℝ (Fin 6) =>
        markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
    funext x
    rw [mul_one]
    congr 1
    funext i
    simp [F19.rescaledTorusFrequency]
  rw [hfun] at h
  refine ⟨h.hd, fun e l hl => ?_⟩
  have hb' := h.bd e l hl
  simpa [line, Function.comp_def, mul_one, amp] using hb'

end Z6.Auxiliary655
