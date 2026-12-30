module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5

/-! # Pivotal and weight tests for the swap of the resolved one-contact law -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary583

theorem pivotalDist_comm (ω : Bond → Bool) (b c : Site) :
    pivotalDist ω b c = pivotalDist ω c b := by
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  rw [mem_cluster_comm, mem_cluster_comm (ω := Function.update ω e false)]

theorem swap_pivotal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (cs : ℝ) (p : ℕ) :
    rootBracket L β (fun ω A => numQ L (fun ω b x _ _ =>
      ENNReal.ofReal (((pivotalDist ω b x : ℝ) / cs) ^ p)) ω A) =
    rootBracket L β (fun ω A => numQ L (fun ω _ _ c y =>
      ENNReal.ofReal (((pivotalDist ω c y : ℝ) / cs) ^ p)) ω A) := by
  rw [rootBracket_swap hβ]
  · congr 1
    funext ω A
    unfold numQ
    refine tsum_congr fun F => tsum_congr fun b => tsum_congr fun x => tsum_congr fun c =>
      tsum_congr fun y => ?_
    beta_reduce
    rw [pivotalDist_comm ω y.val c.val]
  · intro b x c y
    exact (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (((n : ℝ) / cs) ^ p))).comp
      (Auxiliary107.pivotalDist_measurable b x)
  · intro z ω b x c y
    simp only [Auxiliary533.pivotal_shift]

theorem swap_weight {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ψ : Site → ℝ≥0∞) (hψ : ∀ z, ψ (-z) = ψ z) :
    rootBracket L β (fun ω A => numQ L (fun _ b x _ _ => ψ (x - b)) ω A) =
    rootBracket L β (fun ω A => numQ L (fun _ _ _ c y => ψ (y - c)) ω A) := by
  rw [rootBracket_swap hβ]
  · congr 1
    funext ω A
    unfold numQ
    refine tsum_congr fun F => tsum_congr fun b => tsum_congr fun x => tsum_congr fun c =>
      tsum_congr fun y => ?_
    beta_reduce
    rw [← hψ (y.val - c.val), neg_sub]
  · intro b x c y
    exact measurable_const
  · intro z ω b x c y
    simp only [add_sub_add_right_eq_sub]

end Auxiliary583
end Z6

end
