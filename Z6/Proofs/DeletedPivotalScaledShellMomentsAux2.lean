module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec2
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.TwoPoint

/-! # Measurability for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Z6.Auxiliary529

theorem measSetMemRoot (x u : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | x ∈ cluster ω u} :=
  Bridge.measurable_cluster u (measurableSet_mem x)

private theorem measurable_pivotalBonds_root (u x : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalBonds ω u x) := by
  classical
  apply Measurable.of_mem
  intro e
  have hupdate : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by
    fun_prop
  have hclosed : MeasurableSet {ω : Bond → Bool |
      x ∈ cluster (Function.update ω e false) u} :=
    (measSetMemRoot x u).preimage hupdate
  apply measurableSet_setOfPred.mp
  change MeasurableSet {ω : Bond → Bool |
    ω e = true ∧ x ∈ cluster ω u ∧ x ∉ cluster (Function.update ω e false) u}
  have hpi : MeasurableSet {ω : Bond → Bool | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  exact hpi.inter
    ((measSetMemRoot x u).inter hclosed.compl)

theorem measurable_pivotalDist_root (u y : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalDist ω u y) := by
  unfold pivotalDist
  exact measurable_ncard.comp (measurable_pivotalBonds_root u y)

theorem measurableSet_clusterOff_mem (S : Finset (Fin 6 → ℤ)) (u y : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | y ∈ clusterOff S ω u} := by
  by_cases hu : u ∈ S
  · have h : {ω : Bond → Bool | y ∈ clusterOff S ω u} = ∅ := by
      ext ω
      simp [clusterOff, hu]
    rw [h]
    exact MeasurableSet.empty
  · have h : {ω : Bond → Bool | y ∈ clusterOff S ω u} =
        {ω : Bond → Bool | y ∈ cluster (closeAt S ω) u} := by
      ext ω
      simp [clusterOff, hu]
    rw [h]
    exact (measSetMemRoot y u).preimage (measurable_closeAt S)

theorem measurable_tsum_clusterOff (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (g : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞) (hg : ∀ y, Measurable (g y)) :
    Measurable (fun ω : Bond → Bool => ∑' y : clusterOff S ω u, g y ω) := by
  have h : (fun ω : Bond → Bool => ∑' y : clusterOff S ω u, g y ω) =
      fun ω => ∑' y : Fin 6 → ℤ, (clusterOff S ω u).indicator (fun y => g y ω) y := by
    funext ω
    exact tsum_subtype (clusterOff S ω u) (fun y => g y ω)
  rw [h]
  refine Measurable.tsum fun y => ?_
  exact Measurable.ite (measurableSet_clusterOff_mem S u y) (hg y) measurable_const

end Z6.Auxiliary529

end
