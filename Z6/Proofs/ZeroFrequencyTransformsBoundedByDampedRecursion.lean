module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Zero-frequency transforms bounded by the damped recursion

Conditional on the factorized hierarchy and on the continuation theorem: at zero frequency the
factorized equation is a damped recursion for the transforms, with damping `n - 1 + n v` and `n v
→ 0`; boundedness follows by induction on `n` with a barrier argument in the intensity.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate Classical

namespace Z6
namespace Auxiliary808

theorem flowTime_mono_real {L : ℕ} {a c : ℝ} (hac : a ≤ c)
    (hc : ENNReal.ofReal c < criticalIntensity L) : flowTime L a ≤ flowTime L c := by
  have hpos : 0 < chiReal L a := chiReal_pos (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hac) hc)
  have hcnn : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := by
    exact hc
  rw [flowTime, flowTime]
  refine Real.log_le_log hpos ?_
  exact ENNReal.toReal_mono (susceptibility_lt_top hcnn).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hac))

theorem flowTime_strict {L : ℕ} {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) (hG : 0 < flowG L a) :
    flowTime L a < flowTime L c := by
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hac.le) hc
  have hder := derivWithin_flowTime (L := L) ha ha'
  have hpos : 0 < flowG L a * chiReal L a := mul_pos hG (chiReal_pos ha')
  have hdiff : DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) a :=
    differentiableWithinAt_of_derivWithin_ne_zero (by rw [hder]; exact hpos.ne')
  have h1 : HasDerivWithinAt (flowTime L) (flowG L a * chiReal L a) (Set.Icc a c) a := by
    rw [← hder]
    exact (hdiff.hasDerivWithinAt).mono (fun z hz => ha.trans hz.1)
  have h2 : HasDerivWithinAt (flowTime L) 0 (Set.Icc a c) a := by
    refine (hasDerivWithinAt_const a (Set.Icc a c) (flowTime L a)).congr (fun x hx => ?_) rfl
    have l1 : flowTime L a ≤ flowTime L x := flowTime_mono_real hx.1 (lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal hx.2) hc)
    have l2 : flowTime L x ≤ flowTime L c := flowTime_mono_real hx.2 hc
    exact le_antisymm (by linarith) l1
  have := (uniqueDiffOn_Icc hac a ⟨le_rfl, hac.le⟩).eq_deriv (Set.Icc a c) h1 h2
  exact hpos.ne' this

end Auxiliary808
end Z6

end
