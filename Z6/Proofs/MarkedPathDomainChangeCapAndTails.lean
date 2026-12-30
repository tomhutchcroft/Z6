module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Foundations.FlowVariables

/-! # Marked path domain change -/

public section

open Classical
open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary1301

private theorem cap_bound {L n : ℕ} [NeZero n] {β : ℝ≥0} {α z d : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hl : 0 < flowLambda L β) (hs : Auxiliary1304.Switch L β n α) (hd : 0 ≤ d) (hz : 0 < z)
    {p : S → Prop} {f : Test} (he : Auxiliary1304.Estimate L β (ENNReal.ofReal d) z (Auxiliary1301.phi L β p) f) :
    collapse L β n (good L β α) p ≤
      ENNReal.ofReal (d * (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * z) *
        flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α)) * pair L β f := by
  have h := Auxiliary1304.normalize hb hg hl hs ENNReal.ofReal_ne_top hz he
  have hN : 0 < flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * z :=
    mul_pos (mul_pos (pow_pos hg _) (pow_pos hc _)) hz
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hN).ne' ENNReal.ofReal_ne_top] at h
  rw [collapse_cap]
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hd hN.le), ENNReal.ofReal_mul hd]
  ac_rfl

private theorem pair_mono {L : ℕ} {β : ℝ≥0} {f g : Test} (h : ∀ A B, f A B ≤ g A B) :
    pair L β f ≤ pair L β g := by
  unfold Auxiliary1301.pair Auxiliary1304.pair rootBracket
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun B => mul_le_mul_right (h _ _) _) _) _

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (f g : Test) :
    pair L β (fun A B => f A B + g A B) = pair L β f + pair L β g := by
  unfold Auxiliary1301.pair Auxiliary1304.pair
  rw [← ENNReal.add_div]
  refine congrArg (· / _) ?_
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hb
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * f A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * g A B)

private theorem absorb_growth {l G c q e A : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hG : 0 < G)
    (hc : 0 < c) (h : c * l ^ (0.287 : ℝ) ≤ G)
    (he : q + 0.287 ≤ e) (hA : 0 ≤ A) :
    A * G⁻¹ * l ^ e ≤ (A / c) * l ^ q := by
  have hh := Real.rpow_le_rpow_of_exponent_ge hl hl₁ he
  rw [Real.rpow_add hl] at hh
  have hz : l ^ e / G ≤ l ^ q / c := (div_le_div_iff₀ hG hc).mpr <| calc
    l ^ e * c ≤ (l ^ q * l ^ (0.287 : ℝ)) * c := mul_le_mul_of_nonneg_right hh hc.le
    _ = l ^ q * (c * l ^ (0.287 : ℝ)) := by ring
    _ ≤ l ^ q * G := mul_le_mul_of_nonneg_left h (by positivity)
  convert mul_le_mul_of_nonneg_left hz hA using 1 <;> ring

end Z6
