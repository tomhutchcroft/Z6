module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux2
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux

/-!
# Path and attachment terms as controlled series

The path term and the two root attachment terms are absolutely convergent displacement series in
the physical frequency. Their weighted masses are bounded by the deficit and attachment costs, the
bond weight, and the pivotal-weighted root moment of the collapsed endpoint kernel.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

/-- Controlled-series bounds for the path term and the two attachment terms with a
label weight in `[0,1]`, at a fixed scale. -/
private theorem path_attach_ctrl {n L j : ℕ} [NeZero n] {β : ℝ≥0} {C R : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbond : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (hmom : twoPointMoment L β (2 * j) + sigmaMoment L β (2 * j) ≤
      C * corrLength L β ^ (2 * j))
    (hroot : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (n - 1) *
        (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal R)
    (w : Auxiliary580.Config → Auxiliary580.T n → Site → Site → Site → Site → ℝ≥0)
    (hw : ∀ ω A b c u v, w ω A b c u v ≤ 1)
    (hm : ∀ A b c u v, Measurable fun ω => w ω A b c u v) :
    let S := 2 ^ (2 * j) * (1 + C) * chiReal L β
    let d : ℝ := 2 ^ (2 * j)
    let P := (flowG L β * chiReal L β) ^ (n - 1) * R
    let path := fun (f : ∀ A : Auxiliary580.T n, Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) →
        Space → ℂ) (k : Space) =>
      rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (w η A.val b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
                (interaction L (v.val - c) : ℂ) * f A.val u v k
    Ctrl (2 * j) (corrLength L β) (path fun A u v k =>
        ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β (pathUnion A) u z v y : ℂ))
      (ENNReal.ofReal (S ^ 2 * d ^ 2 * P)) ∧
    Ctrl (2 * j) (corrLength L β) (path fun A u v k =>
        ∫ η, labelledRootAttachment L β (pathUnion A) η u v (F16.latticePhase k)
          ∂percolationMeasure L β)
      (ENNReal.ofReal (S ^ 3 * d * d ^ 2 * P)) ∧
    Ctrl (2 * j) (corrLength L β) (path fun A u v k =>
        ∫ η, labelledRootAttachment L β (pathUnion A) η v u (fun z => F16.latticePhase k (-z))
          ∂percolationMeasure L β)
      (ENNReal.ofReal (S ^ 3 * d * d ^ 2 * P)) := by
  intro S d P path
  let m := 2 * j
  let ξ := corrLength L β
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hS : 0 ≤ S := by positivity
  have hd : 0 < d := by positivity
  have hP : 0 ≤ P := by positivity
  have hS₁ : (∑' z, twoPoint L β z * aux36_weight m ξ z) ≤ ENNReal.ofReal S :=
    aux36_weight_mass hL hb hξ le_rfl hC hmom
  have hJ : (∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z) ≤ ENNReal.ofReal d :=
    Auxiliary581.weighted_interaction_mass hL _ _ (aux36_weight_bond hξ hbond)
  have hend := aux36_end_mass (n := n) (m := m) (ξ := ξ) hL hb hb₀ hG (R := R) hroot
  have hH := path_ctrl6 (m := m) hξ hb w hw hm
    (fun A u v k => ∑' z, ∑' y, F16.latticePhase k (y - z) *
      (vertexDeficit L β (pathUnion A) u z v y : ℂ))
    (fun A u v => aux36_deficit_cost L β m ξ (pathUnion A) u v)
    (fun A u v => aux36_deficit_form hξ hb (pathUnion A) u v)
  have hHb := aux36_plain_mass (n := n) hξ hb
    (fun A u v => aux36_deficit_cost L β m ξ (pathUnion A) u v)
    (A := S ^ 2) hd.le (sq_nonneg _) hP hJ
    (fun A u v => by
      rw [ENNReal.ofReal_pow hS]
      exact aux36_deficit_budget hξ (pathUnion A) u v hS₁) hend
  have hAtt (rev : Bool) :
      Ctrl m ξ (path fun A u v k =>
        ∫ ω, labelledRootAttachment L β (pathUnion A) ω (if rev then v else u)
          (if rev then u else v)
          (fun z => F16.latticePhase k (if rev then -z else z)) ∂percolationMeasure L β)
        (ENNReal.ofReal (S ^ 3 * d * d ^ 2 * P)) := by
    let f := fun (F : Auxiliary580.T n) (u v : Site) =>
      if u ∉ pathUnion F ∧ v ∉ pathUnion F then
        if rev then aux36_attach_cost L β m ξ (pathUnion F) v u
        else aux36_attach_cost L β m ξ (pathUnion F) u v
      else 0
    have hb' : ∀ F u v, f F u v ≤ ENNReal.ofReal (S ^ 3 * d) * aux36_weight m ξ (v - u) := by
      intro F u v
      unfold f
      split
      next h =>
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hS]
        cases rev
        · exact aux36_attach_mass hξ (pathUnion F) ⟨u, h.1⟩ ⟨v, h.2⟩ hS₁ hJ ENNReal.ofReal_ne_top
        · rw [← neg_sub u v, aux36_weight_neg]
          exact aux36_attach_mass hξ (pathUnion F) ⟨v, h.2⟩ ⟨u, h.1⟩ hS₁ hJ ENNReal.ofReal_ne_top
      · exact zero_le
    have hu := path_ctrl6 (m := m) hξ hb w hw hm (fun F u v k =>
      ∫ ω, labelledRootAttachment L β (pathUnion F) ω (if rev then v else u)
        (if rev then u else v)
        (fun z => F16.latticePhase k (if rev then -z else z)) ∂percolationMeasure L β) f
      (fun F u v => by
        have hp : u.val ∉ pathUnion F ∧ v.val ∉ pathUnion F := ⟨u.property, v.property⟩
        dsimp only [f]
        simp only [ite_eq_left hp]
        cases rev
        · simpa using aux36_attach_form (L := L) (m := m) (β := β) hξ (pathUnion F) u v false
        · simpa using aux36_attach_form (L := L) (m := m) (β := β) hξ (pathUnion F) v u true)
    exact hu.mono (aux36_plain_mass hξ hb f hd.le (by positivity) hP hJ hb' hend)
  refine ⟨hH.mono hHb, ?_, ?_⟩
  · simpa using hAtt false
  · simpa using hAtt true

end Z6.Auxiliary655
