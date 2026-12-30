module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux2
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux

/-!
# Chord and domain terms as controlled series

The chord and domain terms with a seed weight in `[0,1]` are absolutely convergent displacement
series in the physical frequency, with the averaged chord and domain budgets. Elementary jet and
scale estimates for the assembly follow.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

/-- The chord contact functional is a controlled series with the chord cost. -/
private noncomputable def chord_form {n L m : ℕ} {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Auxiliary580.T n) (u v : Site) :
    aux36_Form m ξ (fun _ : Unit => fun k =>
      (∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β (pathUnion F) u z v y : ℂ)) *
        (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
          ((mergeRate L (F i) (F l)).toReal : ℂ)))
      (fun _ => aux36_deficit_cost L β m ξ (pathUnion F) u v * Auxiliary1100.chords L F) := by
  let r : ℝ := ∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
    (mergeRate L (F i) (F l)).toReal
  have hr : 0 ≤ r := by unfold r; positivity
  have he : ENNReal.ofReal r ≤ Auxiliary1100.chords L F := by
    unfold r Auxiliary1100.chords
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_le_sum fun _ _ => ENNReal.ofReal_toReal_le
  have h := (aux36_deficit_form (m := m) hξ hb (pathUnion F) u v).cast_mul
    (d := fun _ => ENNReal.ofReal r) measurable_const
  have h' := h.mono (b := fun _ =>
    aux36_deficit_cost L β m ξ (pathUnion F) u v * Auxiliary1100.chords L F) (fun _ => by
      rw [mul_comm (ENNReal.ofReal r)]
      exact mul_le_mul' le_rfl he)
  have e (k : Space) : (r : ℂ) *
      (∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β (pathUnion F) u z v y : ℂ)) =
      (∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β (pathUnion F) u z v y : ℂ)) *
        (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
          ((mergeRate L (F i) (F l)).toReal : ℂ)) := by
    rw [mul_comm (r : ℂ)]
    simp only [r, Complex.ofReal_sum]
  simp only [ENNReal.toReal_ofReal hr, e] at h'
  exact h'

/-- Chord term control with a contact-label weight in `[0,1]`. -/
private theorem chord_ctrl {n L j : ℕ} [NeZero n] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (w : Auxiliary580.Config → Auxiliary580.T n → Site → Site → Site → Site → ℝ≥0)
    (hw : ∀ ω A b c u v, w ω A b c u v ≤ 1)
    (hm : ∀ A b c u v, Measurable fun ω => w ω A b c u v) :
    Ctrl (2 * j) (corrLength L β) (fun k => rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (w η A.val b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
                (interaction L (v.val - c) : ℂ) *
                ((∑' z, ∑' y, F16.latticePhase k (y - z) *
                    (vertexDeficit L β (pathUnion A.val) u.val z v.val y : ℂ)) *
                  (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
                    ((mergeRate L (A.val i) (A.val l)).toReal : ℂ))))
      (pathTest L β (fun (A : Auxiliary580.T n) u v => aux36_deficit_cost L β (2 * j) (corrLength L β)
        (pathUnion A) u v * Auxiliary1100.chords L A)) :=
  path_ctrl6T (m := 2 * j) hξ hb w hw hm (fun A u v k =>
      (∑' z, ∑' y, F16.latticePhase k (y - z) *
        (vertexDeficit L β (pathUnion A) u.val z v.val y : ℂ)) *
      (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
        ((mergeRate L (A i) (A l)).toReal : ℂ)))
    (fun A u v => aux36_deficit_cost L β (2 * j) (corrLength L β) (pathUnion A) u v *
      Auxiliary1100.chords L A)
    (fun A u v => chord_form hξ hb A u.val v.val)

/-- Domain term control with a contact-label weight in `[0,1]`. -/
private theorem domain_ctrl {n L j : ℕ} [NeZero n] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (w : Auxiliary580.Config → Auxiliary580.T n → Site → Site → Site → Site → ℝ≥0)
    (hw : ∀ ω A b c u v, w ω A b c u v ≤ 1)
    (hm : ∀ A b c u v, Measurable fun ω => w ω A b c u v) :
    Ctrl (2 * j) (corrLength L β) (fun k => rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (w η A.val b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
                (interaction L (v.val - c) : ℂ) *
                ∫ ω, ∑' C : clustersOff (pathUnion A.val) ω,
                  ((mergeRate L (pathUnion A.val) C.val).toReal : ℂ) * finLift (fun B =>
                    ∑' z, ∑' y, F16.latticePhase k (y - z) *
                      ((vertexDeficit L β (pathUnion A.val) u.val z v.val y -
                        vertexDeficit L β (pathUnion A.val ∪ B) u.val z v.val y : ℝ) : ℂ))
                    C.val ∂percolationMeasure L β)
      (pathTest L β (fun (A : Auxiliary580.T n) u v =>
        aux36_domain_cost L β (2 * j) (corrLength L β) (pathUnion A) u v)) :=
  path_ctrl6T (m := 2 * j) hξ hb w hw hm (fun A u v k =>
      ∫ ω, ∑' C : clustersOff (pathUnion A) ω,
        ((mergeRate L (pathUnion A) C.val).toReal : ℂ) * finLift (fun B =>
          ∑' z, ∑' y, F16.latticePhase k (y - z) *
            ((vertexDeficit L β (pathUnion A) u.val z v.val y -
              vertexDeficit L β (pathUnion A ∪ B) u.val z v.val y : ℝ) : ℂ))
          C.val ∂percolationMeasure L β)
    (fun A u v => aux36_domain_cost L β (2 * j) (corrLength L β) (pathUnion A) u v)
    (fun A u v => aux36_domain_form hb hξ (pathUnion A) u.val v.val)

/-- A jet bound may be enlarged. -/
private theorem jet_mono {m : ℕ} {ξ B C : ℝ} {k : Space} {f : Space → ℂ}
    (hξ : 0 ≤ ξ) (h : Jet m ξ k f B) (hBC : B ≤ C) : Jet m ξ k f C :=
  ⟨h.hd, fun e i hi => (h.bd e i hi).trans (mul_le_mul_of_nonneg_right hBC (pow_nonneg hξ _))⟩

/-- A constant multiple of a jet is a jet. -/
private theorem jet_smul {m : ℕ} {ξ D : ℝ} {k : Space} {g : Space → ℂ}
    (hg : Jet m ξ k g D) (c : ℂ) : Jet m ξ k (fun x => c * g x) (‖c‖ * D) := by
  have h0 : Jet m ξ k (fun _ => (0 : ℂ)) 0 := by
    refine ⟨contDiffAt_const, fun e i _ => ?_⟩
    have he : ((fun _ : Space => (0 : ℂ)) ∘ line k e) = fun _ => (0 : ℂ) := rfl
    rw [he, iteratedDeriv_const]
    split_ifs <;> simp
  have h := h0.plus hg c
  simp only [zero_add] at h
  exact h

/-- On the stopped window the scale is at most a multiple of the cube of the
normalized bubble. -/
private theorem lam_le_G3 {lam G cw c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hlc : lam ≤ c₀⁻¹) (hcw : 0 < cw) (hG : cw * lam ^ (0.287 : ℝ) ≤ G) :
    lam ≤ c₀⁻¹ * cw⁻¹ ^ 3 * G ^ 3 := by
  have h1 : lam ^ (0.287 : ℝ) ≤ cw⁻¹ * G := by
    rw [← div_eq_inv_mul, le_div_iff₀ hcw, mul_comm]
    exact hG
  have h3 : (lam ^ (0.287 : ℝ)) ^ 3 ≤ (cw⁻¹ * G) ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hlam.le _) h1 3
  have hsplit : lam = lam ^ (0.139 : ℝ) * (lam ^ (0.287 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
    norm_num
  have hone : 1 ≤ c₀⁻¹ := one_le_inv₀ hc₀ |>.mpr hc₀₁
  have h139 : lam ^ (0.139 : ℝ) ≤ c₀⁻¹ := by
    rcases le_total lam 1 with h | h
    · exact (Real.rpow_le_one hlam.le h (by norm_num)).trans hone
    · exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (0.139 : ℝ) ≤ 1)).trans
        ((Real.rpow_one lam).le.trans hlc)
  rw [hsplit]
  calc
    _ ≤ c₀⁻¹ * (cw⁻¹ * G) ^ 3 :=
      mul_le_mul h139 h3 (pow_nonneg (Real.rpow_nonneg hlam.le _) _) (by positivity)
    _ = _ := by ring

end Z6.Auxiliary655
