module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-! The finite configuration derivative in open-bond form. -/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Use the configuration-level generator on a finite set of allowed bonds, with the common positive
rate j. The open-bond form is at β > 0. -/
theorem clock_finite_open_bond_expectation_derivative_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instFintype : Fintype Λ)
      (instDecidableEq : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    {L : ℕ} (hL : 1 ≤ L)
    (E : Finset Bond) (hE : ∀ e ∈ E, bondRate L e = entryJ L)
    (f : (E → Bool) → ℝ) {β : ℝ≥0} (hβ : 0 < β) :
    let w (r : ℝ) (ω : E → Bool) : ℝ :=
      ∏ e : E, if ω e = true then 1 - Real.exp (-(r * entryJ L))
        else Real.exp (-(r * entryJ L))
    HasDerivAt (fun r : ℝ => ∑ ω : E → Bool, w r ω * f ω)
      (switchingFactor L β * ∑ e : E, ∑ ω : E → Bool,
        w (β : ℝ) ω * (if ω e = true then f ω - f (Function.update ω e false) else 0))
      (β : ℝ) := by
  -- Differentiate the finite configuration weights one coordinate at a time.
  let q (r : ℝ) := Real.exp (-(r * entryJ L))
  let p (r : ℝ) (b : Bool) := if b = true then 1 - q r else q r
  let c := entryJ L * q β
  let d (b : Bool) := if b = true then c else -c
  let W (ω : E → Bool) : ℝ := ∏ i : E, p β (ω i)
  let P (e : E) (ω : E → Bool) : ℝ :=
    ∏ i ∈ Finset.univ.erase e, p β (ω i)
  have hq : HasDerivAt q (-c) (β : ℝ) := by
    have hh : HasDerivAt (fun r : ℝ => -(r * entryJ L)) (-entryJ L) (β : ℝ) :=
      ((hasDerivAt_id (β : ℝ)).mul_const (entryJ L)).neg.congr_deriv (by ring)
    convert hh.exp using 1
    simp [c, q, mul_comm]
  have hp (b : Bool) : HasDerivAt (fun r => p r b) (d b) (β : ℝ) := by
    cases b
    · simpa [p, d] using hq
    · simpa [p, d] using hq.const_sub 1
  have hprod (ω : E → Bool) :
      HasDerivAt (fun r => ∏ e : E, p r (ω e))
        (∑ e : E, P e ω * d (ω e)) (β : ℝ) := by
    simpa only [P, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset E))
        fun i _ => hp (ω i))
  have hsum :
      HasDerivAt (fun r => ∑ ω : E → Bool, (∏ e : E, p r (ω e)) * f ω)
        (∑ ω : E → Bool, (∑ e : E, P e ω * d (ω e)) * f ω) (β : ℝ) :=
    HasDerivAt.fun_sum fun ω _ => (hprod ω).mul_const (f ω)
  change HasDerivAt (fun r => ∑ ω : E → Bool, (∏ e : E, p r (ω e)) * f ω)
    (switchingFactor L β * ∑ e : E, ∑ ω : E → Bool,
      W ω * (if ω e = true then f ω - f (Function.update ω e false) else 0)) (β : ℝ)
  refine hsum.congr_deriv ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  -- Flipping this bond pairs the negative derivative terms with open configurations.
  let flip (ω : E → Bool) := Function.update ω e (!(ω e))
  have hflip (ω : E → Bool) : flip ω e = !(ω e) := by simp [flip]
  have hflip_ne (ω : E → Bool) {i : E} (hi : i ≠ e) : flip ω i = ω i :=
    Function.update_of_ne hi _ _
  have hflip_inv : Function.Involutive flip := by
    intro ω
    funext i
    by_cases hi : i = e
    · subst i
      simp [hflip]
    · rw [hflip_ne _ hi, hflip_ne _ hi]
  have hP (ω : E → Bool) : P e (flip ω) = P e ω := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hflip_ne _ (Finset.ne_of_mem_erase hi)]
  have hclosed (ω : E → Bool) (ho : ω e = true) : flip ω = Function.update ω e false := by
    simp [flip, ho]
  have hneg :
      (∑ ω : E → Bool, if ω e = true then 0 else P e ω * c * f ω) =
      ∑ ω : E → Bool, if ω e = true then P e ω * c * f (Function.update ω e false)
        else 0 := by
    let g (ω : E → Bool) := if ω e = true then 0 else P e ω * c * f ω
    change (∑ ω, g ω) = _
    rw [← hflip_inv.bijective.sum_comp g]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ho : ω e
    · simp [g, hflip, ho]
    · have hfalse : flip ω e ≠ true := by simp [hflip, ho]
      change g (flip ω) = P e ω * c * f (Function.update ω e false)
      unfold g
      rw [ite_eq_right hfalse, hP, hclosed ω ho]
  have hsplit :
      (∑ ω : E → Bool, P e ω * d (ω e) * f ω) =
      (∑ ω : E → Bool, if ω e = true then P e ω * c * f ω else 0) -
      (∑ ω : E → Bool, if ω e = true then 0 else P e ω * c * f ω) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> simp [d]
  rw [hsplit, hneg, ← Finset.sum_sub_distrib, Finset.mul_sum]
  -- Restore the open-bond factor in the product weight.
  have hscale : c = switchingFactor L β * (1 - q β) := by
    have hpos : 0 < (β : ℝ) * entryJ L := mul_pos (by exact_mod_cast hβ) (entryJ_pos hL)
    have hexp : 1 < Real.exp ((β : ℝ) * entryJ L) := Real.one_lt_exp_iff.mpr hpos
    unfold c q switchingFactor
    generalize (β : ℝ) * entryJ L = x at hexp ⊢
    rw [Real.exp_neg]
    field_simp [ne_of_gt (sub_pos.mpr hexp), (Real.exp_pos x).ne']
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases ho : ω e
  · simp
  · have hW : W ω = P e ω * (1 - q β) := by
      have hfactor : p β (ω e) = 1 - q β := by simp [p, ho]
      rw [← hfactor]
      exact (Finset.prod_erase_mul Finset.univ (fun i : E => p β (ω i))
        (Finset.mem_univ e)).symm
    simp only [ite_true, hW]
    rw [hscale]
    ring

end Z6
