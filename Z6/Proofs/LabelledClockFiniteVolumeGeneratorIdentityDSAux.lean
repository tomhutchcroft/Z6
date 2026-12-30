module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Evolution.GeneratorAux
public import Z6.Combinatorics.TreeWitnesses

/-!
# Free-box expectations as finite sums

In the free box only the finitely many bonds with both ends in the box are random; every box
expectation is a finite sum over their states with the product weights `1 - exp (-β J_e)` and `exp
(-β J_e)`. The intensity derivative of such a sum is the opening sum `∑_e J_e (Φ(ω^e) - Φ(ω))`
(finite Russo formula), here for complex observables.
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

/-- The box bonds: the bonds with both ends in `box`. -/
def boxBonds (box : Finset Site) : Finset Bond := TreeWitnesses.toBonds box.sym2

theorem mem_boxBonds {box : Finset Site} {e : Bond} :
    e ∈ boxBonds box ↔ ∀ u ∈ e.1, u ∈ box := by
  rw [boxBonds, TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff]

/-- A box state extended by closed bonds outside the box. -/
def ext (box : Finset Site) (η : boxBonds box → Bool) : Bond → Bool :=
  open Classical in fun e => if h : e ∈ boxBonds box then η ⟨e, h⟩ else false

/-- The box state of a configuration. -/
def res (box : Finset Site) (ω : Bond → Bool) : boxBonds box → Bool := fun e => ω e.1

theorem measurable_res (box : Finset Site) : Measurable (res box) :=
  measurable_pi_iff.2 fun e => measurable_pi_apply e.1

/-- The free-box configuration of the statement is the extension of the box state. -/
theorem ite_box_eq (box : Finset Site) (ω : Bond → Bool) (e : Bond)
    [Decidable (∀ u ∈ e.1, u ∈ box)] :
    (if ∀ u ∈ e.1, u ∈ box then ω e else false) = ext box (res box ω) e := by
  unfold ext res
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (mem_boxBonds.2 h1) h2
  · exact absurd (mem_boxBonds.1 h2) h1
  · rfl

/-- The opening profile of the box bonds at intensity `t`. -/
def prof (L : ℕ) (box : Finset Site) (t : ℝ) : boxBonds box → ℝ :=
  fun e => 1 - Real.exp (-t * bondRate L e.1)

/-- The finite box expectation of a complex observable of the extended configuration. -/
def Ex (L : ℕ) (box : Finset Site) (t : ℝ) (Φ : (Bond → Bool) → ℂ) : ℂ :=
  ∑ η, (weight (prof L box t) η : ℂ) * Φ (ext box η)

/-- The law of the box state under the percolation measure. -/
theorem map_res (L : ℕ) (box : Finset Site) (t : ℝ≥0) :
    (percolationMeasure L t).map (res box) =
      Measure.infinitePi fun e : boxBonds box =>
        ProbabilityTheory.bernoulliMeasure true false (percolationProfile L t e.1) := by
  open ProbabilityTheory in
  exact PercLib.Probability.infinitePi_map_comp_injective
    (fun e : Bond => bernoulliMeasure true false (percolationProfile L t e))
    Subtype.val_injective

theorem real_singleton_res (L : ℕ) (box : Finset Site) (t : ℝ≥0) (η : boxBonds box → Bool) :
    ((percolationMeasure L t).map (res box)).real {η} = weight (prof L box t) η := by
  classical
  rw [map_res, measureReal_def, Measure.infinitePi_singleton, tprod_fintype,
    ENNReal.toReal_prod, weight]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hp := coe_percolationProfile L t e.1
  cases hη : η e
  · simp only [Bool.false_eq_true, ↓reduceIte, prof]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    simp [hp]
  · simp only [↓reduceIte, prof]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    simp [hp]

/-- A free-box expectation is the finite sum over box states. -/
theorem integral_eq_Ex (L : ℕ) (box : Finset Site) (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) :
    ∫ ω, Φ (ext box (res box ω)) ∂percolationMeasure L t = Ex L box t Φ := by
  classical
  have hm := measurable_res box
  refine (integral_map (f := fun η => Φ (ext box η)) hm.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable).symm.trans ?_
  rw [integral_fintype Integrable.of_finite, Ex]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [real_singleton_res, Complex.real_smul]

open Classical in
/-- A free-box probability is the finite sum over box states. -/
theorem real_eq_sum (L : ℕ) (box : Finset Site) (t : ℝ≥0) (S : Set (Bond → Bool)) :
    (percolationMeasure L t {ω | ext box (res box ω) ∈ S}).toReal =
      ∑ η, weight (prof L box t) η * if ext box η ∈ S then 1 else 0 := by
  classical
  have hm := measurable_res box
  have hset : {ω | ext box (res box ω) ∈ S} = res box ⁻¹' {η | ext box η ∈ S} := rfl
  rw [hset, ← Measure.map_apply hm (Set.Finite.measurableSet (Set.toFinite _)),
    ← measureReal_def]
  have hs : {η | ext box η ∈ S} = ((Finset.univ.filter fun η => ext box η ∈ S :
      Finset (boxBonds box → Bool)) : Set (boxBonds box → Bool)) := by
    ext η; simp
  rw [hs, ← sum_measureReal_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp [real_singleton_res]

/-- The real finite opening formula: derivative of a finite expectation. -/
theorem hasDerivAt_sum_weight_real (L : ℕ) (box : Finset Site) (t : ℝ)
    (c : (boxBonds box → Bool) → ℝ) :
    HasDerivAt (fun s => ∑ η, weight (prof L box s) η * c η)
      (∑ η, weight (prof L box t) η *
        ∑ e, bondRate L e.1 * (c (force e true η) - c η)) t := by
  have h := Auxiliary27.expectation_opening_deriv (fun e : boxBonds box => bondRate L e.1) t c
  have e1 : (fun s => ∑ η, weight (prof L box s) η * c η) =
      fun s => expectation (fun e : boxBonds box => 1 - Real.exp (-s * bondRate L e.1)) c := by
    funext s
    unfold expectation prof
    exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => mul_comm _ _
  rw [e1]
  convert h using 1
  unfold expectation prof
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => mul_comm _ _

/-- The complex finite opening formula. -/
theorem hasDerivAt_sum_weight (L : ℕ) (box : Finset Site) (t : ℝ)
    (c : (boxBonds box → Bool) → ℂ) :
    HasDerivAt (fun s => ∑ η, (weight (prof L box s) η : ℂ) * c η)
      (∑ η, (weight (prof L box t) η : ℂ) *
        ∑ e, (bondRate L e.1 : ℂ) * (c (force e true η) - c η)) t := by
  have hr := (hasDerivAt_sum_weight_real L box t fun η => (c η).re).ofReal_comp
  have hi := (hasDerivAt_sum_weight_real L box t fun η => (c η).im).ofReal_comp
  have h := hr.add (hi.const_mul Complex.I)
  have e1 : (fun s => ∑ η, (weight (prof L box s) η : ℂ) * c η) =
      fun s => ((∑ η, weight (prof L box s) η * (c η).re : ℝ) : ℂ) +
        Complex.I * ((∑ η, weight (prof L box s) η * (c η).im : ℝ) : ℂ) := by
    funext s
    apply Complex.ext <;> simp [Complex.ofReal_sum, Complex.mul_re, Complex.mul_im]
  rw [e1]
  convert h using 1
  apply Complex.ext <;>
    simp [Complex.ofReal_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im]

end Auxiliary2576
end Z6
