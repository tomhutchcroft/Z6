module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import PercLib.Probability.ProdBernoulli
public import Z6.Statements.PercolationMeasure

/-!
# Product Bernoulli measures on `ι → Bool`

The shared carrier for the external probability inputs (Harris, BK, Russo): an independent
product measure on `ι → Bool`, with `true` meaning open. It is `Measure.infinitePi` of the
Bernoulli laws, exactly the shape of `Z6.percolationMeasure`. A measurable equivalence with
`Set ι` identifies it with PercLib's `prodBernoulli`, through which the PercLib proofs are
transported.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Z6

/-- The independent product Bernoulli measure on `ι → Bool`: coordinate `i` is `true` (open)
with probability `p i`. -/
noncomputable def bernoulliPi {ι : Type*} (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi fun i => bernoulliMeasure true false (p i)

instance {ι : Type*} (p : ι → unitInterval) : IsProbabilityMeasure (bernoulliPi p) := by
  unfold bernoulliPi; infer_instance

/-- `Bool` is measurably equivalent to `Prop` (`true ↦ True`). -/
noncomputable def boolPropEquiv : Bool ≃ᵐ Prop where
  toEquiv := Equiv.propEquivBool.symm
  measurable_toFun := measurable_from_top
  measurable_invFun := measurable_from_top

/-- The measurable equivalence `(ι → Bool) ≃ᵐ Set ι` sending a configuration to its set of
open coordinates. -/
noncomputable def openSetEquiv (ι : Type*) : (ι → Bool) ≃ᵐ Set ι :=
  (MeasurableEquiv.piCongrRight fun _ : ι => boolPropEquiv).trans MeasurableEquiv.setOfPred

theorem mem_openSetEquiv {ι : Type*} (ω : ι → Bool) (i : ι) :
    i ∈ openSetEquiv ι ω ↔ ω i = true := by
  simp only [openSetEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_setOfPred]
  exact Iff.rfl

/-- The transport of `bernoulliPi p` to `Set ι` is PercLib's `prodBernoulli p`. -/
theorem map_openSetEquiv_bernoulliPi {ι : Type*} (p : ι → unitInterval) :
    (bernoulliPi p).map (openSetEquiv ι) = PercLib.Probability.prodBernoulli p := by
  rw [PercLib.Probability.prodBernoulli_eq_map, bernoulliPi]
  have h1 : (openSetEquiv ι : (ι → Bool) → Set ι) =
      (fun q : ι → Prop => {i | q i}) ∘ (fun (ω : ι → Bool) i => boolPropEquiv (ω i)) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  rw [Measure.infinitePi_map_pi _ (f := fun _ => (boolPropEquiv : Bool → Prop))
    (fun _ => boolPropEquiv.measurable)]
  congr 1
  funext i
  rw [map_bernoulliMeasure]
  have ht : boolPropEquiv true = True := by simp [boolPropEquiv, Equiv.propEquivBool]
  have hf : boolPropEquiv false = False := by simp [boolPropEquiv, Equiv.propEquivBool]
  rw [ht, hf]

theorem isUpperSet_image_openSetEquiv {ι : Type*} {C : Set (ι → Bool)} (hC : IsUpperSet C) :
    IsUpperSet (openSetEquiv ι '' C) := by
  intro a b hab ha
  obtain ⟨x, hx, rfl⟩ := ha
  refine ⟨(openSetEquiv ι).symm b, hC (fun i => Bool.le_iff_imp.2 fun hi => ?_) hx, by simp⟩
  have h1 := hab ((mem_openSetEquiv x i).2 hi)
  rwa [← (openSetEquiv ι).apply_symm_apply b, mem_openSetEquiv] at h1

theorem mem_image_openSetEquiv {ι : Type*} {C : Set (ι → Bool)} {x : ι → Bool} :
    openSetEquiv ι x ∈ openSetEquiv ι '' C ↔ x ∈ C :=
  (openSetEquiv ι).injective.mem_set_image

theorem openSetEquiv_update_true {ι : Type*} [DecidableEq ι] (x : ι → Bool) (e : ι) :
    openSetEquiv ι (Function.update x e true) = insert e (openSetEquiv ι x) := by
  ext i
  rw [mem_openSetEquiv, Set.mem_insert_iff, mem_openSetEquiv]
  by_cases h : i = e <;> simp [h, Function.update_of_ne]

theorem openSetEquiv_update_false {ι : Type*} [DecidableEq ι] (x : ι → Bool) (e : ι) :
    openSetEquiv ι (Function.update x e false) = openSetEquiv ι x \ {e} := by
  ext i
  rw [mem_openSetEquiv, Set.mem_sdiff, mem_openSetEquiv]
  by_cases h : i = e <;> simp [h, Function.update_of_ne]

theorem bernoulliPi_apply {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool)) :
    bernoulliPi p A = PercLib.Probability.prodBernoulli p (openSetEquiv ι '' A) := by
  rw [← map_openSetEquiv_bernoulliPi, MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image]

theorem bernoulliPi_real {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool)) :
    (bernoulliPi p).real A = (PercLib.Probability.prodBernoulli p).real (openSetEquiv ι '' A) := by
  rw [Measure.real, Measure.real, bernoulliPi_apply]

theorem bernoulliPi_eq {ι : Type*} (p : ι → unitInterval) :
    bernoulliPi p = Measure.infinitePi fun i => bernoulliMeasure true false (p i) := rfl

/-- The bond-probability profile of `Z6.percolationMeasure L β`. -/
noncomputable def percolationProfile (L : ℕ) (β : ℝ≥0) : Bond → unitInterval := fun e =>
  ⟨1 - Real.exp (-((β : ℝ) * Sym2.lift ⟨fun x y => interaction L (y - x), fun x y => by
      show interaction L (y - x) = interaction L (x - y)
      rw [← neg_sub y x]
      simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]⟩ e.1)),
    by
      rcases e with ⟨e, -⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.lift_mk, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
        unfold interaction
        split_ifs <;> positivity,
    sub_le_self _ (Real.exp_pos _).le⟩

/-- Our percolation measure is a `bernoulliPi`, so the product-measure inputs apply to it. -/
theorem percolationMeasure_eq_bernoulliPi (L : ℕ) (β : ℝ≥0) :
    percolationMeasure L β = bernoulliPi (percolationProfile L β) := rfl

end Z6

end
