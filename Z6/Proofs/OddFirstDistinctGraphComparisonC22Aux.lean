module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Foundations.Brackets

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Re-rooting of exposure sums under translation invariance

Mass transport on the lattice: when the law, the effective configurations and the test of an
exposure sum are carried along every translation, the rooting weight `1[0 ∈ A_r] / |A_r|` may be
moved from position `r` to any other position `r'`.
-/

public section

namespace Z6
namespace Auxiliary2414

/-- Translation invariance of a labelled test. -/
@[expose] def InvT {g : ContactGraph} {a : Fin g.n → ℕ} (H : LabelledTest g a) : Prop :=
  ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
  H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
    (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)

/-- Translation of every shape of a tuple, as an equivalence. -/
def shapeEquiv (n : ℕ) (z : Fin 6 → ℤ) :
    (Fin n → Finset (Fin 6 → ℤ)) ≃ (Fin n → Finset (Fin 6 → ℤ)) where
  toFun A j := (A j).image (· + z)
  invFun A j := (A j).image (· + -z)
  left_inv A := by
    funext j
    simp only [Finset.image_image, Function.comp_def, add_neg_cancel_right, Finset.image_id']
  right_inv A := by
    funext j
    simp only [Finset.image_image, Function.comp_def, neg_add_cancel_right, Finset.image_id']

theorem mem_image_add (s : Finset (Fin 6 → ℤ)) (y z : Fin 6 → ℤ) :
    y ∈ s.image (· + z) ↔ y - z ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨y - z, h, sub_add_cancel y z⟩

theorem card_image_add (s : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    (s.image (· + z)).card = s.card :=
  Finset.card_image_of_injective _ (add_left_injective z)

theorem image_add_inj {s t : Finset (Fin 6 → ℤ)} (z : Fin 6 → ℤ) :
    s.image (· + z) = t.image (· + z) ↔ s = t :=
  (Finset.image_injective (add_left_injective z)).eq_iff

variable {g : ContactGraph} {a : Fin g.n → ℕ}

/-- The labelled weight is carried along translations of an invariant test. -/
theorem labelledWeight_shift (L : ℕ) (F : LabelledTest g a) (hF : InvT F) (z : Fin 6 → ℤ)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g a F (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z)) =
      labelledWeight L g a F η A := by
  unfold labelledWeight
  let eℓ : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.addRight z) (Equiv.addRight z)
  let ev : ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) ≃ ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => Equiv.addRight z
  rw [← eℓ.tsum_eq]
  refine tsum_congr fun ℓ => ?_
  rw [← ev.tsum_eq]
  refine tsum_congr fun v => ?_
  have hF' := (hF z η A ℓ v).symm
  rw [show eℓ ℓ = fun e => ((ℓ e).1 + z, (ℓ e).2 + z) from rfl,
    show ev v = fun j k => v j k + z from rfl, hF']
  simp only [mem_image_add, add_sub_cancel_right, add_sub_add_right_eq_sub]

/-- A test that reads only the internal bonds of each shape has a measurable weight. -/
theorem measurable_labelledWeight (L : ℕ) (F : LabelledTest g a) (hF : Auxiliary164.Ex.Internal F)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Measurable fun η : Fin g.n → Bond → Bool => labelledWeight L g a F η A := by
  have heq : (fun η : Fin g.n → Bond → Bool => labelledWeight L g a F η A) = fun η =>
      ∑' B : Auxiliary164.Ex.Marks g, {η : Fin g.n → Bond → Bool |
        ∀ i, Auxiliary164.Ex.records (A i) (B i) (η i)}.indicator
          (fun _ => labelledWeight L g a F (Auxiliary164.Ex.readMarks B) A) η := by
    funext η
    choose B hB using fun i => Auxiliary164.Ex.exists_records (A i) (η i)
    rw [tsum_eq_single B]
    · rw [Set.indicator_of_mem (show η ∈ {η : Fin g.n → Bond → Bool |
        ∀ i, Auxiliary164.Ex.records (A i) (B i) (η i)} from hB)]
      exact Auxiliary164.Ex.weight_eq L F hF η A B hB
    · intro C hC
      apply Set.indicator_of_notMem
      intro h
      apply hC
      funext i
      exact Finset.ext fun e => (h i e).trans (hB i e).symm
  rw [heq]
  refine Measurable.tsum fun B => measurable_const.indicator ?_
  simp only [Auxiliary164.Ex.records, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun e =>
    MeasurableSet.iff (MeasurableSet.const _) ?_
  rw [Set.ofPred_and]
  have hme : Measurable fun η : Fin g.n → Bond → Bool => η i e :=
    (measurable_pi_apply e).comp (measurable_pi_apply i)
  exact (MeasurableSet.const _).inter (hme (measurableSet_singleton true))

/-- The rooting coefficient `1[0 ∈ A_r] / |A_r|`. -/
noncomputable def rootCoeff (r : Fin g.n) (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if (0 : Fin 6 → ℤ) ∈ A r then ((A r).card : ℝ≥0∞)⁻¹ else 0

/-- The unrooted mass of a tuple of shapes. -/
noncomputable def unrooted (L : ℕ) (β : ℝ≥0)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (F : LabelledTest g a) (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | law ω A}.indicator (fun ω => labelledWeight L g a F (η ω A) A) ω
    ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β

theorem exposureSum_eq_tsum (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (F : LabelledTest g a) (hF : Auxiliary164.Ex.Internal F)
    (hmeas : ∀ A, MeasurableSet {ω | law ω A}) (hηm : ∀ A i, Measurable fun ω => η ω A i) :
    exposureSum L β g r law η a F = ∑' A, unrooted L β law η F A * rootCoeff r A := by
  have hf : ∀ A, Measurable fun ω : Option (Fin g.n) → Bond → Bool =>
      {ω | law ω A}.indicator (fun ω => labelledWeight L g a F (η ω A) A) ω :=
    fun A => ((measurable_labelledWeight L F hF A).comp
      (Measurable.of_eval (hηm A))).indicator (hmeas A)
  have hm : ∀ A, Measurable fun ω : Option (Fin g.n) → Bond → Bool =>
      {ω | law ω A}.indicator (fun ω => labelledWeight L g a F (η ω A) A) ω * rootCoeff r A :=
    fun A => (hf A).mul_const _
  unfold exposureSum
  calc
    _ = ∫⁻ ω, ∑' A, {ω | law ω A}.indicator
          (fun ω => labelledWeight L g a F (η ω A) A) ω * rootCoeff r A
        ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      by_cases hl : law ω A <;> by_cases h0 : (0 : Fin 6 → ℤ) ∈ A r <;>
        simp [hl, h0, rootCoeff, div_eq_mul_inv]
    _ = _ := by
      rw [lintegral_tsum fun A => (hm A).aemeasurable]
      refine tsum_congr fun A => ?_
      exact lintegral_mul_const _ (hf A)

theorem unrooted_shift (L : ℕ) (β : ℝ≥0)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (F : LabelledTest g a) (hF : InvT F)
    (hlaw : ∀ z ω A, law (fun o => shiftConfig z (ω o)) (fun j => (A j).image (· + z)) ↔
      law ω A)
    (hη : ∀ z ω A i, η (fun o => shiftConfig z (ω o)) (fun j => (A j).image (· + z)) i =
      shiftConfig z (η ω A i))
    (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    unrooted L β law η F (shapeEquiv g.n z A) = unrooted L β law η F A := by
  let s : (Option (Fin g.n) → Bond → Bool) ≃ᵐ (Option (Fin g.n) → Bond → Bool) :=
    MeasurableEquiv.piCongrRight fun _ => shiftConfig z
  have hs : MeasurePreserving s (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β)
      (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_shiftConfig L β z
  unfold unrooted
  rw [← hs.lintegral_comp_emb s.measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  have hsω : s ω = fun o => shiftConfig z (ω o) := rfl
  have hηω : η (s ω) (shapeEquiv g.n z A) = fun j => shiftConfig z (η ω A j) := by
    funext j
    exact hη z ω A j
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hηω, hsω]
  simp only [shapeEquiv, Equiv.coe_fn_mk, hlaw]
  rw [labelledWeight_shift L F hF z]

theorem unrooted_empty (L : ℕ) (β : ℝ≥0)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (F : LabelledTest g a) (hne : ∀ ω A, law ω A → ∀ i, (A i).Nonempty)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) (hA : A i = ∅) :
    unrooted L β law η F A = 0 := by
  unfold unrooted
  refine (lintegral_congr fun ω => ?_).trans (lintegral_zero)
  refine Set.indicator_of_notMem (fun h => ?_) _
  have := hne ω A h i
  rw [hA] at this
  exact Finset.not_nonempty_empty this

theorem tsum_mem_one (s : Finset (Fin 6 → ℤ)) :
    ∑' x : Fin 6 → ℤ, (if x ∈ s then (1 : ℝ≥0∞) else 0) = s.card := by
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [hx])]
  rw [Finset.sum_congr rfl (fun x hx => ite_eq_left hx)]
  simp

/-- Spreading the second root over its shape. -/
theorem spread (Φ : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (hΦ : ∀ A i, A i = ∅ → Φ A = 0) (r r' : Fin g.n) :
    ∑' A, Φ A * rootCoeff r A = ∑' A, ∑' x : Fin 6 → ℤ, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r then 1 else 0) * (if x ∈ A r' then 1 else 0) *
        (((A r).card : ℝ≥0∞)⁻¹ * ((A r').card : ℝ≥0∞)⁻¹)) := by
  refine tsum_congr fun A => ?_
  have h1 : ∑' x : Fin 6 → ℤ, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r then 1 else 0) * (if x ∈ A r' then 1 else 0) *
        (((A r).card : ℝ≥0∞)⁻¹ * ((A r').card : ℝ≥0∞)⁻¹)) =
      Φ A * (if (0 : Fin 6 → ℤ) ∈ A r then 1 else 0) * ((A r).card : ℝ≥0∞)⁻¹ *
        (((A r').card : ℝ≥0∞)⁻¹ * ∑' x : Fin 6 → ℤ, (if x ∈ A r' then (1 : ℝ≥0∞) else 0)) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    ring
  rw [h1, tsum_mem_one]
  rcases (A r').eq_empty_or_nonempty with he | hne
  · simp [hΦ A r' he]
  · rw [ENNReal.inv_mul_cancel (by simpa using hne.ne_empty) (ENNReal.natCast_ne_top _)]
    by_cases h0 : (0 : Fin 6 → ℤ) ∈ A r <;> simp [rootCoeff, h0]

/-- Mass transport: translating so that the spread point sits at the origin. -/
theorem transport (Φ : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (hΦ : ∀ z A, Φ (shapeEquiv g.n z A) = Φ A) (r r' : Fin g.n) :
    ∑' A, ∑' x : Fin 6 → ℤ, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r then 1 else 0) * (if x ∈ A r' then 1 else 0) *
        (((A r).card : ℝ≥0∞)⁻¹ * ((A r').card : ℝ≥0∞)⁻¹)) =
    ∑' A, ∑' x : Fin 6 → ℤ, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r' then 1 else 0) * (if x ∈ A r then 1 else 0) *
        (((A r').card : ℝ≥0∞)⁻¹ * ((A r).card : ℝ≥0∞)⁻¹)) := by
  rw [tsum_comm]
  have step : ∀ x : Fin 6 → ℤ, ∑' A, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r then 1 else 0) * (if x ∈ A r' then 1 else 0) *
        (((A r).card : ℝ≥0∞)⁻¹ * ((A r').card : ℝ≥0∞)⁻¹)) =
      ∑' A, Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r' then 1 else 0) * (if -x ∈ A r then 1 else 0) *
        (((A r').card : ℝ≥0∞)⁻¹ * ((A r).card : ℝ≥0∞)⁻¹)) := by
    intro x
    rw [← (shapeEquiv g.n x).tsum_eq]
    refine tsum_congr fun A => ?_
    rw [hΦ]
    simp only [shapeEquiv, Equiv.coe_fn_mk, mem_image_add, card_image_add, zero_sub, sub_self]
    ring
  rw [tsum_congr step, tsum_comm]
  refine tsum_congr fun A => ?_
  exact (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun x => Φ A *
      ((if (0 : Fin 6 → ℤ) ∈ A r' then 1 else 0) * (if x ∈ A r then 1 else 0) *
        (((A r').card : ℝ≥0∞)⁻¹ * ((A r).card : ℝ≥0∞)⁻¹)))

/-- **Re-rooting.** Under translation covariance of the law and of the effective configurations and
translation invariance of the test, the exposure sum does not depend on the root position. -/
theorem exposureSum_reroot (L : ℕ) (β : ℝ≥0) (r r' : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (F : LabelledTest g a) (hFi : Auxiliary164.Ex.Internal F) (hF : InvT F)
    (hlaw : ∀ z ω A, law (fun o => shiftConfig z (ω o)) (fun j => (A j).image (· + z)) ↔
      law ω A)
    (hη : ∀ z ω A i, η (fun o => shiftConfig z (ω o)) (fun j => (A j).image (· + z)) i =
      shiftConfig z (η ω A i))
    (hne : ∀ ω A, law ω A → ∀ i, (A i).Nonempty)
    (hmeas : ∀ A, MeasurableSet {ω | law ω A}) (hηm : ∀ A i, Measurable fun ω => η ω A i) :
    exposureSum L β g r law η a F = exposureSum L β g r' law η a F := by
  rw [exposureSum_eq_tsum L β r law η F hFi hmeas hηm,
    exposureSum_eq_tsum L β r' law η F hFi hmeas hηm]
  have hΦ0 : ∀ A i, A i = ∅ → unrooted L β law η F A = 0 :=
    fun A i hA => unrooted_empty L β law η F hne A i hA
  have hΦs : ∀ z A, unrooted L β law η F (shapeEquiv g.n z A) = unrooted L β law η F A :=
    unrooted_shift L β law η F hF hlaw hη
  rw [spread _ hΦ0 r r', spread _ hΦ0 r' r, transport _ hΦs r r']

end Auxiliary2414
end Z6
