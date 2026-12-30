module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux7
public import Z6.Proofs.ConditionalAlternatingExposureChainAux2
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3

/-! # Fixed-label coefficients of the masked test -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

/-- The masked test with the configurations read off marks. -/
noncomputable def maskOf (q : ContactGraph) (A : Fin q.n → Finset (Fin 6 → ℤ)) (B : Fin q.n → Finset Bond) :
    Fin q.n → Bond → Bool :=
  fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then Auxiliary164.Ex.readMarks B j e else false

theorem maskOf_eq (q : ContactGraph) (A A' : Fin q.n → Finset (Fin 6 → ℤ))
    (B B' : Fin q.n → Finset Bond) (hA : ∀ j, q.odd j = true → A j = A' j)
    (hB : ∀ j, q.odd j = true → B j = B' j) : maskOf q A B = maskOf q A' B' := by
  funext j e
  unfold maskOf
  by_cases hj : q.odd j = true
  · rw [hA j hj]
    unfold Auxiliary164.Ex.readMarks
    rw [hB j hj]
  · simp [hj]

/-- The fixed-label coefficient of a tuple. -/
noncomputable def kap (L : ℕ) (β : ℝ≥0) (q : ContactGraph) (a : Fin q.n → ℕ) (Γ : ℝ)
    (F : LabelledTest q a) (r : Fin q.n) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (v : (i : Fin q.n) → Fin (a i) → Fin 6 → ℤ)
    (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) : ℝ≥0∞ :=
  if (0 : Fin 6 → ℤ) ∈ (t r).1 then
    ((∏ e, if (ℓ e).1 ∈ (t (q.ends e).1).1 ∧ (ℓ e).2 ∈ (t (q.ends e).2).1 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ (t i).1 then (1 : ℝ≥0∞) else 0) *
      withCutoff L β q a Γ F (Auxiliary164.Ex.readMarks (fun i => (t i).2)) (fun i => (t i).1) ℓ v) *
      ((t r).1.card : ℝ≥0∞)⁻¹
  else 0

theorem coeff_split (L : ℕ) (β : ℝ≥0) (q : ContactGraph) (a : Fin q.n → ℕ) (Γ : ℝ)
    (F : LabelledTest q a) (r : Fin q.n) (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) :
    Auxiliary164.Ex.coeff L r (withCutoff L β q a Γ F) (fun i => (t i).1) (fun i => (t i).2) =
      ∑' ℓ, ∑' v, kap L β q a Γ F r ℓ v t := by
  unfold Auxiliary164.Ex.coeff labelledWeight kap
  split_ifs with h
  · rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ℓ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [mul_comm]
  · simp

theorem ite_mono {p p' : Prop} [Decidable p] [Decidable p'] (h : p → p') (x : ℝ≥0∞) :
    (if p then x else 0) ≤ if p' then x else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h hp)]
  · rw [ite_eq_right hp]
    exact zero_le

section Masked

variable {L : ℕ} {β : ℝ≥0} {q : ContactGraph} {a : Fin q.n → ℕ} {Γ : ℝ} (Φ : LabelledTest q a)
  (r : Fin q.n) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
  (v : (i : Fin q.n) → Fin (a i) → Fin 6 → ℤ)

/-- The fixed-label coefficient of the masked test only sees the clusters and the odd bonds. -/
theorem kap_congr (t t' : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond)
    (h1 : ∀ i, (t i).1 = (t' i).1) (h2 : ∀ j, q.odd j = true → (t j).2 = (t' j).2) :
    kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v t =
      kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v t' := by
  have hm : (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ (t j).1) then
        Auxiliary164.Ex.readMarks (fun i => (t i).2) j e else false) =
      (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ (t' j).1) then
        Auxiliary164.Ex.readMarks (fun i => (t' i).2) j e else false) :=
    maskOf_eq q (fun i => (t i).1) (fun i => (t' i).1) (fun i => (t i).2) (fun i => (t' i).2)
      (fun j _ => h1 j) h2
  unfold kap withCutoff
  beta_reduce
  rw [hm]
  simp only [h1]

/-- The fixed-label coefficient does not see the internal bonds of an even position. -/
theorem kap_marks (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n)
    (hk : q.odd k = false) (A : Finset (Fin 6 → ℤ)) (B B' : Finset Bond) :
    kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v
        (Function.update t k (A, B)) =
      kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v
        (Function.update t k (A, B')) := by
  refine kap_congr Φ r ℓ v _ _ (fun i => ?_) (fun j hj => ?_)
  · by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  · have hjk : j ≠ k := fun h => by rw [h, hk] at hj; exact absurd hj (by decide)
    simp [Function.update_of_ne hjk]

/-- The fixed-label coefficient is supported on clusters through a label of an incident edge. -/
theorem kap_supp (hinc : ∀ i, ∃ e, (q.ends e).1 = i ∨ (q.ends e).2 = i)
    (test : LabelledTest q a) (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n) :
    ∃ x0, ∀ A B, x0 ∉ A → kap L β q a Γ test r ℓ v (Function.update t k (A, B)) = 0 := by
  obtain ⟨e, he⟩ := hinc k
  rcases he with h | h
  · refine ⟨(ℓ e).1, fun A B hx => ?_⟩
    unfold kap
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ e)]
      · simp
      · rw [h, Function.update_self]
        simp [hx]
    · rfl
  · refine ⟨(ℓ e).2, fun A B hx => ?_⟩
    unfold kap
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ e)]
      · simp
      · rw [h, Function.update_self]
        simp [hx]
    · rfl

/-- The fixed-label coefficient increases in an even cluster other than the root. -/
theorem kap_mono (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmono : ∀ η A A' ℓ v, (∀ j, q.odd j = true → A j = A' j) →
      (∀ j, q.odd j = false → A j ⊆ A' j) → Φ η A ℓ v ≤ Φ η A' ℓ v)
    (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n)
    (hk : q.odd k = false) (hr : r ≠ k) (A A' : Finset (Fin 6 → ℤ)) (B B' : Finset Bond)
    (hA : A ⊆ A') :
    kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v
        (Function.update t k (A, B)) ≤
      kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
        if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v
        (Function.update t k (A', B')) := by
  have sub : ∀ i, (Function.update t k (A, B) i).1 ⊆ (Function.update t k (A', B') i).1 := by
    intro i
    by_cases hi : i = k
    · subst hi
      simpa using hA
    · simp [Function.update_of_ne hi]
  have hodd : ∀ j, q.odd j = true →
      (Function.update t k (A, B) j) = t j ∧ (Function.update t k (A', B') j) = t j := by
    intro j hj
    have hjk : j ≠ k := fun h => by rw [h, hk] at hj; exact absurd hj (by decide)
    exact ⟨Function.update_of_ne hjk _ _, Function.update_of_ne hjk _ _⟩
  have hm : (fun j e => if q.odd j = true ∧
        (∀ x ∈ e.val, x ∈ (Function.update t k (A, B) j).1) then
        Auxiliary164.Ex.readMarks (fun i => (Function.update t k (A, B) i).2) j e else false) =
      (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ (Function.update t k (A', B') j).1) then
        Auxiliary164.Ex.readMarks (fun i => (Function.update t k (A', B') i).2) j e else false) :=
    maskOf_eq q _ _ _ _
      (fun j hj => by simp only [(hodd j hj).1, (hodd j hj).2])
      (fun j hj => by simp only [(hodd j hj).1, (hodd j hj).2])
  unfold kap withCutoff
  beta_reduce
  rw [hm]
  simp only [Function.update_of_ne hr]
  split_ifs with h0
  · gcongr ?_ * ?_ * (?_ * ?_) * _
    · exact Finset.prod_le_prod fun e _ => ite_mono (fun h => ⟨sub _ h.1, sub _ h.2⟩) _
    · exact Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun s _ =>
        ite_mono (fun h => sub i h) _
    · exact Auxiliary2410.cutoffWeight_mono hβ q Γ sub
    · refine hmono _ _ _ ℓ v (fun j hj => by simp only [(hodd j hj).1, (hodd j hj).2])
        fun j _ => sub j
  · exact le_rfl

end Masked

end OddFirstPathSingleLeafBound
end V2
end Z6
