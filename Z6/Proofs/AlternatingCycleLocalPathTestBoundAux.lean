module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.TwoPoint.Translation

/-!
# Re-rooting of exposure sums

The exposure sum rooted at position `i₀` equals the one rooted at `i₁` when the law, the effective
configurations and the test are covariant under a common translation. Mass transport on `ℤ⁶`.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Z6
namespace Auxiliary2976.AlternatingCycleLocalPathTestBound

/-- Translate every shape by `z`. -/
def shA {n : ℕ} (z : Fin 6 → ℤ) (A : Fin n → Finset (Fin 6 → ℤ)) : Fin n → Finset (Fin 6 → ℤ) :=
  fun i => (A i).image (· + z)

/-- Translate every configuration by `z`. -/
noncomputable def shW {ι : Type*} (z : Fin 6 → ℤ) (ω : ι → Bond → Bool) : ι → Bond → Bool :=
  fun j => shiftConfig z (ω j)

theorem mem_shA {n : ℕ} (z : Fin 6 → ℤ) (A : Fin n → Finset (Fin 6 → ℤ)) (i : Fin n)
    (x : Fin 6 → ℤ) : x + z ∈ shA z A i ↔ x ∈ A i := by
  simp [shA]

theorem card_shA {n : ℕ} (z : Fin 6 → ℤ) (A : Fin n → Finset (Fin 6 → ℤ)) (i : Fin n) :
    (shA z A i).card = (A i).card :=
  Finset.card_image_of_injective _ (add_left_injective z)

/-- Translation of shape tuples as an equivalence. -/
def shAEquiv (n : ℕ) (z : Fin 6 → ℤ) :
    (Fin n → Finset (Fin 6 → ℤ)) ≃ (Fin n → Finset (Fin 6 → ℤ)) where
  toFun := shA z
  invFun := shA (-z)
  left_inv A := by
    funext i
    simp only [shA, Finset.image_image, Function.comp_def, add_neg_cancel_right, Finset.image_id']
  right_inv A := by
    funext i
    simp only [shA, Finset.image_image, Function.comp_def, neg_add_cancel_right, Finset.image_id']

theorem labelledWeight_shift (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F : LabelledTest g a) (z : Fin 6 → ℤ)
    (hF : ∀ η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = F η A ℓ v)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g a F (shW z η) (shA z A) = labelledWeight L g a F η A := by
  classical
  unfold labelledWeight
  let eℓ : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.addRight z) (Equiv.addRight z)
  let ev : ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) ≃ ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => Equiv.addRight z
  rw [← eℓ.tsum_eq]
  refine tsum_congr fun ℓ => ?_
  rw [← ev.tsum_eq]
  refine tsum_congr fun v => ?_
  have h := hF η A ℓ v
  have h' : F (shW z η) (shA z A) (eℓ ℓ) (ev v) = F η A ℓ v := h
  rw [h']
  congr 2
  · refine Finset.prod_congr rfl fun e _ => ?_
    have h1 : eℓ ℓ e = ((ℓ e).1 + z, (ℓ e).2 + z) := rfl
    rw [h1]
    simp only [mem_shA, add_sub_add_right_eq_sub]
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_
    have h1 : ev v i s = v i s + z := rfl
    rw [h1]
    simp only [mem_shA]

/-- Mass transport on `ℤ⁶` for a translation covariant kernel of configurations. -/
theorem mass_transport {ι : Type} [Fintype ι] (L : ℕ) (β : ℝ≥0)
    (h : (Fin 6 → ℤ) → (Fin 6 → ℤ) → (ι → Bond → Bool) → ℝ≥0∞)
    (hm : ∀ x y, Measurable (h x y))
    (hc : ∀ x y z ω, h (x + z) (y + z) (shW z ω) = h x y ω) :
    ∫⁻ ω, ∑' y, h 0 y ω ∂Measure.pi (fun _ : ι => percolationMeasure L β) =
      ∫⁻ ω, ∑' x, h x 0 ω ∂Measure.pi (fun _ : ι => percolationMeasure L β) := by
  rw [lintegral_tsum (fun y => (hm 0 y).aemeasurable),
    lintegral_tsum (fun x => (hm x 0).aemeasurable)]
  have key : ∀ x, ∫⁻ ω, h x 0 ω ∂Measure.pi (fun _ : ι => percolationMeasure L β) =
      ∫⁻ ω, h 0 (-x) ω ∂Measure.pi (fun _ : ι => percolationMeasure L β) := by
    intro x
    have hp : MeasureTheory.MeasurePreserving (shW (ι := ι) x)
        (Measure.pi (fun _ : ι => percolationMeasure L β))
        (Measure.pi (fun _ : ι => percolationMeasure L β)) :=
      measurePreserving_pi (fun _ : ι => percolationMeasure L β)
        (fun _ : ι => percolationMeasure L β) (f := fun _ => shiftConfig x)
        (fun _ => measurePreserving_shiftConfig L β x)
    rw [← hp.lintegral_comp (hm x 0)]
    refine lintegral_congr fun ω => ?_
    have := hc 0 (-x) x ω
    rw [zero_add, neg_add_cancel] at this
    exact this
  simp_rw [key]
  exact ((Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun y => ∫⁻ ω, h 0 y ω
    ∂Measure.pi (fun _ : ι => percolationMeasure L β))).symm

/-- The root weight `1/|A_i|` on the points of `A_i`. -/
noncomputable def rw1 {n : ℕ} (i : Fin n) (x : Fin 6 → ℤ) (A : Fin n → Finset (Fin 6 → ℤ)) :
    ℝ≥0∞ :=
  open Classical in if x ∈ A i then ((A i).card : ℝ≥0∞)⁻¹ else 0

theorem tsum_rw1 {n : ℕ} (i : Fin n) (A : Fin n → Finset (Fin 6 → ℤ)) (hA : (A i).Nonempty) :
    ∑' x, rw1 i x A = 1 := by
  classical
  rw [tsum_eq_sum (s := A i) (fun x hx => by simp [rw1, hx])]
  have hc : ((A i).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hA.card_pos.ne'
  calc ∑ x ∈ A i, rw1 i x A = ∑ x ∈ A i, ((A i).card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by simp [rw1, hx]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hc (by simp)

theorem rw1_shA {n : ℕ} (i : Fin n) (x z : Fin 6 → ℤ) (A : Fin n → Finset (Fin 6 → ℤ)) :
    rw1 i (x + z) (shA z A) = rw1 i x A := by
  classical
  simp only [rw1, mem_shA, card_shA]

/-- Re-rooting of exposure sums: mass transport. -/
theorem exposureSum_reroot (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ i₁ : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hlaw : ∀ z ω A, law (shW z ω) (shA z A) ↔ law ω A)
    (hη : ∀ z ω A, η (shW z ω) (shA z A) = shW z (η ω A))
    (hF : ∀ z η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = F η A ℓ v)
    (hlawm : ∀ A, MeasurableSet {ω | law ω A})
    (hFm : ∀ A, Measurable fun ω => labelledWeight L g a F (η ω A) A)
    (hpos : ∀ i η' A, A i = ∅ → labelledWeight L g a F η' A = 0) :
    exposureSum L β g i₀ law η a F = exposureSum L β g i₁ law η a F := by
  classical
  let w : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞ :=
    fun ω A => if law ω A then labelledWeight L g a F (η ω A) A else 0
  have hw : ∀ A, Measurable fun ω => w ω A := fun A =>
    Measurable.ite (hlawm A) (hFm A) measurable_const
  have hwA : ∀ i ω A, w ω A ≠ 0 → (A i).Nonempty := by
    intro i ω A h0
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply h0
    simp only [w]
    rw [hpos i _ _ hne]
    simp
  have hroot : ∀ i, exposureSum L β g i law η a F =
      ∫⁻ ω, ∑' A, w ω A * rw1 i 0 A ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
    intro i
    unfold exposureSum
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    by_cases h1 : law ω A <;> by_cases h2 : (0 : Fin 6 → ℤ) ∈ A i <;>
      simp [w, rw1, h1, h2, div_eq_mul_inv]
  let h : (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Option (Fin g.n) → Bond → Bool) → ℝ≥0∞ :=
    fun x y ω => ∑' A, w ω A * (rw1 i₀ x A * rw1 i₁ y A)
  have hm : ∀ x y, Measurable (h x y) := fun x y =>
    Measurable.tsum fun A => (hw A).mul measurable_const
  have hwc : ∀ z ω A, w (shW z ω) (shA z A) = w ω A := by
    intro z ω A
    simp only [w, hlaw, hη, labelledWeight_shift L g a F z (hF z)]
  have hc : ∀ x y z ω, h (x + z) (y + z) (shW z ω) = h x y ω := by
    intro x y z ω
    simp only [h]
    rw [← (shAEquiv g.n z).tsum_eq]
    refine tsum_congr fun A => ?_
    show w (shW z ω) (shA z A) * (rw1 i₀ (x + z) (shA z A) * rw1 i₁ (y + z) (shA z A)) = _
    rw [hwc, rw1_shA, rw1_shA]
  have e0 : ∀ ω, ∑' y, h 0 y ω = ∑' A, w ω A * rw1 i₀ 0 A := by
    intro ω
    simp only [h]
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    by_cases h0 : w ω A = 0
    · simp [h0]
    · rw [tsum_rw1 i₁ A (hwA i₁ ω A h0)]
      simp
  have e1 : ∀ ω, ∑' x, h x 0 ω = ∑' A, w ω A * rw1 i₁ 0 A := by
    intro ω
    simp only [h]
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    have : ∀ x, w ω A * (rw1 i₀ x A * rw1 i₁ 0 A) = (w ω A * rw1 i₁ 0 A) * rw1 i₀ x A := by
      intro x; ring
    simp_rw [this, ENNReal.tsum_mul_left]
    by_cases h0 : w ω A = 0
    · simp [h0]
    · rw [tsum_rw1 i₀ A (hwA i₀ ω A h0)]
      simp
  rw [hroot i₀, hroot i₁]
  have := mass_transport (ι := Option (Fin g.n)) L β h hm hc
  simp_rw [e0, e1] at this
  exact this

end Auxiliary2976.AlternatingCycleLocalPathTestBound
end Z6
