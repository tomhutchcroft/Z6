module

public import Z6.External.ProductBernoulli
public import PercLib.Probability.RussoFinset
public import PercLib.Probability.RussoIntegral

/-!
# Russo's formula for product Bernoulli measures on `ι → Bool`

For an increasing event `A` depending only on the coordinates in a finite set `F`, with bond
probabilities `p b e = 1 - exp (-b * J e)` on `F`, the derivative in the intensity of
`P_b(A)` is `∑_(e ∈ F) J e * P_b(e is closed and pivotal for A)`. Transported from PercLib's
`event_intensity_real_hasDerivWithinAt_of_dependsOn` along `(ι → Bool) ≃ᵐ Set ι`.
-/

@[expose] public section

open MeasureTheory

namespace Z6

variable {ι : Type*}

/-- The event that coordinate `e` is pivotal for `A`: opening `e` puts the configuration in `A`
and closing it does not. It does not depend on the value of `ω e`. -/
def PivotalEvent [DecidableEq ι] (A : Set (ι → Bool)) (e : ι) : Set (ι → Bool) :=
  {ω | Function.update ω e true ∈ A ∧ Function.update ω e false ∉ A}

theorem mem_pivotalEvent_iff [DecidableEq ι] (A : Set (ι → Bool)) (e : ι) (ω : ι → Bool) :
    ω ∈ PivotalEvent A e ↔ Function.update ω e true ∈ A ∧ Function.update ω e false ∉ A :=
  Iff.rfl

theorem image_openSetEquiv_pivotalEvent [DecidableEq ι] (A : Set (ι → Bool)) (e : ι) :
    openSetEquiv ι '' PivotalEvent A e =
      {S | insert e S ∈ openSetEquiv ι '' A ∧ S \ {e} ∉ openSetEquiv ι '' A} := by
  ext S
  obtain ⟨x, rfl⟩ := (openSetEquiv ι).surjective S
  rw [(openSetEquiv ι).injective.mem_set_image]
  show _ ↔ insert e (openSetEquiv ι x) ∈ _ ∧ openSetEquiv ι x \ {e} ∉ _
  rw [← openSetEquiv_update_true, ← openSetEquiv_update_false, mem_image_openSetEquiv,
    mem_image_openSetEquiv]
  rfl

theorem image_openSetEquiv_closed_pivotalEvent [DecidableEq ι] (A : Set (ι → Bool)) (e : ι) :
    openSetEquiv ι '' (PivotalEvent A e ∩ {ω | ω e = false}) =
      {S | (insert e S ∈ openSetEquiv ι '' A ∧ S \ {e} ∉ openSetEquiv ι '' A) ∧ e ∉ S} := by
  ext S
  obtain ⟨x, rfl⟩ := (openSetEquiv ι).surjective S
  rw [(openSetEquiv ι).injective.mem_set_image]
  show _ ↔ (insert e (openSetEquiv ι x) ∈ _ ∧ openSetEquiv ι x \ {e} ∉ _) ∧
    e ∉ openSetEquiv ι x
  rw [← openSetEquiv_update_true, ← openSetEquiv_update_false, mem_image_openSetEquiv,
    mem_image_openSetEquiv, mem_openSetEquiv]
  simp only [Set.mem_inter_iff, PivotalEvent, Set.mem_ofPred_eq, Bool.not_eq_true]

/-- An event depending only on the coordinates in a finite set is measurable. -/
theorem measurableSet_of_dependsOn (F : Finset ι) {A : Set (ι → Bool)}
    (hdep : ∀ ω η : ι → Bool, (∀ i ∈ F, ω i = η i) → (ω ∈ A ↔ η ∈ A)) : MeasurableSet A := by
  classical
  have hm : Measurable (fun (ω : ι → Bool) (i : F) => ω i) := by fun_prop
  have : A = (fun (ω : ι → Bool) (i : F) => ω i) ⁻¹'
      ((fun (ω : ι → Bool) (i : F) => ω i) '' A) := by
    ext ω
    refine ⟨fun h => ⟨ω, h, rfl⟩, ?_⟩
    rintro ⟨η, hη, h⟩
    exact (hdep ω η fun i hi => (congrFun h ⟨i, hi⟩).symm).2 hη
  rw [this]
  exact hm (Set.to_countable _).measurableSet

theorem dependsOn_image_openSetEquiv (F : Finset ι) {A : Set (ι → Bool)}
    (hdep : ∀ ω η : ι → Bool, (∀ i ∈ F, ω i = η i) → (ω ∈ A ↔ η ∈ A)) (S : Set ι) :
    S ∈ openSetEquiv ι '' A ↔ S ∩ ↑F ∈ openSetEquiv ι '' A := by
  classical
  obtain ⟨x, rfl⟩ := (openSetEquiv ι).surjective S
  have : openSetEquiv ι x ∩ ↑F =
      openSetEquiv ι (fun i => decide (x i = true ∧ i ∈ F)) := by
    ext i
    rw [Set.mem_inter_iff, mem_openSetEquiv, mem_openSetEquiv]
    simp
  rw [this, mem_image_openSetEquiv, mem_image_openSetEquiv]
  exact hdep _ _ fun i hi => by simp [hi]

/-- **Russo's formula.** For an increasing event `A` depending only on the coordinates in the
finite set `F`, and intensities `J`, with `p b e = 1 - exp (-b * J e)` for `e ∈ F` and `b` in
the parameter set `s` (and at `β`), the derivative at `β` (within `s`) of `b ↦ P_b(A)` is the
rate-weighted expected number of pivotal coordinates:
`∑_(e ∈ F) J e * exp (-β * J e) * P_β(e is pivotal for A)`. -/
theorem bernoulliPi_russo_pivotal [DecidableEq ι] (J : ι → ℝ) (F : Finset ι) (β : ℝ)
    (p : ℝ → ι → unitInterval) (s : Set ℝ)
    (ht : ∀ e ∈ F, (p β e : ℝ) = 1 - Real.exp (-β * J e))
    (hs : ∀ b ∈ s, ∀ e ∈ F, (p b e : ℝ) = 1 - Real.exp (-b * J e))
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hdep : ∀ ω η : ι → Bool, (∀ i ∈ F, ω i = η i) → (ω ∈ A ↔ η ∈ A)) :
    HasDerivWithinAt (fun b => (bernoulliPi (p b)).real A)
      (∑ e ∈ F, (J e * Real.exp (-β * J e)) * (bernoulliPi (p β)).real (PivotalEvent A e))
      s β := by
  have h := PercLib.Probability.event_intensity_real_hasDerivWithinAt_of_dependsOn J F β p s ht hs
    (isUpperSet_image_openSetEquiv hA) (dependsOn_image_openSetEquiv F hdep)
  simp only [← image_openSetEquiv_pivotalEvent, ← bernoulliPi_real] at h
  exact h

/-- **Russo's formula, closed-pivotal form.** Same hypotheses as `bernoulliPi_russo_pivotal`: the
derivative is `∑_(e ∈ F) J e * P_β(e is closed and pivotal for A)`. -/
theorem bernoulliPi_russo [DecidableEq ι] (J : ι → ℝ) (F : Finset ι) (β : ℝ)
    (p : ℝ → ι → unitInterval) (s : Set ℝ)
    (ht : ∀ e ∈ F, (p β e : ℝ) = 1 - Real.exp (-β * J e))
    (hs : ∀ b ∈ s, ∀ e ∈ F, (p b e : ℝ) = 1 - Real.exp (-b * J e))
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hdep : ∀ ω η : ι → Bool, (∀ i ∈ F, ω i = η i) → (ω ∈ A ↔ η ∈ A)) :
    HasDerivWithinAt (fun b => (bernoulliPi (p b)).real A)
      (∑ e ∈ F, J e * (bernoulliPi (p β)).real (PivotalEvent A e ∩ {ω | ω e = false})) s β := by
  have h := bernoulliPi_russo_pivotal J F β p s ht hs hA hdep
  have hAm : MeasurableSet (openSetEquiv ι '' A) :=
    (openSetEquiv ι).image_eq_preimage_symm A ▸
      (openSetEquiv ι).symm.measurable (measurableSet_of_dependsOn F hdep)
  convert h using 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [bernoulliPi_real, image_openSetEquiv_closed_pivotalEvent,
    PercLib.Probability.prodBernoulli_real_closed_pivotal_of_measurableSet _ hAm e,
    ← image_openSetEquiv_pivotalEvent, ← bernoulliPi_real, ht e he]
  have : (1 : ℝ) - (1 - Real.exp (-β * J e)) = Real.exp (-β * J e) := by ring
  rw [this]
  ring

/-- The rate `J(y - x)` of the bond `⟨x, y⟩` in `Z6.percolationMeasure`. -/
noncomputable def bondRate (L : ℕ) (e : Bond) : ℝ :=
  Sym2.lift ⟨fun x y => interaction L (y - x), fun x y => by
    show interaction L (y - x) = interaction L (x - y)
    rw [← neg_sub y x]
    simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]⟩ e.1

theorem bondRate_eq (L : ℕ) (e : Bond) :
    bondRate L e = Sym2.lift ⟨fun x y => interaction L (y - x), fun x y => by
      show interaction L (y - x) = interaction L (x - y)
      rw [← neg_sub y x]
      simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]⟩ e.1 := rfl

theorem coe_percolationProfile (L : ℕ) (β : NNReal) (e : Bond) :
    (percolationProfile L β e : ℝ) = 1 - Real.exp (-(β : ℝ) * bondRate L e) := by
  rw [neg_mul]
  rfl

/-- Russo's formula for `Z6.percolationMeasure`: for an increasing event depending on the
finite bond set `F`, `β ↦ P_β(A)` is differentiable on `[0, ∞)` with derivative
`∑_(e ∈ F) J_e P_β(e closed and pivotal for A)`. -/
theorem percolationMeasure_russo (L : ℕ) (F : Finset Bond) {β : ℝ} (hβ : 0 ≤ β)
    {A : Set (Bond → Bool)} (hA : IsUpperSet A)
    (hdep : ∀ ω η : Bond → Bool, (∀ i ∈ F, ω i = η i) → (ω ∈ A ↔ η ∈ A)) :
    HasDerivWithinAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real A)
      (∑ e ∈ F, bondRate L e * (percolationMeasure L β.toNNReal).real
        (PivotalEvent A e ∩ {ω | ω e = false})) (Set.Ici 0) β := by
  classical
  simp only [percolationMeasure_eq_bernoulliPi]
  refine bernoulliPi_russo (bondRate L) F β (fun b => percolationProfile L b.toNNReal) (Set.Ici 0)
    (fun e _ => ?_) (fun b hb e _ => ?_) hA hdep
  · rw [coe_percolationProfile, Real.coe_toNNReal _ hβ]
  · rw [coe_percolationProfile, Real.coe_toNNReal _ (Set.mem_Ici.1 hb)]

end Z6
