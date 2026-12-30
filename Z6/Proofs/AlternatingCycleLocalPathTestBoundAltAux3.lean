module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux2

/-!
# Re-rooting of the local path test

The cycle exposure with a local path test `F` of the shift-invariant form of the statement is the
same at every root.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Z6
namespace Auxiliary2984.AlternatingCycleLocalPathTestBound

/-- Restriction of a configuration to the bonds inside `A`. -/
noncomputable def internalW (A : Finset (Fin 6 → ℤ)) (η : Bond → Bool) (e : Bond) : Bool :=
  open Classical in if ∀ x ∈ e.val, x ∈ A then η e else false

theorem internalW_shift (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (η : Bond → Bool) :
    internalW (A.image (· + z)) (shiftConfig z η) = shiftConfig z (internalW A η) := by
  classical
  funext e'
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e'
  rw [shiftConfig_apply_bondTranslate]
  have hiff : (∀ x ∈ (bondTranslate z e).val, x ∈ A.image (· + z)) ↔ ∀ x ∈ e.val, x ∈ A := by
    constructor
    · intro h x hx
      have := h (x + z) (by
        obtain ⟨e, he⟩ := e
        exact Sym2.mem_map.2 ⟨x, hx, rfl⟩)
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 this
      exact add_right_cancel hbx ▸ hb
    · intro h x hx
      obtain ⟨c, hc, rfl⟩ := Sym2.mem_map.1 hx
      exact Finset.mem_image_of_mem _ (h c hc)
  unfold internalW
  simp only [hiff, shiftConfig_apply_bondTranslate]

theorem measurable_internalW (A : Finset (Fin 6 → ℤ)) : Measurable (internalW A) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∀ x ∈ e.val, x ∈ A
  · have : (fun η : Bond → Bool => internalW A η e) = fun η => η e := by
      funext η
      rw [internalW]
      split_ifs
      rfl
    rw [this]
    exact measurable_pi_apply e
  · have : (fun η : Bond → Bool => internalW A η e) = fun _ => false := by
      funext η
      rw [internalW]
      split_ifs
      rfl
    rw [this]
    exact measurable_const

/-- Re-rooting for the cycle exposure of a local path test. -/
theorem local_test_reroot (L : ℕ) (β : ℝ≥0) (g p : ContactGraph)
    (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (i₀ i₁ : Fin g.n)
    (a : Fin g.n → ℕ) (embed : Fin p.n → Fin g.n) (edge : Fin p.m → Fin g.m)
    (F : ((i : {i : Fin p.n // p.odd i = true}) → Bond → Bool) →
      (Fin p.n → Finset (Fin 6 → ℤ)) → (Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (hshift : ∀ (z : Fin 6 → ℤ) η A ℓ, F η A ℓ =
      F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)))
    (hmeas : ∀ A ℓ, Measurable fun η => F η A ℓ) :
    exposureIe L β g i₀ a (fun η A ℓ _ =>
        F (fun i => internalW (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) =
      exposureIe L β g i₁ a (fun η A ℓ _ =>
        F (fun i => internalW (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) := by
  refine exposureIe_reroot L β g hinc i₀ i₁ a _ ?_ ?_
  · intro z η A ℓ v
    show F (fun i => internalW ((shA z A) (embed i)) ((shW z η) (embed i))) (shA z A ∘ embed)
        ((fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) ∘ edge) = _
    have h1 : (fun i : {i : Fin p.n // p.odd i = true} =>
        internalW ((shA z A) (embed i)) ((shW z η) (embed i))) =
        fun i : {i : Fin p.n // p.odd i = true} =>
          shiftConfig z (internalW (A (embed i)) (η (embed i))) := by
      funext i
      exact internalW_shift (A (embed i)) z (η (embed i))
    rw [h1]
    exact (hshift z _ _ _).symm
  · intro A ℓ v
    exact (hmeas _ _).comp (measurable_pi_iff.2 fun i =>
      (measurable_internalW _).comp (measurable_pi_apply _))

end Auxiliary2984.AlternatingCycleLocalPathTestBound
end Z6
