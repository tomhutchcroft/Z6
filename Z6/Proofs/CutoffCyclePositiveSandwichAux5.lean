module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4

/-!
# The tilt comparison of the odd-first exposure

For an internal test `F` bounded by one, the cutoff odd-first exposure `J[F]` lies between its
tilted version `J[F exp (-β 𝔅)]` and that plus the boundary error.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary164

theorem cutoffWeight_le_one (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : cutoffWeight L β g γ A ≤ 1 := by
  unfold cutoffWeight
  exact Finset.prod_le_one fun _ _ => by split_ifs <;> simp

theorem withCutoff_le_one (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (F : LabelledTest g a) (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1) :
    ∀ η A ℓ v, withCutoff L β g a γ F η A ℓ v ≤ 1 := fun η A ℓ v =>
  mul_le_one' (cutoffWeight_le_one L β g γ A) (hF η A ℓ v)

theorem withCutoff_internal (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (F : LabelledTest g a) (hF : Ex.Internal F) : Ex.Internal (withCutoff L β g a γ F) :=
  fun η η' A ℓ v he => congrArg (cutoffWeight L β g γ A * ·) (hF η η' A ℓ v he)

/-- The tilted cutoff odd-first exposure is at most the untilted one. -/
theorem jo_tilt_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) (F : LabelledTest g a)
    (hF1 : ∀ η A ℓ v, F η A ℓ v ≤ 1) :
    exposureJo L β g root a (fun η A ℓ v => withCutoff L β g a γ F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) ≤
    exposureJo L β g root a (withCutoff L β g a γ F) := by
  unfold exposureJo
  refine div_le_div_of_nonneg_right ?_ (exposureUnit_nonneg hβ g a)
  refine ENNReal.toReal_mono (jo_finite hβ g hg root a _ (withCutoff_le_one L β g a γ F hF1)).ne
    (exposure_mono L β g root _ _ a _ _ fun η A ℓ v => ?_)
  exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (tilt_le_one L β g A))

/-- The cutoff odd-first exposure is at most its tilted version plus the boundary error. -/
theorem jo_le_tilt_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) (F : LabelledTest g a)
    (hF1 : ∀ η A ℓ v, F η A ℓ v ≤ 1) (hFi : Ex.Internal F) :
    exposureJo L β g root a (withCutoff L β g a γ F) ≤
    exposureJo L β g root a (fun η A ℓ v => withCutoff L β g a γ F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) +
      boundaryError L β g root a γ := by
  have hH1 := withCutoff_le_one L β g a γ F hF1
  have hHi := withCutoff_internal L β g a γ F hFi
  have hu := exposureUnit_nonneg hβ g a
  have hsplit := jo_split L β g root a _ hHi
    (fun A => ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A)))
    (fun A => ENNReal.ofReal (1 - Real.exp (-(β : ℝ) * sharedBoundary L g A))) (fun A => by
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (sub_nonneg.mpr (tilt_le_one L β g A)),
        add_sub_cancel, ENNReal.ofReal_one])
  have hfin1 := jo_finite hβ g hg root a (fun η A ℓ v => withCutoff L β g a γ F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) (fun η A ℓ v =>
    mul_le_one' (hH1 η A ℓ v) (ENNReal.ofReal_le_one.mpr (tilt_le_one L β g A)))
  have hbd : ∀ η A ℓ v, withCutoff L β g a γ F η A ℓ v *
      ENNReal.ofReal (1 - Real.exp (-(β : ℝ) * sharedBoundary L g A)) ≤
      withCutoff L β g a γ (fun _ A _ _ =>
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))) η A ℓ v := by
    intro η A ℓ v
    simp only [withCutoff, neg_mul, mul_assoc]
    exact mul_le_mul_right (mul_le_of_le_one_left zero_le (hF1 η A ℓ v)) _
  have hfin2 := jo_finite hβ g hg root a (withCutoff L β g a γ (fun _ A _ _ =>
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))))
    (withCutoff_le_one L β g a γ _ fun η A ℓ v => ENNReal.ofReal_le_one.mpr (by
      have := Real.exp_nonneg (-((β : ℝ) * sharedBoundary L g A)); linarith))
  have hs := exposure_mono L β g root (joLaw g) (joEta g) a _ _ hbd
  have hs' : (exposureSum L β g root (joLaw g) (joEta g) a (fun η A ℓ v =>
      withCutoff L β g a γ F η A ℓ v *
        ENNReal.ofReal (1 - Real.exp (-(β : ℝ) * sharedBoundary L g A)))).toReal ≤
      (exposureSum L β g root (joLaw g) (joEta g) a (withCutoff L β g a γ (fun _ A _ _ =>
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))))).toReal :=
    ENNReal.toReal_mono hfin2.ne hs
  have hfin3 : exposureSum L β g root (joLaw g) (joEta g) a (fun η A ℓ v =>
      withCutoff L β g a γ F η A ℓ v *
        ENNReal.ofReal (1 - Real.exp (-(β : ℝ) * sharedBoundary L g A))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2.ne hs
  unfold exposureJo boundaryError
  change (exposureSum L β g root (joLaw g) (joEta g) a _).toReal / exposureUnit L β g a ≤
    (exposureSum L β g root (joLaw g) (joEta g) a _).toReal / exposureUnit L β g a +
    (exposureSum L β g root (joLaw g) (joEta g) a _).toReal / exposureUnit L β g a
  rw [hsplit, ENNReal.toReal_add hfin1.ne hfin3, add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hs' hu)

end Auxiliary164
end Z6
