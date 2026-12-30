module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks

/-! # Pair-forcing estimates for the variance deletion terms -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1046

private abbrev Site := Fin 6 → ℤ

private theorem attachRate_translate (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Finset Site) (z : Site) :
    attachRate L β m (A.image (· + z)) = attachRate L β m A := by
  have hm (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z)) (fun x => (not_congr (hm x)).symm)
  have h : attachMoment L β (A.image (· + z)) m = attachMoment L β A m := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) *
      offMoment L β (A.image (· + z)) m ((x : Site) + z) = _
    rw [Auxiliary227.attachWeight_image, Auxiliary227.offMoment_image]
  simp only [attachRate, h, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem mean_mem_Icc {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d : ℝ}
    (f : Set Site → ℝ) (hf : ∀ A, f A ∈ Set.Icc 0 d) :
    volumeBiasedReal L β f ∈ Set.Icc 0 d := by
  have hχ : 0 < chiReal L β := Auxiliary214.chiReal_pos' hβ
  have hmass : (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β) =
      chiReal L β := by
    rw [integral_toReal measurable_encard_cluster.aemeasurable
      ((ae_encard_cluster_ne_top hβ).mono fun _ h => h.lt_top), chiReal_coe]
    rfl
  constructor
  · exact div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg
      (hf (cluster ω 0)).1) hχ.le
  · unfold volumeBiasedReal
    apply (div_le_iff₀ hχ).2
    calc
      _ ≤ ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * d ∂percolationMeasure L β :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => mul_nonneg ENNReal.toReal_nonneg (hf (cluster ω 0)).1)
          ((Auxiliary49.integrable_root_card hβ).mul_const d)
          (ae_of_all _ fun ω => mul_le_mul_of_nonneg_left (hf (cluster ω 0)).2
            ENNReal.toReal_nonneg)
      _ = _ := by rw [integral_mul_const, hmass, mul_comm]

private theorem finLift_residual_norm {L : ℕ} {β : ℝ≥0}
    (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    finLift (fun F => ‖markResidual L β θ (F : Set Site)‖ₑ) A = ‖markResidual L β θ A‖ₑ := by
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    exact finLift_coe _ F
  · simp [finLift, hA, markResidual, contactOperator, fourierMark, Set.Infinite.encard_eq hA]

open scoped Pointwise in
private theorem residual_norm_translate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (A : Finset Site) (z : Site) :
    ‖markResidual L β θ (A.image (· + z) : Set Site)‖ₑ = ‖markResidual L β θ A‖ₑ := by
  have hshift : z +ᵥ (A : Set Site) = (· + z) '' (A : Set Site) := by
    change ((fun a : Site => z + a) '' (A : Set Site)) = _
    simp only [add_comm z]
  have hX := Auxiliary265.isCovariant_fourierMark θ A A.finite_toSet z
  rw [hshift] at hX
  simp only [Finset.coe_image, markResidual, Auxiliary417.contactOperator_fourierMark_cov hL hβ, hX]
  have hfactor (a r b u : ℂ) : u * a - r * (u * b) = u * (a - r * b) := by ring
  rw [hfactor, ← ofReal_norm, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul, ofReal_norm]

end Auxiliary1046

end Z6

end
