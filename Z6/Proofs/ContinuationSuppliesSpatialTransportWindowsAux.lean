module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Evolution.Generator
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.RootedLaw
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Spatial.MarkProfileAttachmentRepresentation
import Z6.Proofs.SigmaTransformEqRayleigh
import all Z6.Spatial.MarkProfileDerivativeBoundsAux

import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SpatialMassIdentities
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.VFlow

/-! # Spatial moments, profile bounds, and scalar error integration -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary1097

open Set
open Z6.TreeWitnesses (Site)
open scoped BigOperators ComplexConjugate Pointwise

private theorem pair_distance_jensen (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ)
    (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal ((((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) ≤
      ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n) *
        (((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))) := by
  classical
  by_cases hA : A = ∅
  · subst A
    simp [Nat.ne_of_gt hn]
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let w : ℝ := ((A.card : ℝ) ^ 2)⁻¹
  have hw : 0 ≤ w := by positivity
  have hweight : ∑ _ ∈ A ×ˢ A, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ hcard.ne')
  have hJ : (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n ≤
      w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n) := by
    have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (t := A ×ˢ A) (w := fun _ => w)
      (p := fun uv => ‖latticeEuclid (uv.1 - uv.2)‖ ^ 2)
      (fun _ _ => hw) hweight (fun uv _ => sq_nonneg ‖latticeEuclid (uv.1 - uv.2)‖)
    simpa only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_product, ← pow_mul] using h
  have hsum : ENNReal.ofReal (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n)) =
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun u _ => ENNReal.ofReal_sum_of_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _
  calc
    _ = ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) := by
        rw [mul_inv_rev, mul_assoc, mul_pow]
    _ ≤ ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((ξ ^ 2)⁻¹) ^ n),
          ENNReal.ofReal_mul hw, hsum]
        simp only [w, ENNReal.ofReal_inv_of_pos (pow_pos hcard _),
          ENNReal.ofReal_pow hcard.le, ENNReal.ofReal_natCast]

private theorem reroot_pairs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, a (u - v)) =
        (∑' x, a x * twoPoint L β x) / susceptibility L β := by
  classical
  let row (A : Set Site) (v : Site) := ∑' u : Site, A.indicator (fun z => a (z - v)) u
  let F : Set Site × Site → ℝ≥0∞ := fun q => (q.1.encard : ℝ≥0∞)⁻¹ * row q.1 q.2
  have hinv (A : Set Site) (v z : Site) : F ((· + z) '' A, v + z) = F (A, v) := by
    simp only [F, row, (add_left_injective z).encard_image]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    simp [Set.indicator_apply, add_sub_add_right_eq_sub]
  have hsum (A : Finset Site) : (∑' v : (A : Set Site), row A v) =
      ∑ u ∈ A, ∑ v ∈ A, a (u - v) := by
    refine (Finset.tsum_subtype A (row A)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold row
    rw [← tsum_subtype (A : Set Site) (fun u => a (u - v))]
    exact Finset.tsum_subtype A (fun u => a (u - v))
  calc
    _ = ∫⁻ q, F q ∂rootedLaw L β := by
      rw [lintegral_rootedLaw_eq_volumeBiased hβ]
      unfold volumeBiased
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Auxiliary853.ae_cluster_finset hβ] with ω hω
      obtain ⟨A, hA⟩ := hω
      rw [hA, finLift_coe]
      simp only [F, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, ← ENNReal.inv_pow, hsum]
    _ = _ := by
      rw [lintegral_rootedLaw_of_invariant hβ F hinv, ← Auxiliary853.lintegral_tsum_cluster]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      dsimp only [F, row]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul,
        tsum_subtype (cluster ω 0) a]
      simp only [sub_zero]

theorem shape_moment {L n : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ n)
    (hξ : 0 < corrLength L β) {C : ℝ}
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * normalizedTwoPoint L β z))
    (hC : twoPointMoment L β (2 * n) ≤ C * corrLength L β ^ (2 * n)) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ n)) ≤
      ENNReal.ofReal C := by
  classical
  let w (z : Site) := ‖latticeEuclid z‖ ^ (2 * n)
  let F (A : Finset Site) := ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (w (u - v))
  let c := ((corrLength L β ^ 2)⁻¹) ^ n
  have hc : 0 ≤ c := by positivity
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hsum : Summable (fun z => w z * (twoPoint L β z).toReal) := by
    simpa only [normalizedTwoPoint, ← mul_div_assoc, div_mul_cancel₀ _ hχ.ne'] using
      (hs.mul_right (chiReal L β))
  have hmean : volumeBiased L β (finLift F) = ENNReal.ofReal (twoPointMoment L β (2 * n)) := by
    rw [reroot_pairs hβ (fun z => ENNReal.ofReal (w z))]
    simp only [twoPointMoment, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
    rw [ENNReal.ofReal_div_of_pos hχ, Auxiliary214.ofReal_chiReal hβ,
      ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hsum]
    congr 1
    exact tsum_congr fun z => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (twoPoint_ne_top L β z)]
  calc
    _ ≤ volumeBiased L β (fun A => ENNReal.ofReal c * finLift F A) := by
      refine Auxiliary214.volumeBiased_mono _ _ fun A => ?_
      by_cases hA : A.Finite
      · rw [← hA.coe_toFinset, finLift_coe, finLift_coe]
        have hsq : corrLength L β ^ 2 = xiSqReal L β :=
          Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hξ))
        simpa only [shapeSpread, hsq, div_eq_inv_mul, F, w, c] using
          pair_distance_jensen n hn (corrLength L β) hA.toFinset
      · simp [finLift, hA]
    _ = ENNReal.ofReal (c * twoPointMoment L β (2 * n)) := by
      rw [Auxiliary214.volumeBiased_const_mul' L β _ ENNReal.ofReal_ne_top, hmean, ENNReal.ofReal_mul hc]
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      calc
        c * twoPointMoment L β (2 * n) ≤ c * (C * corrLength L β ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hC hc
        _ = C := by
          simp only [c, inv_pow, ← pow_mul]
          rw [← mul_assoc, mul_comm _ C, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hξ.ne'), mul_one]

open Auxiliary103

-- Direct intensity-variable integration of the provisional coupling inequality. The exact volume
-- equation gives the scalar coordinate derivative.
end Auxiliary1097

end Z6
