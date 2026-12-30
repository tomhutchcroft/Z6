module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments

/-!
# Scalar forcing in clock coordinates

The seed integral at zero frequency gives the two losses in the exact forcings. Rank one
identifies the two remaining losses with rank-two cycles. Concentration and the fixed-rank laws
then control the errors with a common exponent.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Classical Filter MeasureTheory UnitAddTorus Set

namespace Z6
namespace Auxiliary732

open TreeWitnesses (Site)

open Auxiliary635 in
private theorem boundaryDeficit12_eq_sum (L : ℕ) (β : ℝ≥0) (F : Finset Site) :
    boundaryDeficit L β F 1 2 = ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 2 b c := by
  classical
  unfold boundaryDeficit clockDeficit F18.contactSum
  let od : Site → Site → ℝ := fun x y => offDeficit L β F 1 2 x y
  change ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
    ∑ b ∈ F, ∑ c ∈ F, ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      interaction L (x.val - b) * interaction L (y.val - c) * od x.val y.val
  let t : Site → Site → Site → Site → ℝ := fun b c x y =>
    interaction L (x - b) * interaction L (y - c) * od x y
  have hpt : ∀ x y : {x : Site // x ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, t b c x.val y.val := by
    intro x y
    simp only [attachWeight, t]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hy : ∀ (b c : Site) (x : {x : Site // x ∉ F}),
      Summable fun y : {y : Site // y ∉ F} => t b c x.val y.val := by
    intro b c x
    refine summable_of_finite_site (interaction_support_finite L c) _ fun y hy => ?_
    by_contra h
    apply hy
    simp [t, show interaction L (y.val - c) = 0 by simpa using h]
  have hx : ∀ (b c : Site),
      Summable fun x : {x : Site // x ∉ F} => ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro b c
    refine summable_of_finite_site (interaction_support_finite L b) _ fun x hx => ?_
    by_contra h
    apply hx
    simp [t, show interaction L (x.val - b) = 0 by simpa using h]
  have hinner : ∀ x : {x : Site // x ∉ F},
      ∑' y : {y : Site // y ∉ F}, attachWeight L F x.val * attachWeight L F y.val *
          od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro x
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hy b c x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => hy b c x]
  simp_rw [hinner]
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hx b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => hx b c]

private theorem bd_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ (A : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l :=
  Auxiliary47.boundaryDeficit_nonneg_of_off L β (Auxiliary47.offDeficit_nonneg hβ)

private theorem ofReal_bd12 {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) :
    ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (clockDeficit L β F 1 2 b c) =
      ENNReal.ofReal (boundaryDeficit L β F 1 2) := by
  have hn (b c : Site) : 0 ≤ clockDeficit L β F 1 2 b c :=
    tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
      (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.offDeficit_nonneg hβ F _ _ (by simp) (by simp) _ _)
  rw [boundaryDeficit12_eq_sum, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => hn b c]
  exact Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_sum_of_nonneg fun c _ => hn b c).symm

private theorem muZH_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuZH L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal ((A.card : ℝ) * boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  unfold clockMuZH
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have he := Auxiliary671.seed_lintegral hβ (fun F N => (F, N))
    (fun F a c => ENNReal.ofReal (clockDeficit L β F 1 1 a c))
    (fun p : Finset Site × ℕ => (p.1.card : ℝ≥0∞)) (by simp)
  unfold clockSeedH
  rw [he]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext F
  simp only [Auxiliary671.seedValue, ← Finset.sum_mul, Auxiliary635.ofReal_boundaryDeficit hβ,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [mul_comm]

private theorem muK_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuK L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal (boundaryDeficit L β A 1 2) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  have he := Auxiliary671.seed_lintegral hβ (fun _ N => N)
    (fun F a c => ENNReal.ofReal (clockDeficit L β F 1 2 a c))
    (fun _ => 1) (by simp)
  simpa only [clockMuK, lintegral_one, Auxiliary671.seedValue, mul_one, ofReal_bd12 hβ] using he

/-- Sum the seed and exterior contributions before taking the real integral. -/
private theorem mass_M {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β))
    (hU : 0 < cycleUnitU L β 2 * zetaReal L β) :
    clockMTransform L β (0 : ℝ) =
      clusterAverageReal L β (finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) / (cycleUnitU L β 2 * zetaReal L β) := by
  let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
    boundaryDeficit L β A 1 2
  have hn (ω : Bond → Bool) : 0 ≤ f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    refine div_nonneg ?_ ENNReal.toReal_nonneg
    unfold f finLift
    split_ifs
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
        (bd_nonneg hβ _ 1 2 le_rfl (by decide))
    · exact le_rfl
  have he : clockMuZH L β univ + clockMuK L β univ =
      ENNReal.ofReal (clusterAverageReal L β f) := by
    rw [clusterAverageReal, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hn),
      muZH_mass hβ, muK_mass hβ, ← lintegral_add_left' (aemeasurable_comp_cluster' hβ _)]
    refine lintegral_congr fun ω => ?_
    have h0 := mem_cluster_self ω 0
    generalize cluster ω 0 = K at *
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      have hc : 0 < A.card := Finset.card_pos.mpr ⟨0, by simpa using h0⟩
      simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      rw [ENNReal.ofReal_div_of_pos (by simpa using hc),
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
          (bd_nonneg hβ _ 1 2 le_rfl (by decide)), ENNReal.add_div]
      simp
    · simp [finLift, hK]
  have ht : clockMTransform L β (0 : ℝ) = (clockM L β univ).toReal := by
    simp [clockMTransform, clockTest, Measure.real]
  rw [ht, clockM, clockK, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_add, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hU).le,
    ENNReal.toReal_ofReal (show 0 ≤ clusterAverageReal L β f from integral_nonneg hn),
    div_eq_inv_mul]

private theorem mass_H {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β))
    (hU : 0 < cycleUnitU L β 2) :
    clockHTransform L β (0 : ℝ) = lossQ L β / cycleUnitU L β 2 := by
  have ht : clockHTransform L β (0 : ℝ) = (clockH L β univ).toReal := by
    simp [clockHTransform, clockTest, Measure.real]
  rw [ht, clockH, smul_apply, smul_eq_mul, Auxiliary635.clockMuH_univ_eq_ofReal_lossQ hβ hint,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hU).le,
    ENNReal.toReal_ofReal (Auxiliary47.lossQ_nonneg_of_boundary L β (bd_nonneg hβ)), div_eq_inv_mul]

end Auxiliary732

end Z6
