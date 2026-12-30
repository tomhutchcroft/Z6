module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Brackets

/-! # Conditioning on the seed cluster -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

@[expose] def pairsW (ω : Bond → Bool) (x u y v : Site) : Set Bond :=
  {e ∈ pivotalBonds ω x y | u ∈ cluster (Function.update ω e false) x ∧
    v ∈ cluster (Function.update ω e false) y}

/-- The mark-summed count of a general function of the bridge number. -/
@[expose] def hint (f : ℕ → ℝ≥0∞) (x y : Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' x' : Site, ∑' y' : Site, f (pairsW ω x x' y y').ncard

theorem hint_meas (f : ℕ → ℝ≥0∞) (x y : Site) : Measurable (hint f x y) := by
  have hc (a b : Site) : MeasurableSet {ω : Bond → Bool | b ∈ cluster ω a} :=
    Bridge.measurable_cluster a (measurableSet_mem b)
  refine Measurable.tsum fun x' => Measurable.tsum fun y' => ?_
  have hp : Measurable (fun ω => pairsW ω x x' y y') := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    have hm : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by fun_prop
    exact (((measurable_pi_apply e) (measurableSet_singleton true)).inter
      ((hc x y).inter ((hc x y).preimage hm).compl)).inter
        (((hc x x').preimage hm).inter ((hc y y').preimage hm))
  exact (measurable_of_countable f).comp (measurable_ncard.comp hp)

theorem pairs_off {U : Finset Site} {ω : Bond → Bool} (h : cluster ω 0 = (U : Set Site))
    {x y : Site} (hx : x ∉ U) (hy : y ∉ U) (a b : Site) :
    pairsW (closeAt U ω) x a y b = pairsW ω x a y b := by
  have he (e : Bond) (z : Site) (hz : z ∉ U) :
      cluster (Function.update (closeAt U ω) e false) z = cluster (Function.update ω e false) z := by
    rw [Auxiliary530.update_closeAt]
    refine Auxiliary530.cluster_closeAt_eq_of_disjoint fun b hb =>
      Auxiliary49.cluster_disjoint_of_root_cluster_eq ω U h hz (cluster_mono ?_ z hb)
    intro f
    by_cases hf : f = e
    · subst f; simp
    · simp [Function.update_of_ne hf]
  simp only [pairsW, Auxiliary530.pivotalBonds_closeAt ω U h hx y, he _ x hx, he _ y hy]

theorem hint_off {U : Finset Site} {ω : Bond → Bool} (h : cluster ω 0 = (U : Set Site))
    {x y : Site} (hx : x ∉ U) (hy : y ∉ U) (f : ℕ → ℝ≥0∞) :
    hint f x y (closeAt U ω) = hint f x y ω := by
  simp only [hint, pairs_off h hx hy]

/-- The inner kernel of the cluster average in the clock-pair form. -/
@[expose] def rowH (L : ℕ) (β : ℝ≥0) (f : ℕ → ℝ≥0∞) (U : Finset Site) : ℝ≥0∞ :=
  ∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      ∫⁻ cfg, hint f x.val y.val (closeAt U cfg) ∂percolationMeasure L β

/-- The same kernel without the conditioning, divided by the cluster size. -/
@[expose] def psiTerm (L : ℕ) (f : ℕ → ℝ≥0∞) (ω : Bond → Bool) (U : Finset Site) : ℝ≥0∞ :=
  (∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      hint f x.val y.val ω) / (U.card : ℝ≥0∞)

theorem term_eq (L : ℕ) (β : ℝ≥0) (f : ℕ → ℝ≥0∞) (U : Finset Site) :
    percolationMeasure L β {ω | cluster ω 0 = (U : Set Site)} *
        (rowH L β f U / (U.card : ℝ≥0∞)) =
      ∫⁻ ω, {ω | cluster ω 0 = (U : Set Site)}.indicator (fun ω => psiTerm L f ω U) ω
        ∂percolationMeasure L β := by
  have hS : MeasurableSet {ω : Bond → Bool | cluster ω 0 = (U : Set Site)} :=
    measurableSet_cluster_eq 0 _
  set S := {ω : Bond → Bool | cluster ω 0 = (U : Set Site)} with hSdef
  set μ := percolationMeasure L β
  let J (b c : Site) (x y : {x : Site // x ∉ U}) : ℝ≥0∞ :=
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c))
  have hind (x y : {x : Site // x ∉ U}) :
      ∫⁻ ω, S.indicator (hint f x.val y.val) ω ∂μ =
        (∫⁻ ω, hint f x.val y.val (closeAt U ω) ∂μ) * μ S := by
    rw [← Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β U 0
      (fun _ => cluster_conditioning_indep L β U 0) _ (hint_meas f x.val y.val)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one, hint_off hω x.2 y.2]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hmeas (b c : Site) (x y : {x : Site // x ∉ U}) :
      Measurable (S.indicator (hint f x.val y.val)) := (hint_meas f _ _).indicator hS
  have hR : ∫⁻ ω, S.indicator (fun ω => psiTerm L f ω U) ω ∂μ =
      (∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
        J b c x y * ∫⁻ ω, S.indicator (hint f x.val y.val) ω ∂μ) / (U.card : ℝ≥0∞) := by
    have h1 : ∀ ω, S.indicator (fun ω => psiTerm L f ω U) ω =
        (∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
          J b c x y * S.indicator (hint f x.val y.val) ω) * (U.card : ℝ≥0∞)⁻¹ := by
      intro ω
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, psiTerm, div_eq_mul_inv, J]
      · simp only [Set.indicator_of_notMem hω, psiTerm, mul_zero, tsum_zero,
          Finset.sum_const_zero, zero_mul]
    have hmG : Measurable (fun ω => ∑ b ∈ U, ∑ c ∈ U, ∑' x : {x : Site // x ∉ U},
        ∑' y : {y : Site // y ∉ U}, J b c x y * S.indicator (hint f x.val y.val) ω) :=
      Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
        Measurable.tsum fun x => Measurable.tsum fun y => measurable_const.mul (hmeas b c x y)
    rw [lintegral_congr h1, lintegral_mul_const _ hmG, div_eq_mul_inv]
    congr 1
    rw [lintegral_finsetSum _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [lintegral_finsetSum _ fun c _ => ?_]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [lintegral_tsum fun x => ?_]
        · refine tsum_congr fun x => ?_
          rw [lintegral_tsum fun y => ?_]
          · refine tsum_congr fun y => ?_
            exact lintegral_const_mul _ (hmeas b c x y)
          · exact (measurable_const.mul (hmeas b c x y)).aemeasurable
        · exact (Measurable.tsum fun y => measurable_const.mul (hmeas b c x y)).aemeasurable
      · exact Measurable.tsum fun x => Measurable.tsum fun y =>
          measurable_const.mul (hmeas b c x y)
    · exact Finset.measurable_sum _ fun c _ => Measurable.tsum fun x => Measurable.tsum fun y =>
        measurable_const.mul (hmeas b c x y)
  rw [hR, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  congr 1
  unfold rowH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [hind, mul_left_comm, mul_comm (∫⁻ ω, hint f x.val y.val (closeAt U ω) ∂μ) (μ S)]

theorem psiTerm_meas (L : ℕ) (f : ℕ → ℝ≥0∞) (U : Finset Site) :
    Measurable fun ω => psiTerm L f ω U := by
  unfold psiTerm
  simp only [div_eq_mul_inv]
  refine Measurable.mul_const ?_ _
  exact Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
    Measurable.tsum fun x => Measurable.tsum fun y => measurable_const.mul (hint_meas f _ _)

/-- Conditioning on the seed cluster: the cluster average of the kernel is the one-configuration
expectation. -/
theorem cond_avg {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : ℕ → ℝ≥0∞) :
    clusterAverage L β (finLift (rowH L β f)) =
      ∫⁻ ω, finLift (psiTerm L f ω) (cluster ω 0) ∂percolationMeasure L β := by
  have hm (A : Finset Site) : Measurable fun ω => finLift (psiTerm L f ω) (A : Set Site) := by
    simp only [finLift_coe]; exact psiTerm_meas L f A
  unfold clusterAverage
  rw [lintegral_comp_cluster_eq_tsum hb (fun S => finLift (rowH L β f) S / (S.encard : ℝ≥0∞)),
    lintegral_congr_ae (ae_eq_tsum_indicator_cluster hb fun ω S => finLift (psiTerm L f ω) S),
    lintegral_tsum fun A => ((hm A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun U => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, term_eq]
  refine lintegral_congr fun ω => ?_
  simp only [finLift_coe]

end
end SeedSwitch
end Auxiliary2986
end Z6
