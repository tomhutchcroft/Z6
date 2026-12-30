module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Common.PairBracket
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.ClockStoppedHMassBoundAux
/-!
# Exact forcing for the stopped spatial clock

Summing out the clock and contracting the two contacts identifies the labelled second moment with
the second moment of the displacement deficit.
-/

public section

open Filter MeasureTheory UnitAddTorus Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6
namespace Auxiliary750

variable {L : ℕ} {β : ℝ≥0}

private theorem swap {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a :=
  (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

private theorem contact_atom (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c u v : Site) :
    ENNReal.ofReal (F18.contactSum L F b c fun x y => vertexDeficit L β F x u y v) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b)) * ENNReal.ofReal (interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val u y.val v) := by
  let f (x y : {x : Site // x ∉ F}) :=
    interaction L (x.val - b) * interaction L (y.val - c) *
      vertexDeficit L β F x.val u y.val v
  have hJ (x y : {x : Site // x ∉ F}) :
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) :=
    mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hn (x y) : 0 ≤ f x y := mul_nonneg (hJ x y) (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  have hx : Summable fun x => ∑' y, f x y :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L b) _ fun x hx => by
      by_contra h
      exact hx (by simp [f, show interaction L (x.val - b) = 0 from not_ne_iff.mp h])
  have hy (x) : Summable (f x) :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L c) _ fun y hy => by
      by_contra h
      exact hy (by simp [f, show interaction L (y.val - c) = 0 from not_ne_iff.mp h])
  change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hx]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hy x)]
  refine tsum_congr fun y => ?_
  unfold f
  rw [ENNReal.ofReal_mul (hJ x y), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]

private theorem contact_pair (L : ℕ) (β : ℝ≥0) (F : Finset Site) (u v : Site) :
    (∑ b ∈ F, ∑ c ∈ F,
        ENNReal.ofReal (F18.contactSum L F b c fun x y => vertexDeficit L β F x u y v)) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {x : Site // x ∉ F},
        ENNReal.ofReal (attachWeight L F x.val) * ENNReal.ofReal (attachWeight L F y.val) *
          ENNReal.ofReal (vertexDeficit L β F x.val u y.val v) := by
  simp_rw [contact_atom, swap]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Bridge.interaction_nonneg L _), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem line_sum (f : Site → Site → ℝ) (z : Site)
    (h : Summable (fun p : Site × Site => f p.1 p.2)) :
    Summable (fun u => f u (u+z)) := by
  have hi : Function.Injective (fun u : Site => (u, u+z)) := fun _ _ h => congrArg Prod.fst h
  exact h.comp_injective hi

private theorem q_term (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z x y : Site) :
    ENNReal.ofReal (attachWeight L A x * attachWeight L A y *
      ∑' u, vertexDeficit L β A x u y (u+z)) =
      ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
      ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u+z)) := by
  have hu := line_sum (fun a b => vertexDeficit L β A x a y b) z
    (Auxiliary47.offDeficit_one_eq_tsum_vertex hb A x y).1
  rw [ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)),
    ENNReal.ofReal_mul (attachWeight_nonneg L A x),
    ENNReal.ofReal_tsum_of_nonneg (fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z)) hu]

private theorem q_section (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    ENNReal.ofReal (Auxiliary47.qDispAt L β A z) =
      ∑' x : {x : Site // x ∉ A}, ∑' y : {x : Site // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
        ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u+z)) := by
  let S := Auxiliary47.attachCandidatesOff L A
  let f (x y : {x : Site // x ∉ A}) := attachWeight L A x * attachWeight L A y *
    ∑' u, vertexDeficit L β A x u y (u+z)
  have hf (x y) : 0 ≤ f x y :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      (tsum_nonneg fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z))
  have h1 (x : {x : Site // x ∉ A}) : Summable (f x) := summable_of_ne_finset_zero
    (s := S) fun y hy => by simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A y hy]
  have h2 : Summable (fun x => ∑' y, f x y) := summable_of_ne_finset_zero
    (s := S) fun x hx => by simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A x hx]
  change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hf x)) h2]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hf x) (h1 x)]
  refine tsum_congr fun y => ?_
  exact q_term hb A z x y

/-- Group exterior label pairs by their difference after the contact sums. -/
private theorem exterior_test (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (f : Site → ℝ≥0∞) :
    (∑ b ∈ F, ∑ c ∈ F, ∫⁻ p, f (p.2 - p.1) ∂F18.exteriorLabels L β F b c) =
      ∑' z, f z * ENNReal.ofReal (Auxiliary47.qDispAt L β F z) := by
  simp only [F18.exteriorLabels, lintegral_sum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac]
  simp_rw [swap, ← Finset.sum_mul, contact_pair]
  rw [← Auxiliary47.displacementShear.tsum_eq, tsum_prod']
  refine tsum_congr fun z => ?_
  simp only [Auxiliary47.displacementShear, Equiv.coe_fn_mk, add_sub_cancel_left, q_section hβ,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => tsum_congr fun u => ?_
  ac_rfl

/-- The real displacement deficit is the sum over root clusters with the per-site weight. -/
private theorem loss_atoms (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β)) (z : Site) :
    ENNReal.ofReal (lossQDisp L β z) =
      ∑' F : Finset Site, rootBracket L β (fun _ => finLift fun K =>
        if K = F then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (Auxiliary47.qDispAt L β F z) := by
  have hi : Integrable (Auxiliary47.qSection L β z) (percolationMeasure L β) := by
    refine hint.mono' (Auxiliary47.qSection_aemeasurable hβ z).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Auxiliary47.qSection_nonneg L β z ω), Auxiliary47.qSection]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    unfold finLift
    split
    · exact Auxiliary47.qDispAt_le_boundary hβ _ _
    · exact le_rfl
  rw [Auxiliary47.lossQDisp_eq_average_qDispAt]
  change ENNReal.ofReal (∫ ω, Auxiliary47.qSection L β z ω ∂percolationMeasure L β) = _
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (Auxiliary47.qSection_nonneg L β z))]
  let g (K : Set Site) := finLift (fun F => ENNReal.ofReal (Auxiliary47.qDispAt L β F z) /
    (F.card : ℝ≥0∞)) K
  trans ∫⁻ ω, g (cluster ω 0) ∂percolationMeasure L β
  · refine lintegral_congr fun ω => ?_
    have h0 := mem_cluster_self ω 0
    unfold Auxiliary47.qSection g
    generalize cluster ω 0 = K at *
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      have hcard : 0 < A.card := Finset.card_pos.2 ⟨0, by simpa using h0⟩
      simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      rw [ENNReal.ofReal_div_of_pos (by simpa using hcard)]
      simp
    · simp [finLift, hK]
  rw [lintegral_comp_cluster_eq_tsum hβ g]
  refine tsum_congr fun F => ?_
  unfold g
  rw [Auxiliary635.rootBracket_seedInd hβ, finLift_coe, div_eq_mul_inv]
  ac_rfl

private abbrev Labels := (Finset Site × Finset Bond) × ℕ × Site × Site

/-- The displacement marginal of the labelled law, tested against any nonnegative function. -/
private theorem labelled_test (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β)) (f : Site → ℝ≥0∞) :
    (∫⁻ p : Labels, f (p.2.2.2 - p.2.2.1) ∂clockLabelledMeasure L β) =
      ∑' z, f z * ENNReal.ofReal (lossQDisp L β z) := by
  have hatom (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
      (∫⁻ p : Labels, f (p.2.2.2 - p.2.2.1)
        ∂((F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p))) =
        ∫⁻ p, f (p.2 - p.1) ∂F18.exteriorLabels L β F b c := by
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  trans ∑' F : Finset Site, rootBracket L β (fun _ => finLift fun K =>
    if K = F then (1 : ℝ≥0∞) else 0) * ∑' z, f z * ENNReal.ofReal (Auxiliary47.qDispAt L β F z)
  · unfold clockLabelledMeasure F18.seedClockSum
    simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      smul_eq_mul, hatom, ENNReal.tsum_mul_right]
    refine tsum_congr fun F => ?_
    rw [← exterior_test hβ, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, Auxiliary635.sum_seedClockMass hβ]
  simp only [loss_atoms hβ hint, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

private theorem sigma_zero (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β))
    (hn : ∀ z, 0 ≤ lossQDisp L β z)
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z)) :
    Integrable (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2)
      (clockLabelledMeasure L β) ∧
    clockSigma L β (0 : ℝ) =
      (∑' z, ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z) / (cycleUnitU L β 2 * xiSqReal L β) := by
  have he := labelled_test hβ hint (fun z => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2))
  have hq (z) := mul_nonneg (sq_nonneg ‖latticeEuclid z‖) (hn z)
  simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)] at he
  rw [← ENNReal.ofReal_tsum_of_nonneg hq hs] at he
  have hi : Integrable (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2)
      (clockLabelledMeasure L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  simp only [clockSigma, clockLabelledH, clockTest, zero_div, sub_zero, one_pow, mul_one,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hi.aestronglyMeasurable, he, ENNReal.toReal_ofReal (tsum_nonneg hq)]

/-- The full displacement second moment controls both nonnegative parts. -/
private theorem split_loss (hP : lossP L β < ⊤)
    (hm : ∑' z, lossPDisp L β z = lossP L β) (hn : ∀ z, 0 ≤ lossQDisp L β z)
    (hR : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z)) :
    lossPSpatial L β < ⊤ ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z) ∧
    (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) =
      (lossPSpatial L β).toReal + 2 * ∑' z, ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z := by
  let p (z : Site) := ‖latticeEuclid z‖ ^ 2 * (lossPDisp L β z).toReal
  let q (z : Site) := ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z
  have hp (z) : 0 ≤ p z := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hq (z) : 0 ≤ q z := mul_nonneg (sq_nonneg _) (hn z)
  have he (z) : ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z = p z + 2 * q z := by
    unfold lossRDisp p q
    ring
  have sp : Summable p := Summable.of_nonneg_of_le hp (fun z => by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (hq z))) hR
  have sq : Summable q := Summable.of_nonneg_of_le hq (fun z => by
    rw [he]
    linarith only [hp z, hq z]) hR
  have hatom : ∀ z, lossPDisp L β z ≠ ⊤ :=
    ne_top_of_tsum_ne_top (hm.trans_lt hP).ne
  have hsp : lossPSpatial L β = ENNReal.ofReal (∑' z, p z) := by
    rw [lossPSpatial, ENNReal.ofReal_tsum_of_nonneg hp sp]
    refine tsum_congr fun z => ?_
    unfold p
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hatom z)]
  refine ⟨by rw [hsp]; exact ENNReal.ofReal_lt_top, sq, ?_⟩
  rw [hsp, ENNReal.toReal_ofReal (tsum_nonneg hp), tsum_congr he,
    sp.tsum_add (sq.mul_left 2), tsum_mul_left]

end Auxiliary750

end Z6
