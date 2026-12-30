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
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.SeparatedTripleContactInitialValue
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
namespace Auxiliary2458
namespace StoppedSpatialClockExactForcing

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

private theorem normalize {G χ lam ξ : ℝ} (hl : 0 < lam) (a p q : ℝ) :
    (4 * a - (p + 2 * q)) / (G ^ 2 * χ ^ 3 * ξ) =
      4 * a / (G ^ 2 * χ ^ 3 * ξ) - lam * p / (χ * (G * χ) ^ 2 * lam * ξ) -
        2 * lam * (q / (χ * (G * χ) ^ 2 * lam * ξ)) := by
  have he : χ * (G * χ) ^ 2 * lam * ξ = lam * (G ^ 2 * χ ^ 3 * ξ) := by ring
  rw [he, mul_div_mul_left _ _ hl.ne', mul_assoc 2, ← mul_div_assoc,
    mul_div_mul_left _ _ hl.ne']
  ring

end StoppedSpatialClockExactForcing
end Auxiliary2458

/-- The exact identities supply the raw forcing and integrability of the boundary deficit.
Concentration controls the centered term. Deficit positivity separates the losses, and the
definitions and model smoothness give log differentiability and positive units. -/
theorem stopped_spatial_clock_exact_forcing_of_inputs_v2
    (h_exact_forcing_identities : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2 =
        6 * secondBiasedVar L β (attachRate L β 1) +
          6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
          (3 * (lossP2 L β).toReal +
              6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      Integrable (fun ω => finLift (fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
              ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
      derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
        (4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) -
            ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_spatial_forcing_from_mark_concentration : ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
          let f := finLift (fun A =>
            ((attachMoment L β A 1).toReal - G * χ * A.card) *
              ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2)
          (∀ A : Finset Site, attachSecondMoment L β A < ⊤ ∧
            Summable (fun z => (attachMeasure L β A z).toReal • (latticeEuclid z - clusterCentre A))) ∧
          Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          |clusterAverageReal L β f / (G ^ 2 * χ ^ 3 * xiSqReal L β)| ≤ C * lam ^ (1 + c))
    (h_deficit_positivity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
      0 ≤ offDeficit L β U k l x y) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ), 0 ≤ vertexDeficit L β U x x' y y') ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
      Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
      offDeficit L β U 1 1 x y =
        ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
    (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
    (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
    ∑' z, lossPDisp L β z = lossP L β ∧
    Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
    0 ≤ lossQ L β)
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        let G := flowG L β
        let χ := chiReal L β
        let Γ (A : Finset Site) :=
          ((attachMoment L β A 1).toReal - G * χ * A.card) *
            ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2
        let Γterm := 4 * clusterAverageReal L β (finLift Γ) / (G ^ 2 * χ ^ 3 * xiSqReal L β)
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ 0 ≤ (lossPSpatial L β).toReal ∧
        (∀ A : Finset Site, attachMoment L β A 1 < ⊤ ∧ attachSecondMoment L β A < ⊤) ∧
        Integrable (fun cfg : Bond → Bool => finLift Γ (cluster cfg 0) / ((cluster cfg 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2) (clockLabelledMeasure L β) ∧
        F_S = Γterm - flowLambda L β * (lossPSpatial L β).toReal /
          (cycleUnitU L β 2 * xiSqReal L β) - 2 * flowLambda L β * clockSigma L β (0 : ℝ) ∧
        |Γterm| ≤ C * flowLambda L β ^ (1 + c) := by
  refine ⟨((1 / 250 : ℝ) / 8) / 32, by norm_num, ?_⟩
  intro M_B
  obtain ⟨τe₀, hτ, hconc⟩ := h_spatial_forcing_from_mark_concentration Cb CopAbs
    δ (max 2 M_B) c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe h0 hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₁, hconc⟩ := hconc τe h0 hle Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨4 * C, by positivity, max 1 L₁, le_max_left _ _, ?_⟩
  intro L hL T hSt hstop hvar β hβ hs ht s₂ F_S G χ Γ Γterm
  obtain ⟨hL1, hl₁⟩ := max_le_iff.mp hL
  have hβ₀ : 0 < β := NNReal.coe_pos.mp
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Auxiliary269.lambda_le_of_stopped hL1 hSt.1 hβ hs ht).1)
  obtain ⟨⟨_, hP, _, hbd, _⟩, _, hd, hd', hi, hR, heq⟩ :=
    h_exact_forcing_identities L hL1 β hβ₀ hβ
  obtain ⟨_, _, _, _, hn, hm, _⟩ := h_deficit_positivity L hL1 β hβ
  obtain ⟨hsp, hq, hsplit⟩ := Auxiliary2458.StoppedSpatialClockExactForcing.split_loss hP hm hn hR
  obtain ⟨hil, hsig⟩ := Auxiliary2458.StoppedSpatialClockExactForcing.sigma_zero hβ hbd hn hq
  obtain ⟨ha, _, hbound⟩ := hconc L hl₁ T hSt hvar β hβ hs ht
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL1 hβ
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 (NNReal.coe_pos.mpr hβ₀) hβ'
  have hdS : DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) :=
    (Auxiliary645.differentiableAt_flowS (NNReal.coe_pos.mpr hβ₀) hβ').log
      (flowS_pos hL1 (NNReal.coe_pos.mpr hβ₀) hβ').ne'
  have hu : 0 < cycleUnitU L β 2 := by unfold cycleUnitU; positivity
  have hs₂ : 0 < s₂ β := by
    simp only [s₂, Real.toNNReal_coe]
    exact ENNReal.toReal_pos (spatialSecondMoment_pos hL1 hβ₀).ne'
      (spatialSecondMoment_lt_top hβ).ne
  have hξ : 0 < xiSqReal L β := div_pos hs₂ hχ
  refine ⟨spatialSecondMoment_lt_top hβ, hs₂, hG, hχ, hd, hd', hdS.differentiableWithinAt,
    hlam, hu, hξ, hsp, ENNReal.toReal_nonneg,
    fun A => ⟨Auxiliary867.attachMoment_lt_top hβ A 1, (ha A).1⟩, hi, hil, ?_, ?_⟩
  · refine heq.trans ?_
    rw [hsplit, hsig]
    exact Auxiliary2458.StoppedSpatialClockExactForcing.normalize hlam _ _ _
  · unfold Γterm
    rw [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc 4 C]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end Z6
