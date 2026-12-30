module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FourierResidualEstimates
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import all Z6.Evolution.FourierAttachmentFixedSetDerivative

/-!
# Slope of the unnormalized Fourier residual variance

Ordered cluster pairs, mass transport and the merger expansion.
-/

public section

open MeasureTheory UnitAddTorus Filter Set ProbabilityTheory
open scoped NNReal ENNReal ComplexConjugate

namespace Z6.Auxiliary876
open Auxiliary875

private abbrev Shape := Finset Site
private abbrev Pair := Shape × Shape
private abbrev Ω := Bond → Bool

-- Each exterior cluster B receives its merger rate divided by the size of A.
private noncomputable def singleRow (L : ℕ) (A : Shape) : Kernel Ω Pair where
  toFun ω := (A.card : ℝ≥0∞)⁻¹ • Measure.sum fun B : Shape =>
    (clustersOff A ω).indicator (mergeRate L A) B • Measure.dirac (A,B)
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
    refine measurable_const.mul (Measurable.tsum fun B => Measurable.mul ?_ measurable_const)
    exact measurable_const.ite (off_event_meas A B) measurable_const

private noncomputable def rootShape (ω : Ω) := (Auxiliary45.finiteCluster 0 ω).getD ∅

private noncomputable def selectRow (k : Shape → Kernel Ω Pair) : Kernel Ω Pair where
  toFun ω := k (rootShape ω) ω
  measurable' := by
    have hm : Measurable (fun p : Ω × Shape => k p.2 p.1) :=
      measurable_from_prod_countable_left fun A => (k A).measurable
    have hs := (measurable_of_countable (fun o : Option Shape => o.getD ∅)).comp
      (Auxiliary45.measurable_finiteCluster 0)
    exact hm.comp (measurable_id.prodMk hs)

private noncomputable def pairs (L : ℕ) (b : ℝ≥0) : Measure Pair :=
  selectRow (singleRow L) ∘ₘ percolationMeasure L b

private theorem linRow (L : ℕ) (A : Shape) (ω : Ω) (f : Pair → ℝ≥0∞) :
    (∫⁻ p, f p ∂singleRow L A ω) =
      (∑' B : clustersOff A ω, mergeRate L A B * finLift (fun C => f (A,C)) B) / A.card := by
  classical
  rw [off_finite_sum A ω (fun B => mergeRate L A B * finLift (fun C => f (A,C)) B)
    (by intro B h; simp [finLift, h]), div_eq_mul_inv, mul_comm]
  simp only [singleRow, Kernel.coe_mk, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure,
    lintegral_dirac]
  congr 1
  apply tsum_congr
  intro B
  by_cases h : (B : Set Site) ∈ clustersOff A ω <;> simp [h, finLift_coe]

private theorem intRow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℕ) (A : Shape) (ω : Ω) (f : Pair → E) :
    (∫ p, f p ∂singleRow L A ω) = (A.card : ℝ)⁻¹ •
      ∑' B : clustersOff A ω, (mergeRate L A B).toReal • finLift (fun C => f (A,C)) B := by
  classical
  have hc (B : Shape) : (clustersOff A ω).indicator (mergeRate L A) B ≠ ⊤ :=
    ((indicator_le_self' (fun _ _ => zero_le) _).trans_lt
      (Auxiliary57.mergeRate_lt_top L A B)).ne
  rw [off_finite_sum A ω (fun B => (mergeRate L A B).toReal • finLift (fun C => f (A,C)) B)
    (by intro B h; simp [finLift, h])]
  simp only [singleRow, Kernel.coe_mk, integral_smul_measure, integral_sum_dirac hc,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  apply tsum_congr
  intro B
  by_cases h : (B : Set Site) ∈ clustersOff A ω <;> simp [h, finLift_coe]

private theorem linComp (k : Kernel Ω Pair) (μ : Measure Ω) (f : Pair → ℝ≥0∞) :
    (∫⁻ p, f p ∂k ∘ₘ μ) = ∫⁻ ω, ∫⁻ p, f p ∂k ω ∂μ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ (measurable_of_countable f)]
  rfl

private theorem intComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Kernel Ω Pair} {μ : Measure Ω} {f : Pair → E} (hi : Integrable f (k ∘ₘ μ)) :
    (∫ p, f p ∂k ∘ₘ μ) = ∫ ω, ∫ p, f p ∂k ω ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

private theorem root_eq {ω : Ω} {A : Shape} (h : cluster ω 0 = (A : Set Site)) :
    rootShape ω = A := by simp [rootShape, Auxiliary45.finiteCluster, h]

private noncomputable abbrev liftPair (f : Pair → ℝ≥0∞) (A B : Set Site) :=
  finLift (fun U => finLift (fun V => f (U,V)) B) A

variable {L : ℕ} {b : ℝ≥0}

private theorem pair_root (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Pair → ℝ≥0∞) :
    (∫⁻ p, f p ∂pairs L b) = rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B * liftPair f A B) := by
  rw [pairs, linComp, rootBracket]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  obtain ⟨A,hA⟩ := (hw 0).exists_finset_coe
  change (∫⁻ p, f p ∂singleRow L (rootShape ω) ω) = _
  rw [root_eq hA.symm, linRow, ← hA]
  simp only [liftPair, finLift_coe,
    encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A hA.symm]
  rfl

private theorem pairs_good (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ p ∂pairs L b, p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by
  classical
  apply Measure.ae_comp_of_ae_ae (Set.to_countable _).measurableSet
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  obtain ⟨A,hA⟩ := (hw 0).exists_finset_coe
  change ∀ᵐ p ∂singleRow L (rootShape ω) ω, _
  rw [root_eq hA.symm, singleRow, Kernel.coe_mk]
  apply Measure.ae_smul_measure
  rw [Measure.ae_sum_iff]
  intro B
  by_cases h : (B : Set Site) ∈ clustersOff A ω
  · apply Measure.ae_smul_measure
    rw [ae_dirac_iff (Set.to_countable _).measurableSet]
    refine ⟨⟨0, (show (0 : Site) ∈ (A : Set Site) by rw [hA]; exact mem_cluster_self ..)⟩, ?_,
      Finset.disjoint_coe.mp (Auxiliary57.clustersOff_disjoint_seed A ω h).symm⟩
    obtain ⟨x,_,hx⟩ := h
    exact ⟨x, (show x ∈ (B : Set Site) by rw [hx]; exact mem_cluster_self ..)⟩
  · simp [h]

-- Conditioning on the root shape lets us sample the exterior in a fresh configuration.
private theorem pairs_independent (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    let μ := percolationMeasure L b
    pairs L b = selectRow (fun A => Kernel.const Ω (singleRow L A ∘ₘ μ)) ∘ₘ μ := by
  classical
  intro μ
  apply Measure.ext_of_lintegral
  intro f _
  let P := fun A B => mergeRate L A B * liftPair f A B / (A.encard : ℝ≥0∞)
  have hm (A : Shape) : Measurable fun ω => ∑' B : clustersOff A ω, P A B := by
    apply measurable_off_sum
    intro B hi
    simp [P, liftPair, finLift, hi]
  rw [pair_root hb, linComp, rootBracket]
  simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine (exterior_condition hb P hm).trans ?_
  refine Eq.trans ?_ (lintegral_comp_cluster_eq_tsum hb (fun K => ∫⁻ p, f p ∂
    (singleRow L ((if h : K.Finite then some h.toFinset else none).getD ∅) ∘ₘ μ))).symm
  refine tsum_congr fun A => ?_
  simp only [dite_eq_left (Finset.finite_toSet A), Option.getD_some, Finset.finite_toSet_toFinset, linComp]
  congr 1
  apply lintegral_congr
  intro ω
  simp only [P, liftPair, finLift_coe, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    linRow, div_eq_mul_inv, ENNReal.tsum_mul_right]

private def Invariant {E : Type*} (f : Pair → E) :=
  ∀ A B z, f (shiftShape A z, shiftShape B z) = f (A,B)

private theorem lift_shift (f : Pair → ℝ≥0∞) (hf : Invariant f) (A B : Set Site) (z : Site) :
    liftPair f ((· + z) '' A) ((· + z) '' B) = liftPair f A B := by
  have he (C : Shape) : (· + z) '' (C : Set Site) = (shiftShape C z : Set Site) := by
    simp [shiftShape]
  by_cases hA : A.Finite
  · obtain ⟨C,rfl⟩ := hA.exists_finset_coe
    simp only [he, liftPair, finLift_coe]
    by_cases hB : B.Finite
    · obtain ⟨D,rfl⟩ := hB.exists_finset_coe
      rw [he, finLift_coe, finLift_coe, hf]
    · simp only [finLift, Set.finite_image_iff (add_left_injective z).injOn, hB, dite_false]
  · simp only [liftPair, finLift, Set.finite_image_iff (add_left_injective z).injOn, hA, dite_false]

private theorem lin_swap (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Pair → ℝ≥0∞)
    (hf : Invariant f) :
    (∫⁻ p, f p ∂pairs L b) = ∫⁻ p, f p.swap ∂pairs L b := by
  -- Divide by both sizes so summing over vertices restores just the opposite size.
  let H (A B : Set Site) := mergeRate L A B * liftPair f A B /
    (A.encard : ℝ≥0∞) / (B.encard : ℝ≥0∞)
  have hi z A B : H ((· + z) '' A) ((· + z) '' B) = H A B := by
    simp only [H, Auxiliary45.mergeRate_shift, lift_shift f hf, (add_left_injective z).encard_image]
  have ht := Auxiliary45.pair_mass_transport H hi (fun x y =>
    Auxiliary45.measurable_pair_of_zero_infinite (fun A B => if A = B then 0 else H A B)
      (by intro A B h; simp [H, liftPair, finLift, h])
      (by intro A B h; by_cases ha : A.Finite <;> simp [H, liftPair, finLift, h, ha]) x y) L b
  rw [pair_root hb, pair_root hb, rootBracket, rootBracket]
  refine Eq.trans ?_ (ht.trans ?_)
  all_goals
    apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun B => ?_
    obtain ⟨x,hx⟩ := B.2.1
    have hn : (B.1.encard : ℝ≥0∞) ≠ 0 := by
      rw [← hx]
      simpa using (show (cluster ω x).Nonempty from ⟨x, mem_cluster_self ..⟩).ne_empty
    have ht' : (B.1.encard : ℝ≥0∞) ≠ ⊤ := by
      rw [← hx]; exact_mod_cast Set.encard_ne_top_iff.mpr (hw x)
    dsimp only [H]
  · rw [ENNReal.mul_div_cancel hn ht', div_eq_mul_inv]
  · rw [ENNReal.div_right_comm, ENNReal.mul_div_cancel hn ht', div_eq_mul_inv, Auxiliary45.mergeRate_symm]
    rw [← hx]
    simp [liftPair, finLift, hw]

private theorem int_swap (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Pair → ℝ)
    (hf : Invariant f) (hi : Integrable f (pairs L b)) :
    Integrable (fun p => f p.swap) (pairs L b) ∧
      (∫ p, f p ∂pairs L b) = ∫ p, f p.swap ∂pairs L b := by
  have he (g : ℝ → ℝ≥0∞) : (∫⁻ p, g (f p) ∂pairs L b) = ∫⁻ p, g (f p.swap) ∂pairs L b :=
    lin_swap hb (fun p => g (f p)) (fun A B z => congrArg g (hf A B z))
  have hj : Integrable (fun p => f p.swap) (pairs L b) :=
    ⟨(measurable_of_countable _).aestronglyMeasurable, (he (‖·‖ₑ)).symm.trans_lt hi.2⟩
  refine ⟨hj, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj, he ENNReal.ofReal,
    he (fun x => ENNReal.ofReal (-x))]

private noncomputable def pairing (n : Shape → ℂ) (g : Shape → Shape → ℂ) (p : Pair) :=
  conj (n p.1) * g p.1 p.2

private theorem pairing_integral (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (g : Shape → Shape → ℂ) (hi : Integrable (pairing n g) (pairs L b)) :
    (∫ p, pairing n g p ∂pairs L b) =
      rootBracketComplex L b (fun _ A =>
        conj (finLift n A) * finLift (fun U => exterior L b U (g U)) A) := by
  rw [pairs_independent hb] at hi ⊢
  rw [intComp hi, rootBracketComplex]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb, Measure.ae_integrable_of_integrable_comp hi]
    with ω hw hiω
  obtain ⟨A,hA⟩ := (hw 0).exists_finset_coe
  change Integrable _ (singleRow L (rootShape ω) ∘ₘ percolationMeasure L b) at hiω
  change (∫ p, pairing n g p ∂singleRow L (rootShape ω) ∘ₘ percolationMeasure L b) = _
  rw [intComp hiω, root_eq hA.symm, ← hA, finLift_coe, finLift_coe, encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, div_eq_mul_inv, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with η
  rw [intRow, Complex.real_smul, Complex.ofReal_inv, mul_comm, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro B
  rw [Complex.real_smul, mul_left_comm]
  by_cases hf : B.1.Finite <;> simp [finLift, hf, pairing]

private noncomputable def delta (n : Shape → ℂ) (p : Pair) :=
  (p.1.card : ℝ) * (‖n (p.1 ∪ p.2)‖ ^ 2 / (p.1 ∪ p.2).card - ‖n p.1‖ ^ 2 / p.1.card)

private theorem opening_pair (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (hi : Integrable (delta n) (pairs L b)) :
    openingIntegral L b (finLift fun A => ‖n A‖ ^ 2 / A.card) =
      ∫ p, delta n p ∂pairs L b := by
  let R := fun ω => ∫ p, delta n p ∂selectRow (singleRow L) ω
  rw [opening_integral_rows hb, pairs, intComp hi]
  have hm : MeasurePreserving Bridge.toBondConfig _ (percolationMeasure L b) :=
    ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  have hR : Measurable R := (measurable_of_countable (delta n)).stronglyMeasurable.integral_kernel.measurable
  refine Eq.trans ?_ (show (∫ v, R (Bridge.toBondConfig v) ∂_) =
      ∫ ω, R ω ∂percolationMeasure L b from by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hR.aestronglyMeasurable])
  apply integral_congr_ae
  filter_upwards [hm.quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite hb)] with v hv
  let ω := Bridge.toBondConfig v
  obtain ⟨A,hA⟩ := (hv 0).exists_finset_coe
  have ha : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show A.Nonempty from
      ⟨0, (show (0 : Site) ∈ (A : Set Site) by rw [hA]; exact mem_cluster_self ..)⟩)).ne'
  rw [← Bridge.cluster_toBondConfig, ← hA, finLift_coe]
  change _ = ∫ p, delta n p ∂singleRow L (rootShape ω) ω
  rw [root_eq hA.symm, intRow, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun B => ?_
  rcases B with ⟨B,hB⟩
  rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A hA.symm] at hB
  obtain ⟨x,hx⟩ := hB.1
  have hf : B.Finite := hx ▸ hv x
  dsimp only
  obtain ⟨D,hD⟩ := hf.exists_finset_coe
  rw [← hD, ← Finset.coe_union, finLift_coe, finLift_coe, finLift_coe, smul_eq_mul]
  dsimp only [delta]
  rw [mul_left_comm, inv_mul_cancel_left₀ ha]

private theorem pair_int {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Pair → E) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ A B : Shape, A.Nonempty → B.Nonempty →
      ‖f (A,B)‖ₑ ≤ c * (A.card : ℝ≥0∞)^2 * (B.card : ℝ≥0∞)^2) :
    Integrable f (pairs L b) := by
  refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, pair_root hb]
  exact pair_bracket_finite hL hb (fun A B => ‖f (A,B)‖ₑ) 2 c hc h

private theorem square_int (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Pair → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ A B : Shape, A.Nonempty → B.Nonempty →
      ‖f (A,B)‖ₑ ≤ c * A.card * B.card) :
    Integrable (fun p => ‖f p‖^2) (pairs L b) := by
  apply pair_int hL hb _ (c^2) (by finiteness)
  intro A B ha hb
  simpa only [sq, eNorm_mul, eNorm_norm, mul_mul_mul_comm, mul_pow] using
    pow_le_pow_left' (h A B ha hb) 2

private theorem delta_int (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hn : ∀ A, ‖n A‖ₑ ≤ c * A.card) :
    Integrable (delta n) (pairs L b) := by
  have hi := square_int hL hb (fun p => n p.1) c hc (fun A B _ hB =>
    (hn A).trans (le_mul_of_one_le_right' (card_ge_one hB)))
  have hj := square_int hL hb (fun p => n (p.1 ∪ p.2)) (c+c) (by finiteness) (by
    intro A B hA hB
    calc
      _ ≤ c * ((A.card : ℝ≥0∞) + B.card) := (hn _).trans (mul_le_mul_right
        (by exact_mod_cast Finset.card_union_le A B) _)
      _ ≤ c * A.card * B.card + c * B.card * A.card := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_right' (card_ge_one hB))
          (le_mul_of_one_le_right' (card_ge_one hA))
      _ = _ := by ring)
  let r := fun p : Pair => (p.1.card : ℝ) / (p.1 ∪ p.2).card
  have hr : ∀ᵐ p ∂pairs L b, ‖r p‖ ≤ 1 := by
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r p by unfold r; positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.subset_union_left) (by positivity)
  apply ((hj.bdd_mul (measurable_of_countable r).aestronglyMeasurable hr).sub hi).congr
  filter_upwards [pairs_good hb] with p hp
  have ha : (p.1.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp.1).ne'
  simp only [Pi.sub_apply, delta, r, mul_sub, mul_div_cancel₀ _ ha]
  ring

private theorem pairing_int (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (g : Shape → Shape → ℂ)
    (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (hn : ∀ A, ‖n A‖ₑ ≤ c * A.card)
    (hg : ∀ A B, A.Nonempty → B.Nonempty → ‖g A B‖ₑ ≤ d * A.card * B.card) :
    Integrable (pairing n g) (pairs L b) := by
  apply pair_int hL hb _ (c*d) (by finiteness)
  intro A B ha hb
  simp only [pairing, eNorm_mul, RCLike.eNorm_conj]
  refine (mul_le_mul' ((hn A).trans (le_mul_of_one_le_right' (card_ge_one hb)))
    (hg A B ha hb)).trans ?_
  exact le_of_eq (by ring)

-- Subtract the predicted contribution of an ordered pair to the opening integral.
-- The remainder is translation invariant and antisymmetric on disjoint pairs.
private noncomputable def remainder (n : Shape → ℂ) (D : Shape → Shape → ℂ) (p : Pair) :=
  delta n p - (pairing n (fun _ B => n B) p).re + 2 * (pairing n D p).re -
    ‖D p.1 p.2‖^2 / 2

private theorem remainder_inv (θ : UnitAddTorus (Fin 6)) (n : Shape → ℂ) (D : Shape → Shape → ℂ)
    (hn : ∀ A z, n (shiftShape A z) = mFourier z θ * n A)
    (hd : ∀ A B z, D (shiftShape A z) (shiftShape B z) = mFourier z θ * D A B) :
    Invariant (remainder n D) := by
  intro A B z
  have hu : shiftShape A z ∪ shiftShape B z = shiftShape (A ∪ B) z := (Finset.map_union A B).symm
  have hq (C : Shape) : (shiftShape C z).card = C.card := Finset.card_map _
  have hm : conj (mFourier z θ) * mFourier z θ = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  have hp (v w : ℂ) : conj (mFourier z θ * v) * (mFourier z θ * w) = conj v * w := by
    rw [map_mul, mul_mul_mul_comm, hm, one_mul]
  have hs (v : ℂ) : ‖mFourier z θ * v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, ← Complex.ofReal_inj,
      Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, hp]
  simp only [remainder, delta, pairing, hu, hq, hn, hd, hp, hs]

private theorem remainder_neg (n : Shape → ℂ) (D : Shape → Shape → ℂ) (A B : Shape)
    (ha : A.Nonempty) (hb : B.Nonempty) (h : Disjoint A B) (hs : D B A = D A B)
    (hm : n (A ∪ B) = n A + n B - D A B) :
    remainder n D (B,A) = -remainder n D (A,B) := by
  have ha' : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  have hb' : (B.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hb).ne'
  have hu : ((A ∪ B).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (ha.mono Finset.subset_union_left)).ne'
  have he : delta n (A,B) + delta n (B,A) =
      ‖n A + n B - D A B‖^2 - ‖n A‖^2 - ‖n B‖^2 := by
    simp only [delta, Finset.union_comm B A, hm, mul_sub, mul_div_cancel₀ _ ha', mul_div_cancel₀ _ hb']
    rw [sub_add_sub_comm, ← add_mul, ← Nat.cast_add, ← Finset.card_union_of_disjoint h,
      mul_div_cancel₀ _ hu]
    ring
  rw [merger_square] at he
  have hs' : (conj (n B) * n A).re = (conj (n A) * n B).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [remainder, pairing, hs, hs']
  linarith

private theorem sym_opening (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (D : Shape → Shape → ℂ) (hv : Invariant (remainder n D))
    (hs : ∀ A B, D B A = D A B)
    (hm : ∀ A B, Disjoint A B → n (A ∪ B) = n A + n B - D A B)
    (hi : Integrable (delta n) (pairs L b))
    (hj : Integrable (pairing n (fun _ B => n B)) (pairs L b))
    (hk : Integrable (pairing n D) (pairs L b))
    (hy : Integrable (fun p : Pair => ‖D p.1 p.2‖ ^ 2) (pairs L b)) :
    openingIntegral L b (finLift fun A => ‖n A‖ ^ 2 / A.card) =
      (∫ p, pairing n (fun _ B => n B) p ∂pairs L b).re -
        2 * (∫ p, pairing n D p ∂pairs L b).re +
        (∫⁻ p, ‖D p.1 p.2‖ₑ ^ 2 ∂pairs L b).toReal / 2 := by
  have hr : Integrable (remainder n D) (pairs L b) :=
    ((hi.sub hj.re).add (hk.re.const_mul 2)).sub (hy.div_const 2)
  have hzero := (int_swap hb _ hv hr).2
  have he : (fun p => remainder n D p.swap) =ᵐ[pairs L b] fun p => -remainder n D p := by
    filter_upwards [pairs_good hb] with p hp
    exact remainder_neg n D _ _ hp.1 hp.2.1 hp.2.2 (hs _ _) (hm _ _ hp.2.2)
  rw [integral_congr_ae he, integral_neg] at hzero
  have hy' := integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun p : Pair => sq_nonneg ‖D p.1 p.2‖)) hy.aestronglyMeasurable
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hy'
  rw [opening_pair hb n hi, ← hy']
  unfold remainder at hzero
  erw [integral_sub ((hi.sub' hj.re).fun_add (hk.re.const_mul 2)) (hy.div_const 2),
    integral_add (hi.sub' hj.re) (hk.re.const_mul 2), integral_sub hi hj.re, integral_const_mul,
    integral_div, integral_re hj, integral_re hk] at hzero
  simp only [RCLike.re_to_complex] at hzero
  linarith

-- The neighbor residual less the reverse loss is the projected mark on the
-- neighbor after deleting the seed. Its exterior average uses the identity TF = s.
private theorem exterior_gain (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (α : ℂ) (A : Shape) :
    let F := fun B : Shape => ∑ x ∈ B, mFourier x θ
    let s := fun B => attachment L θ b B B
    let G := fun B => attachment L θ b B (B ∪ A) - α * F B
    exterior L b A G = attachmentSlope L θ b A - α * s A := by
  intro F s G
  let u := fun B => attachment L θ b B (B ∪ A)
  let v := fun B => s B - u B
  obtain ⟨ht,hi,hj,_⟩ := Auxiliary78.final_operator hL hb θ A
  have he : exterior L b A u = attachmentSlope L θ b A := by
    have ha := exterior_affine L b A s v (-1) (by
      filter_upwards [ht] with ω h
      exact ⟨h s (Set.mem_insert ..), h v (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) hi hj
    rw [show (fun B => s B + -1 * v B) = u by funext B; unfold v; ring, neg_one_mul] at ha
    exact ha
  have hu := exterior_row_bound hL hb A u (susceptibility L b) (susceptibility_lt_top hb).ne
    (fun B hB => (attachment_bound hL b θ B (B ∪ A)).trans (by
      rw [mul_comm]
      exact mul_le_mul_right (le_self_pow₀ (card_ge_one hB) (by decide)) _))
  have hf := exterior_row_bound hL hb A F 1 (by simp) (fun B hB => by
    rw [one_mul]
    exact (sum_mark_bound θ B).trans (le_self_pow₀ (card_ge_one hB) (by decide)))
  have ha : exterior L b A (fun B => u B + -α * F B) =
      exterior L b A u + -α * exterior L b A F :=
    exterior_affine L b A u F (-α) (hu.1.and hf.1) hu.2.1 hf.2.1
  rw [he, show exterior L b A F = s A from attachment_eq_exterior_mark hb θ A] at ha
  simpa only [neg_mul, ← sub_eq_add_neg] using ha

private theorem moving_term (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F n d : Shape → ℂ) (G : Shape → Shape → ℂ) (α : ℂ)
    (he : ∀ A, exterior L b A (G A) = d A - α * (n A + α * F A))
    (hg : Integrable (pairing n G) (pairs L b))
    (hn : Integrable (fun ω => finLift (fun A => ‖n A‖ ^ 2) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L b))
    (hf : Integrable (fun ω => conj (finLift n (cluster ω 0)) * finLift F (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) (percolationMeasure L b))
    (hd : Integrable (fun ω => conj (finLift n (cluster ω 0)) * finLift d (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) (percolationMeasure L b))
    (ho : rootBracketComplex L b (fun _ A => conj (finLift n A) * finLift F A) = 0) :
    clusterAverageReal L b (finLift fun A => 2 * (conj (n A) * d A).re) =
      2 * (α.re * clusterAverageReal L b (finLift fun A => ‖n A‖^2) +
        (∫ p, pairing n G p ∂pairs L b).re) := by
  have hp : (∫ p, pairing n G p ∂pairs L b) =
      rootBracketComplex L b (fun _ A => conj (finLift n A) * finLift d A) -
        α * (clusterAverageReal L b (finLift fun A => ‖n A‖^2) : ℂ) := by
    rw [pairing_integral hb n G hg]
    have h : Integrable (fun ω => α * ((finLift (fun A => ‖n A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ)) (percolationMeasure L b) :=
      (hn.ofReal (𝕜 := ℂ)).const_mul α
    unfold rootBracketComplex clusterAverageReal
    unfold rootBracketComplex at ho
    dsimp only at ho ⊢
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hd h]
    refine Eq.trans ?_ (sub_zero _)
    rw [← show α ^ 2 * (∫ ω, conj (finLift n (cluster ω 0)) * finLift F (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) ∂percolationMeasure L b) = 0 by rw [ho, mul_zero],
      ← integral_const_mul, ← integral_sub (hd.sub' h) (hf.const_mul _)]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    obtain ⟨A,hA⟩ := (hw 0).exists_finset_coe
    rw [← hA, finLift_coe, finLift_coe, finLift_coe, finLift_coe, finLift_coe, he,
      Complex.ofReal_div, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [hp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    add_sub_cancel, rootBracketComplex, clusterAverageReal]
  have hreal := integral_re hd
  simp only [RCLike.re_to_complex] at hreal
  rw [← hreal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  obtain ⟨A,hA⟩ := (hw 0).exists_finset_coe
  rw [← hA, finLift_coe, finLift_coe, finLift_coe, Complex.div_ofReal_re, mul_div_assoc]

private theorem loss_opening (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : Shape → ℂ) (ℓ G : Shape → Shape → ℂ) (t : ℝ)
    (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (hn : ∀ A, ‖n A‖ₑ ≤ c * A.card) (hℓ : ∀ A B, ‖ℓ A B‖ₑ ≤ d * A.card)
    (hg : Integrable (pairing n G) (pairs L b))
    (he : ∀ A B, G A B = n B - ℓ B A)
    (hv : Invariant (remainder n (fun A B => ℓ A B + ℓ B A)))
    (hm : ∀ A B, Disjoint A B → n (A ∪ B) = n A + n B - (ℓ A B + ℓ B A)) :
    let Tn := fun A => exterior L b A n
    let H := fun A => exterior L b A (fun B => ℓ A B + 2 * ℓ B A)
    let Y := rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
        liftPair (fun p => ‖ℓ p.1 p.2 + ℓ p.2 p.1‖ₑ ^ 2) A B)
    openingIntegral L b (finLift fun A => ‖n A‖ ^ 2 / A.card) +
      2 * (t + (∫ p, pairing n G p ∂pairs L b).re) =
      2 * t + 3 * (rootBracketComplex L b (fun _ A => conj (finLift n A) * finLift Tn A)).re -
        2 * (rootBracketComplex L b (fun _ A => conj (finLift n A) * finLift H A)).re +
        Y.toReal / 2 := by
  intro Tn H Y
  let N := fun (_ : Shape) B => n B
  let D := fun A B => ℓ A B + ℓ B A
  let J := fun A B => ℓ A B + 2 * ℓ B A
  have hD (A B : Shape) (ha : A.Nonempty) (hb : B.Nonempty) :
      ‖D A B‖ₑ ≤ (d+d) * A.card * B.card := by
    calc
      _ ≤ d * A.card + d * B.card := (eNorm_add_le ..).trans (add_le_add (hℓ A B) (hℓ B A))
      _ ≤ d * A.card * B.card + d * B.card * A.card :=
        add_le_add (le_mul_of_one_le_right' (card_ge_one hb)) (le_mul_of_one_le_right' (card_ge_one ha))
      _ = _ := by ring
  have hN := pairing_int hL hb n N c c hc hc hn (fun A B ha _ => by
    rw [mul_right_comm]
    exact (hn B).trans (le_mul_of_one_le_right' (card_ge_one ha)))
  have hi := pairing_int hL hb n D c (d+d) hc (by finiteness) hn hD
  have hy := square_int hL hb (fun p => D p.1 p.2) (d+d) (by finiteness) hD
  have hop := sym_opening hb n D hv (fun _ _ => add_comm ..) hm (delta_int hL hb n c hc hn) hN hi hy
  -- D is the symmetric loss. The extra reverse loss in H is the difference N − G.
  have hJ : pairing n J = fun p => pairing n D p + pairing n N p - pairing n G p := by
    funext p
    simp only [pairing, J, D, N, he]
    ring
  have hji : Integrable (pairing n J) (pairs L b) := by
    rw [hJ]
    exact (hi.add hN).sub hg
  have eqJ := pairing_integral hb n J hji
  rw [hJ, integral_sub (hi.fun_add hN) hg, integral_add hi hN] at eqJ
  have eqN := pairing_integral hb n N hN
  rw [pair_root hb] at hop
  unfold Tn H Y
  rw [hop, ← eqJ, ← eqN, Complex.sub_re, Complex.add_re]
  dsimp only [D,N]
  ring

end Z6.Auxiliary876

namespace Z6
open Auxiliary875 Auxiliary876

set_option linter.unusedVariables false in
theorem fourier_residual_unnormalized_derivative_c9 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let α := fun (b : ℝ≥0) =>
      rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
        (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
    let n := fun b A => s b A - α b * F A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let Hterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
    let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
    let Tterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
    let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
    let μ := percolationMeasure L β
    let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
    let Y := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
    let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
    HasDerivWithinAt (fun b : ℝ => V b.toNNReal)
      (2 * (α β).re * V β +
        3 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re -
        2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re +
        Y.toReal / 2) (Set.Ici 0) (β : ℝ) := by
  intro Site F attach s α n ℓ Hterm H Tterm Tn μ a Y V
  let χ := susceptibility L β
  let c := χ + ‖α β‖ₑ
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hχ, eNorm_ne_top⟩
  have hs (A U) : ‖attach β A U‖ₑ ≤ χ * A.card :=
    (attachment_bound hL β θ A U).trans_eq (mul_comm ..)
  have hres (A U) : ‖attach β A U - α β * F A‖ₑ ≤ c * A.card := by
    refine (enorm_sub_le ..).trans ?_
    rw [eNorm_mul, show c = χ + ‖α β‖ₑ from rfl, add_mul]
    exact add_le_add (hs A U) (mul_le_mul_right (sum_mark_bound θ A) _)
  have hn (A) : ‖n β A‖ₑ ≤ c * A.card := hres A A
  have hℓ (A B) : ‖ℓ A B‖ₑ ≤ (χ+χ) * A.card := by
    rw [add_mul]
    exact (enorm_sub_le ..).trans (add_le_add (hs A A) (hs A (A ∪ B)))
  let G := fun A B => attach β B (B ∪ A) - α β * F B
  have hg := pairing_int hL hβ (n β) G c c hc hc hn (fun A B ha _ => by
    rw [mul_right_comm]
    exact (hres B (B ∪ A)).trans (le_mul_of_one_le_right' (card_ge_one ha)))
  have hshift (A U z) : attach β (shiftShape A z) (shiftShape U z) =
      mFourier z θ * attach β A U := attachment_shift L β θ A U z
  have hmark (A z) : F (shiftShape A z) = mFourier z θ * F A := by
    simp only [F, shiftShape, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
      mFourier_add, ← Finset.sum_mul]
    rw [mul_comm]
  have hloss (A B z) : ℓ (shiftShape A z) (shiftShape B z) = mFourier z θ * ℓ A B := by
    have hu : shiftShape A z ∪ shiftShape B z = shiftShape (A ∪ B) z := (Finset.map_union A B).symm
    simp only [ℓ, s, hu, hshift, mul_sub]
  have hv : Invariant (remainder (n β) (fun A B => ℓ A B + ℓ B A)) := by
    apply remainder_inv θ
    · intro A z
      simp only [n, s, hshift, hmark]
      ring
    · intro A B z
      rw [hloss, hloss, mul_add]
  have hm (A B) (h : Disjoint A B) : n β (A ∪ B) = n β A + n β B - (ℓ A B + ℓ B A) := by
    rw [← sub_sub]
    exact Auxiliary78.merger hβ θ h (α β)
  have hd := product_integrable hβ (n β) (attachmentSlope L θ β) c (3 * χ^4) hc
    (by finiteness) 1 hn (fun A _ => by
      rw [pow_one]
      exact attachmentSlope_bound hL le_rfl hβ θ A)
  obtain ⟨_,hn',_,_,hf,_,ho,_⟩ := residual_estimates hL hβ θ
  have hgain (A) : exterior L β A (G A) = attachmentSlope L θ β A -
      α β * (n β A + α β * F A) := by
    rw [show n β A + α β * F A = s β A from sub_add_cancel ..]
    exact exterior_gain hL hβ θ (α β) A
  have hmove := moving_term hβ F (n β) (attachmentSlope L θ β) G (α β) hgain hg hn' hf hd ho
  have hder := residual_opening_derivative hL hβ θ
    (fun _ hq A => (Auxiliary78.final_operator hL hq θ A).2.2.2)
  refine hder.congr_deriv ?_
  refine Eq.trans (congrArg (_ + ·) hmove) ?_
  rw [mul_assoc 2 (α β).re]
  exact loss_opening hL hβ (n β) ℓ G ((α β).re * V β) c (χ+χ) hc (by finiteness)
    hn hℓ hg (by intro A B; dsimp only [G, ℓ, n]; ring) hv hm

end Z6
