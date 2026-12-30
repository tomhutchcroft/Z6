module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import Z6.Proofs.TripleContactPairMoments
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Assembly.BoundedMarksBoundaryPairing
import Z6.Assembly.PhiBounds

/-! # Integrability and the entry polynomial order -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

abbrev Site := Fin 6 → ℤ
abbrev Vec := EuclideanSpace ℝ (Fin 6)

private theorem vol_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2| ≤ 3 := by
  have h2 := mul_nonneg hx (sub_nonneg.mpr hx')
  split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> nlinarith

theorem model_bounds {m : ℕ}
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1) :
    let V := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
    let model := fun z => profilePsi z ^ (2*m) *
      (∏ j, V (a j) (profilePsi z) * V (b j) (profilePsi z)) *
      ∏ j ∈ J, profile j z
    Measurable model ∧ ∀ z, ‖model z‖ ≤ profilePsi z ^ (2*m) * 9^m := by
  intro V model
  have hP : Measurable profilePsi := by unfold profilePsi; fun_prop
  have hV (k : ℕ) : Measurable (fun z => V k (profilePsi z)) := by
    dsimp [V]
    split_ifs <;> fun_prop
  have htest : Measurable (fun z => ∏ j ∈ J, profile j z) :=
    Finset.measurable_prod _ fun j hj => (hp j hj).1
  constructor
  · exact (((hP.pow_const _).mul (Finset.measurable_prod _ fun j _ =>
      (hV (a j)).mul (hV (b j)))).mul htest)
  · intro z
    dsimp only [model]
    have hψ : 0 ≤ profilePsi z := by unfold profilePsi; positivity
    have hψ' : profilePsi z ≤ 1 := by unfold profilePsi; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ‖z‖]
    simp only [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow, abs_of_nonneg hψ]
    have hprod : (∏ j, |V (a j) (profilePsi z)| * |V (b j) (profilePsi z)|) ≤ 9 ^ m := by
      calc
        _ ≤ ∏ _j : Fin m, (3 * 3 : ℝ) := Finset.prod_le_prod₀ (by intros; positivity)
          (fun j _ => mul_le_mul (vol_bound (a j) hψ hψ') (vol_bound (b j) hψ hψ')
            (abs_nonneg _) (by norm_num))
        _ = _ := by norm_num
    have htests : (∏ j ∈ J, |profile j z|) ≤ 1 := Finset.prod_le_one₀
      (by intros; positivity) (fun j hj => by rw [abs_of_nonneg ((hp j hj).2 z).1]; exact ((hp j hj).2 z).2)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (pow_nonneg hψ _))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) htests)

theorem integrable_model {m : ℕ} (hm : 3 < 2 * m)
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1) :
    let V := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
    let model := fun z => profilePsi z ^ (2*m) *
      (∏ j, V (a j) (profilePsi z) * V (b j) (profilePsi z)) *
      ∏ j ∈ J, profile j z
    Integrable model omegaMeasure := by
  intro V model
  have hbase : Integrable (fun z => profilePsi z ^ (2*m)) omegaMeasure := by
    have hi := integrable_twoFrequencyCycleProfile (2*m-2) (by omega) 0
    simpa only [add_zero, ← pow_add, Nat.sub_add_cancel (show 2 ≤ 2*m by omega)] using hi
  exact (hbase.mul_const _).mono' (model_bounds a b J profile hp).1.aestronglyMeasurable
    (ae_of_all _ (model_bounds a b J profile hp).2)

theorem integrable_model_comp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (w : X → Vec) (hw : Measurable w) {m : ℕ}
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1) :
    let V := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
    let model := fun z => profilePsi z ^ (2*m) *
      (∏ j, V (a j) (profilePsi z) * V (b j) (profilePsi z)) *
      ∏ j ∈ J, profile j z
    Integrable (fun x => (model (w x) : ℂ)) μ := by
  intro V model
  obtain ⟨hme,hbd⟩ := model_bounds a b J profile hp
  refine (integrable_const (9^m : ℝ)).mono'
    ((Complex.continuous_ofReal.measurable.comp (hme.comp hw)).aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  rw [Complex.norm_real]
  apply (hbd (w x)).trans
  apply mul_le_of_le_one_left (by positivity)
  apply pow_le_one₀ (by unfold profilePsi; positivity)
  unfold profilePsi
  rw [div_le_one (by positivity)]
  linarith [sq_nonneg ‖w x‖]

theorem exposure_mono (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (law η) (d : Fin g.n → ℕ) (F G : LabelledTest g d)
    (h : ∀ e A l v, F e A l v ≤ G e A l v) :
    exposureSum L β g r law η d F ≤ exposureSum L β g r law η d G := by
  apply lintegral_mono
  intro ω
  apply tsum_le_tsum
  intro A
  dsimp only
  split_ifs
  · apply ENNReal.div_le_div_right
    apply tsum_le_tsum
    intro l
    apply tsum_le_tsum
    intro v
    exact mul_le_mul_right (h _ _ _ _) _
  · exact le_rfl

-- Frequency comparison as in Z6.Spatial.ConditionalSecondTransformError.
private theorem rescaled_frequency_le {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) :
    torusFreqNorm (fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) ≤ ‖w‖ / ξ := by
  let a := 2 * Real.pi * ξ
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
    by_cases hx : |x| ≤ (1 : ℝ) / 2
    · exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hx)).le
    · exact (show ‖(x : UnitAddCircle)‖ ≤ (1 : ℝ) / 2 by
        simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := (x : UnitAddCircle))
          (show (1 : ℝ) ≠ 0 from one_ne_zero))).trans (le_of_not_ge hx)
  unfold torusFreqNorm
  change 2 * Real.pi * √(∑ i, ‖((w i / a : ℝ) : UnitAddCircle)‖ ^ 2) ≤ _
  calc
    _ ≤ 2 * Real.pi * √(∑ i, |w i / a| ^ 2) := by
      gcongr with i
      exact hnorm _
    _ = ‖w‖ / ξ := by
      simp only [sq_abs, div_pow, ← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun i _ =>
        sq_nonneg (w i)), Real.sqrt_sq ha.le]
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp only [a]
      have := Real.pi_ne_zero
      field_simp

theorem pf_bound {L : ℕ} {β : ℝ≥0} (θ : UnitAddTorus (Fin 6)) (z : Vec)
    (prob f : {A : Finset Site // A.Nonempty} → ℝ≥0∞)
    (hφ : (phi L β θ)⁻¹ ≤ 2 / profilePsi z) :
    (∑' A, prob A * f A * ‖normalizedMark L β θ A.1‖ₑ ^ 2) ≤
      (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z) := by
  have hψ : 0 < profilePsi z := by unfold profilePsi; positivity
  have hb (A : Finset Site) : ‖normalizedMark L β θ A‖ₑ ^ 2 ≤ ENNReal.ofReal (2 / profilePsi z) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 0 < phi L β θ
    · refine le_trans ?_ hφ
      rw [normalizedMark, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt h.le, ← one_div]
      apply div_le_div_of_nonneg_right _ h.le
      simpa using pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A : Set Site)) 2
    · simp [normalizedMark, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]; positivity
  calc
    _ ≤ ∑' A, prob A * f A * ENNReal.ofReal (2 / profilePsi z) :=
      tsum_le_tsum fun A => mul_le_mul_right (hb A.1) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.ofReal_div_of_pos hψ,
        show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, div_eq_mul_inv, div_eq_mul_inv]
      ring

@[expose] noncomputable def weightedContact (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ≥0∞)
    (t : ℕ → ℝ≥0) (A C : Finset Site) :=
  ∑' E : Finset Site, f E * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r
theorem weighted_contact_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ≥0∞) (n : ℕ) (hf : ∀ E, f E ≤ Auxiliary170.volumeMark L β n E)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) :
    markedContactKernel L β (fun η E x y =>
      finLift (fun D => ((f D).toReal : ℂ)) E * (t (pivotalDist η x y) : ℂ)) A C =
        ((weightedContact L β f t A C).toReal : ℂ) := by
  let V := f
  let w (x y : Site) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let T (E : Finset Site) (ω : Auxiliary170.Config) :=
    V E * ∑ x ∈ E, ∑ y ∈ E, w x y * Auxiliary170.offTest (A ∪ C) E t x y ω
  have hT E : Measurable (T E) := measurable_const.mul (Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _)
  have hpos : weightedContact L β f t A C = ∫⁻ ω, ∑' E, T E ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun E => (hT E).aemeasurable)]
    refine tsum_congr fun E => ?_
    unfold Auxiliary170.J
    rw [Auxiliary170.sum_labels L A E C (fun x y => ∫⁻ ω, Auxiliary170.offTest (A ∪ C) E t x y ω ∂percolationMeasure L β)]
    simp only [T, w, V, lintegral_const_mul _ (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _)]
    congr 1
    rw [lintegral_finsetSum _ (fun x _ => (Finset.measurable_sum _ fun y _ =>
      (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ (fun y _ => (Auxiliary170.measurable_offTest _ _ _ x y).const_mul _)]
    exact Finset.sum_congr rfl fun y _ => (lintegral_const_mul _ (Auxiliary170.measurable_offTest _ _ _ x y)).symm
  have hfinite : weightedContact L β f t A C < ⊤ :=
    (tsum_le_tsum fun E => mul_le_mul_left (hf E) _).trans_lt (Auxiliary170.Kpos_finite hL hb n t ht A C)
  have hf' E : f E ≠ ⊤ := (hf E).trans_lt ENNReal.ofReal_lt_top |>.ne
  rw [hpos] at hfinite ⊢
  have hmeas : Measurable (fun ω => ∑' E, T E ω) := Measurable.tsum hT
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite.ne), ← integral_complex_ofReal]
  unfold markedContactKernel
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let Vc := fun E : Set Site => finLift (fun D => ((f D).toReal : ℂ)) E
  let F := fun E : Set Site => ∑' (x : E) (y : E), (attachWeight L A x : ℂ) *
    (attachWeight L C y : ℂ) * (Vc E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
  change (∑' E : clustersOff (A ∪ C) ω, F E) = _
  rw [Auxiliary170.finite_cluster_tsum (A ∪ C) ω F (fun E hE => by simp [F, Vc, finLift, hE])]
  have hw (x y : Site) : w x y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hxy E x y : w x y * Auxiliary170.offTest (A ∪ C) E t x y ω ≠ ⊤ :=
    ENNReal.mul_ne_top (hw _ _) (by unfold Auxiliary170.offTest; split_ifs <;> simp)
  have hx E x := ENNReal.sum_ne_top.mpr (fun y (_ : y ∈ E) => hxy E x y)
  have hne (E : Finset Site) : T E ω ≠ ⊤ :=
    ENNReal.mul_ne_top (hf' E) (ENNReal.sum_ne_top.mpr (fun x _ => hx E x))
  change _ = ((∑' E, T E ω).toReal : ℂ)
  rw [ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum]
  refine tsum_congr fun E => ?_
  by_cases he : (E : Set Site) ∈ clustersOff (A ∪ C) ω
  · let q (x y : Site) := (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) *
        (((f E).toReal : ℂ) * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
    simp only [he, ite_true, F, Vc, finLift_coe]
    change (∑' (x : (E : Set Site)) (y : (E : Set Site)), q x y) = _
    rw [Finset.tsum_subtype' E (fun x => ∑' y : (E : Set Site), q x y)]
    dsimp only [T]
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ => hx E x)]
    simp_rw [ENNReal.toReal_sum (fun y _ => hxy E _ y)]
    simp only [V, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' E (q x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Auxiliary170.offTest, he, ite_true, w, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..), ENNReal.coe_toReal, Complex.ofReal_mul]
    ring
  · simp [T, Auxiliary170.offTest, he]

private theorem kpos_one {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) : Auxiliary170.Kpos L β 0 (fun _ => 1) A B = Auxiliary93.kernel L β A B := by
  rw [Auxiliary93.kernel_expand hb]
  refine tsum_congr fun E => ?_
  have hTest x y : (∫⁻ ω, Auxiliary170.offTest (A ∪ B) E (fun _ => 1) x y ω ∂percolationMeasure L β) =
      Auxiliary93.shapeProb L β (A ∪ B) E := by
    unfold Auxiliary93.shapeProb
    rw [← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff (A ∪ B) E)]
    simp [Auxiliary170.offTest, Set.indicator_apply]
  simp only [pow_zero, ENNReal.ofReal_one, one_mul, Auxiliary170.J, hTest, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, Auxiliary170.sum_edge, Auxiliary45.mergeRate_symm L E, mul_comm]

private theorem kpos_test_le (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1)
    (A B : Finset Site) : Auxiliary170.Kpos L β 0 t A B ≤ Auxiliary170.Kpos L β 0 (fun _ => 1) A B := by
  have hm E x y : (∫⁻ ω, Auxiliary170.offTest (A ∪ B) E t x y ω ∂percolationMeasure L β) ≤
      ∫⁻ ω, Auxiliary170.offTest (A ∪ B) E (fun _ => 1) x y ω ∂percolationMeasure L β := by
    apply lintegral_mono
    intro ω
    simp only [Auxiliary170.offTest, ENNReal.coe_one]
    split_ifs
    · exact_mod_cast ht _
    · rfl
  unfold Auxiliary170.Kpos
  refine tsum_le_tsum fun E => mul_le_mul_right ?_ (ENNReal.ofReal (normalizedVolume L β E ^ 0))
  refine tsum_le_tsum fun l => tsum_le_tsum fun r => ?_
  exact mul_le_mul_right (hm E l.2 r.1) (Auxiliary170.edgeWeight L A E l * Auxiliary170.edgeWeight L E B r)

private theorem tested_eq_kpos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A B : Finset Site) :
    markedContactKernel L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) A B =
      ((Auxiliary170.Kpos L β 0 t A B).toReal : ℂ) := by
  refine Eq.trans ?_ (Auxiliary170.Kpos_kernel hL hb 0 t ht A B)
  unfold markedContactKernel
  refine integral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => tsum_congr fun E => ?_)
  have hE : E.val.Finite := by
    obtain ⟨x, _, he⟩ := E.property
    rw [he]
    exact (hω x).subset fun _ hy => isUpperSet_connection _ _
      (show closeAt (A ∪ B) ω ≤ ω by intro e; cases h : ω e <;> simp [closeAt, h]) hy
  simp only [finLift, dite_eq_left hE, pow_zero, one_mul]

private theorem tested_kernel_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A B : Finset Site) :
    ‖markedContactKernel L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) A B‖ₑ ≤
      ‖((Auxiliary93.kernel L β A B).toReal : ℂ)‖ₑ := by
  rw [tested_eq_kpos hL hb t ht, ← kpos_one hb, Auxiliary93.enorm_real _ (Auxiliary170.Kpos_finite hL hb 0 t ht _ _).ne,
    Auxiliary93.enorm_real _ (Auxiliary170.Kpos_finite hL hb 0 (fun _ => 1) (fun _ => le_rfl) _ _).ne]
  exact kpos_test_le L β t ht A B

private theorem tested_row_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1)
    (f : Set Site → ℂ) (b : ℝ)
    (hf : ∀ E, ‖f E‖ ≤ b) (A B : Finset Site) :
    ‖(∑' z : Site, markedContactKernel L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) A (z +ᵥ B) *
        f ((z +ᵥ B : Finset Site) : Set Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.card * B.card : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (b / flowG L β ^ 2) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hA' : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB' : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  let d := flowG L β ^ 2 * chiReal L β * (A.card : ℝ) * B.card
  have hd : 0 < d := by dsimp [d]; positivity
  have hshift := Auxiliary93.kernel_shift_majorant hL hβ A B
  have hdom (z : Site) : ‖markedContactKernel L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) A (z +ᵥ B) *
      f ((z +ᵥ B : Finset Site) : Set Site)‖ₑ ≤
      ‖((Auxiliary93.kernel L β A (B.image (· + z))).toReal : ℂ)‖ₑ * ENNReal.ofReal b := by
    rw [eNorm_mul, Auxiliary257.finset_vadd_eq_image]
    exact mul_le_mul' (tested_kernel_le hL hβ t ht A _) (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf _))
  rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le,
    ENNReal.ofReal_div_of_pos hd, ofReal_norm]
  refine (ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum hdom)) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (ENNReal.div_le_div_right (mul_le_mul_left hshift _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hd]
  congr 1
  field_simp [hG.ne', hA'.ne', hB'.ne', hχ.ne']
  ring

theorem tested_integrable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (t : ℕ → ℝ≥0)
    (ht : ∀ k, t k ≤ 1) :
    let u := normalizedMark L β θ
    let g := fun (η : Bond → Bool) (_ : Set Site) (x y : Site) => (t (pivotalDist η x y) : ℂ)
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (u (cluster ω 0)) * markedBlock L β g u (cluster ω 0)) (percolationMeasure L β) := by
  intro u g
  let b := (Real.sqrt (phi L β θ))⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hu (K : Set Site) : ‖u K‖ ≤ b := by
    dsimp [u, normalizedMark, b]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le θ K) (Real.sqrt_nonneg _)
  let c := b / flowG L β ^ 2
  have hc : 0 ≤ c := div_nonneg hb (sq_nonneg _)
  have hB (K : Set Site) : ‖markedBlock L β g u K‖ ≤ c := by
    by_cases hK : K.Finite
    · rw [← hK.coe_toFinset, markedBlock, finLift_coe, ← ENNReal.ofReal_le_ofReal_iff hc]
      refine (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ _).trans ?_
      calc
        _ ≤ volumeBiased L β (fun _ => ENNReal.ofReal c * 1) := Auxiliary265.volumeBiased_mono' fun E => by
          rw [mul_one]
          by_cases hE : E.Finite
          · rw [← hE.coe_toFinset, finLift_coe, ofReal_norm]
            exact tested_row_bound hL hβ t ht u b hu hK.toFinset hE.toFinset
          · simp [finLift, hE]
        _ = _ := by rw [volumeBiased_const_mul hβ _ (fun _ => 1), Auxiliary265.volumeBiased_one hβ, mul_one]
    · simp [markedBlock, finLift, hK, hc]
  have hi := integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
    (susceptibility_lt_top hβ).ne
  refine (hi.mul_const (b * c)).mono' (Auxiliary265.aestronglyMeasurable_comp_cluster hβ
    (fun K => ((K.encard : ℝ≥0∞).toReal : ℂ) * conj (u K) * markedBlock L β g u K)) ?_
  refine ae_of_all _ fun ω => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, Complex.norm_conj]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu _) (hB _) (norm_nonneg _) hb) ENNReal.toReal_nonneg

theorem inverse_profile_bound {L : ℕ} {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (z : Vec) (Ω : ℝ) (hz : ‖z‖ ≤ Ω)
    (h : ∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ)^2 / 12| ≤ 1) :
    (phi L β (fun i => ((z i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)))⁻¹ ≤
      2 / profilePsi z := by
  let θ : UnitAddTorus (Fin 6) := fun i => ((z i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)
  have hk : torusFreqNorm θ * ξ ≤ ‖z‖ := (le_div_iff₀ hξ).1 (rescaled_frequency_le hξ z)
  have hk' : 0 ≤ torusFreqNorm θ * ξ := by unfold torusFreqNorm; positivity
  have hh := (abs_le.mp (h θ (by linarith [norm_nonneg z]))).2
  have hsq := pow_le_pow_left₀ hk' hk 2
  change (phi L β θ)⁻¹ ≤ _
  rw [profilePsi, div_div_eq_mul_div, div_one]
  nlinarith [sq_nonneg ‖z‖]

theorem scalar_fweight_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (f : Finset Site → ℝ≥0∞)
    (hf : ∀ A, f A ≤ ENNReal.ofReal (normalizedVolume L β A ^ k)) :
    let Sh := {A : Finset Site // A.Nonempty}
    let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
      percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) / susceptibility L β
    (∑' A : Sh, prob A * f A) < ⊤ := by
  intro Sh prob
  let F := fun A : Set Site => ENNReal.ofReal (normalizedVolume L β A) ^ k
  have hsum : (∑' A : Finset Site, Auxiliary214.wt L β A * F A) < ⊤ := by
    rw [← Auxiliary214.volumeBiased_eq_tsum hβ F, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    exact ENNReal.ofReal_lt_top
  refine (le_trans (tsum_le_tsum fun A : Sh => ?_) (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun A : Finset Site => A.Nonempty))
    (fun A : Finset Site => Auxiliary214.wt L β A * F A))).trans_lt hsum
  dsimp only [prob, Auxiliary214.wt, F]
  rw [mul_comm (A.val.card : ℝ≥0∞), ← ENNReal.ofReal_pow (Auxiliary214.normalizedVolume_nonneg hβ _)]
  exact mul_le_mul_right (hf A.val) _

theorem measurable_pf {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (prob f : {A : Finset Site // A.Nonempty} → ℝ≥0∞) (ξ : ℝ) :
    Measurable fun z : Vec => ∑' A, prob A * f A *
      ‖normalizedMark L β (fun i => ((z i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) A.1‖ₑ ^ 2 := by
  let θ := fun (z : Vec) i => ((z i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)
  have hc : Continuous θ := by dsimp [θ]; fun_prop
  apply Measurable.tsum
  intro A
  have hX := ((Auxiliary214.continuous_X A.1).comp hc).measurable
  have hφ := ((Auxiliary214.continuous_phi hβ).comp hc).measurable
  change Measurable fun z => prob A * f A *
    ‖fourierMark (θ z) A.1 / ((Real.sqrt (phi L β (θ z)) : ℝ) : ℂ)‖ₑ ^ 2
  fun_prop

theorem integrable_dominated_model {m : ℕ} (a b : Fin m → ℕ) (l : Fin m)
    (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1)
    (Ω : ℝ) (pf : Vec → ℝ≥0∞) (mF : Measurable pf) (E : ℝ≥0∞) (hE : E ≠ ⊤)
    (hpf : ∀ z, ‖z‖ ≤ Ω → pf z ≤ (2 * E) / ENNReal.ofReal (profilePsi z)) :
    let V := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
    IntegrableOn (fun z => profilePsi z ^ (2*m) * (pf z).toReal *
      (∏ j ∈ Finset.univ.erase l, V (a j) (profilePsi z)) *
      (∏ j, V (b j) (profilePsi z)) * ∏ j ∈ J, profile j z) {z | ‖z‖ ≤ Ω} omegaMeasure := by
  intro V
  have hP : Measurable profilePsi := by unfold profilePsi; fun_prop
  have hV (k : ℕ) : Measurable (fun z => V k (profilePsi z)) := by
    dsimp [V]
    split_ifs <;> fun_prop
  have hprod (d : Fin m → ℕ) (s : Finset (Fin m)) :
      Measurable fun z => ∏ j ∈ s, V (d j) (profilePsi z) :=
    Finset.measurable_prod _ fun j _ => hV (d j)
  have htest : Measurable (fun z => ∏ j ∈ J, profile j z) :=
    Finset.measurable_prod _ fun j hj => (hp j hj).1
  let B := 2 * E.toReal * (1 + Ω ^ 2 / 12)
  let F := {z : Vec | ‖z‖ ≤ Ω}
  have hF : MeasurableSet F := measurableSet_le measurable_norm measurable_const
  have hfinite : omegaMeasure F ≠ ⊤ := by
    rw [omegaMeasure, smul_apply, smul_eq_mul]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hball : F = Metric.closedBall 0 Ω := by ext z; simp [F, Metric.mem_closedBall]
    rw [hball]
    exact (isCompact_closedBall (0 : Vec) Ω).measure_ne_top
  refine (integrableOn_const (C := B * 3 ^ (Finset.univ.erase l).card * 3 ^ m) hfinite).mono' ?_ ?_
  · exact (((((hP.pow_const _).mul mF.ennreal_toReal).mul (hprod a _)).mul
      (hprod b _)).mul htest).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := omegaMeasure) hF] with z hz
    have hz' : ‖z‖ ≤ Ω := hz
    have hψ : 0 < profilePsi z := by unfold profilePsi; positivity
    have hψ' : profilePsi z ≤ 1 := by unfold profilePsi; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ‖z‖]
    have hB : (pf z).toReal ≤ B := by
      have h := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hE)
        (ENNReal.ofReal_pos.mpr hψ).ne') (hpf z hz')
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hψ.le, profilePsi,
        div_div_eq_mul_div, div_one] at h
      norm_num only [ENNReal.toReal_ofNat] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
    have hbnd (d : Fin m → ℕ) (s : Finset (Fin m)) :
        (∏ j ∈ s, |V (d j) (profilePsi z)|) ≤ (3 : ℝ) ^ s.card := by
      simpa using (Finset.prod_le_prod₀ (s := s) (g := fun _ => (3 : ℝ))
        (fun j _ => abs_nonneg _) (fun j _ => vol_bound (d j) hψ.le hψ'))
    have hj : (∏ j ∈ J, |profile j z|) ≤ 1 := Finset.prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun j hj => by rw [abs_of_nonneg ((hp j hj).2 z).1]; exact ((hp j hj).2 z).2)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, Finset.abs_prod, abs_of_nonneg hψ.le,
      abs_of_nonneg ENNReal.toReal_nonneg]
    apply (mul_le_of_le_one_right (by positivity) hj).trans
    apply mul_le_mul _ (by simpa using hbnd b Finset.univ) (by positivity) (by positivity)
    apply mul_le_mul _ (hbnd a _) (by positivity) (by dsimp [B]; positivity)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ hψ.le hψ')).trans hB

-- The same endpoint argument applies at entry, where the operator and boundary
-- estimates have j in place of the coupling. This covers order zero as well.
end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
