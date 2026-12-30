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
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4

/-! # Shape kernels and Fourier inversion -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

private theorem marked_kernel_shape_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset Site)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (n : ℕ) (f : Finset Site → ℂ)
    (d : ℝ≥0∞) (hd : d ≠ ⊤) (hf : ∀ E, ‖f E‖ₑ ≤ d * Auxiliary170.volumeMark L β n E) :
    markedContactKernel L β (fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ)) A C =
      ∑' E : Finset Site, f E * ((∑' l, ∑' r, Auxiliary170.J L β A E C t l r).toReal : ℂ) := by
  classical
  let μ := percolationMeasure L β
  let W (x y : Site) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let O E x y ω := Auxiliary170.offTest (A ∪ C) E t x y ω
  let T (E : Finset Site) (ω : Config) := ∑ x ∈ E, ∑ y ∈ E, W x y * O E x y ω
  let F (E : Finset Site) (ω : Config) := f E * ((T E ω).toReal : ℂ)
  have hO E x y : Measurable (O E x y) := Auxiliary170.measurable_offTest ..
  have hT E : Measurable (T E) := Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (hO E x y).const_mul _
  have hW E x y ω : W x y * O E x y ω ≠ ⊤ := by
    unfold O Auxiliary170.offTest W
    split_ifs <;> finiteness
  have hTN E ω : T E ω ≠ ⊤ := ENNReal.sum_ne_top.mpr fun x _ =>
    ENNReal.sum_ne_top.mpr fun y _ => hW E x y ω
  have hTI E : (∫⁻ ω, T E ω ∂μ) = ∑' l, ∑' r, Auxiliary170.J L β A E C t l r := by
    unfold Auxiliary170.J
    rw [Auxiliary170.sum_labels L A E C (fun x y => ∫⁻ ω, O E x y ω ∂μ)]
    rw [show (T E) = _ from rfl, lintegral_finsetSum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (hO E x y).const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ fun y _ => (hO E x y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => lintegral_const_mul _ (hO E x y)
  have hTfin E : (∫⁻ ω, T E ω ∂μ) ≠ ⊤ := by
    have hdom ω : T E ω ≤ ∑ x ∈ E, ∑ y ∈ E, W x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_of_le_one_right' ?_
      unfold O Auxiliary170.offTest
      split_ifs
      · exact_mod_cast ht _
      · exact zero_le
    refine ne_top_of_le_ne_top (b := ∑ x ∈ E, ∑ y ∈ E, W x y)
      (ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun y _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := μ) hdom
  have hFi E : Integrable (F E) μ :=
    ((integrable_toReal_of_lintegral_ne_top (hT E).aemeasurable (hTfin E)).ofReal).const_mul _
  have hFn E : (∫⁻ ω, ‖F E ω‖ₑ ∂μ) ≤
      d * (Auxiliary170.volumeMark L β n E * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r) := by
    rw [← hTI E, ← mul_assoc, ← lintegral_const_mul _ (hT E)]
    refine lintegral_mono fun ω => ?_
    unfold F
    rw [eNorm_mul, Auxiliary93.enorm_real _ (hTN E ω)]
    exact mul_le_mul_left (hf E) _
  have hsum : Summable (fun E => ∫ ω, ‖F E ω‖ ∂μ) := by
    have hfin := ENNReal.mul_ne_top hd (Auxiliary170.Kpos_finite hL hb n t ht A C).ne
    rw [Auxiliary170.Kpos, ← ENNReal.tsum_mul_left] at hfin
    have hh := ne_top_of_le_ne_top hfin (tsum_le_tsum hFn)
    convert ENNReal.summable_toReal hh using 1
    funext E
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hFi E), ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  have hpoint ω : (∑' E : clustersOff (A ∪ C) ω, ∑' (x : (E : Set Site)) (y : (E : Set Site)),
      (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) *
        (finLift f E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))) = ∑' E, F E ω := by
    let Q (E : Set Site) := ∑' (x : E) (y : E), (attachWeight L A x : ℂ) *
      (attachWeight L C y : ℂ) * (finLift f E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
    change (∑' E : clustersOff (A ∪ C) ω, Q E.val) = _
    rw [Auxiliary170.finite_cluster_tsum _ _ Q (fun E hE => by simp [Q, finLift, hE])]
    refine tsum_congr fun E => ?_
    by_cases hE : (E : Set Site) ∈ clustersOff (A ∪ C) ω
    · simp only [hE, ite_true, Q, finLift_coe]
      let q (x y : Site) := (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) *
        (f E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
      change (∑' (x : (E : Set Site)) (y : (E : Set Site)), q x y) = _
      rw [Finset.tsum_subtype' E (fun x => ∑' y : (E : Set Site), q x y)]
      simp_rw [Finset.tsum_subtype' E (q _)]
      simp only [F, T, ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun y _ => hW E _ y ω),
        ENNReal.toReal_sum (fun y _ => hW E _ y ω), Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [q, W, O, Auxiliary170.offTest, hE, ite_true, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..), Complex.ofReal_mul]
      ring
    · simp [F, T, O, Auxiliary170.offTest, hE]
  unfold markedContactKernel
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  refine tsum_congr fun E => ?_
  rw [show F E = _ from rfl, integral_const_mul, integral_complex_ofReal,
    integral_toReal (hT E).aemeasurable (ae_lt_top (hT E) (hTfin E)), hTI E]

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

private noncomputable abbrev shapeBlock (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℂ) (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) : ℂ :=
  ∑' z, mFourier z θ * markedContactKernel L β (fun η E x y =>
    finLift f E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

private theorem shapeBlock_domination {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A C : Auxiliary170.Shape)
    (f : Finset Site → ℂ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ E, ‖f E‖ ≤ d) :
    ‖shapeBlock L β θ f t A C‖ ≤ d * (Auxiliary77.kernel L β (0 : UnitAddTorus (Fin 6)) A C).re ∧
      ‖shapeBlock L β θ f t A C‖ ≤ d / flowG L β ^ 2 := by
  let D : ℝ := flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hA : (0 : ℝ) < A.val.card := Nat.cast_pos.mpr A.property.card_pos
  have hC : (0 : ℝ) < C.val.card := Nat.cast_pos.mpr C.property.card_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  let S z := Auxiliary77.contact L β A (Auxiliary77.shift C z)
  have hS : Summable S := (Auxiliary77.majorant_summable hb A C).of_nonneg_of_le
    (fun _ => Auxiliary77.contact_nonneg ..) (Auxiliary77.contact_shift_le L β A C)
  let g : ContactMultiplier := fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ)
  have hdom z : ‖markedContactKernel L β g A.val (z +ᵥ C.val)‖ ≤ d * S z := by
    let C' := Auxiliary77.shift C z
    change ‖markedContactKernel L β (fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ))
      A.val (z +ᵥ C.val)‖ ≤ _
    rw [show z +ᵥ C.val = C'.val from Auxiliary2975.PositiveTwoContactKernelAndBoundary.shifted C z,
      marked_kernel_shape_sum hL hb _ _ t ht 0 f (ENNReal.ofReal d) ENNReal.ofReal_ne_top
        (fun E => by simpa only [Auxiliary170.volumeMark, pow_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm]
          using ENNReal.ofReal_le_ofReal (hf E))]
    let F E := ∑' l, ∑' r, Auxiliary170.J L β A.val E C'.val t l r
    have hF : (∑' E, F E) = Auxiliary170.Kpos L β 0 t A.val C'.val := by
      simp only [F, Auxiliary170.Kpos, pow_zero, ENNReal.ofReal_one, one_mul]
    have hfin := hF.trans_ne (Auxiliary170.Kpos_finite hL hb 0 t ht A.val C'.val).ne
    have h (E : Finset Site) : ‖f E * ((F E).toReal : ℂ)‖ ≤ d * (F E).toReal := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right (hf E) ENNReal.toReal_nonneg
    have hs := (ENNReal.summable_toReal hfin).mul_left d
    have ht' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) h
    refine (norm_tsum_le_tsum_norm ht').trans ((ht'.tsum_le_tsum h hs).trans ?_)
    rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq (fun E => ne_top_of_le_ne_top hfin (le_tsum F E)), hF]
    apply mul_le_mul_of_nonneg_left _ hd
    have hp := ENNReal.toReal_mono (Auxiliary170.Kpos_finite hL hb 0 (fun _ => 1) (fun _ => le_rfl) A.val C'.val).ne
      (kpos_test_le L β t ht A.val C'.val)
    rwa [kpos_one hb, Auxiliary93.kernel_real L β A.val C'.val A.property C'.property] at hp
  let K z := mFourier z θ * markedContactKernel L β g A.val (z +ᵥ C.val)
  have hK z : ‖K z‖ ≤ d * S z := by simpa only [K, norm_mul, Auxiliary77.phase_norm, one_mul] using hdom z
  have hval : ‖shapeBlock L β θ f t A C‖ ≤ d * (∑' z, S z) / D := by
    rw [shapeBlock, tsum_div_const, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
    exact div_le_div_of_nonneg_right (tsum_of_norm_bounded (hS.hasSum.mul_left d) hK) hD.le
  refine ⟨hval.trans_eq ?_, hval.trans ?_⟩
  · simp only [Auxiliary77.kernel, fourier_at_zero, one_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re, S, D]
    ring
  · have hh := hS.tsum_le_tsum (Auxiliary77.contact_shift_le L β A C) (Auxiliary77.majorant_summable hb A C)
    rw [Auxiliary77.majorant_total hL hb] at hh
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hd) hD.le).trans_eq ?_
    dsimp only [D]
    field_simp

private theorem shapeBlock_action {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℂ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) {d N : ℝ}
    (hd : 0 ≤ d) (hf : ∀ E, ‖f E‖ ≤ d) (v : Set Site → ℂ)
    (hv : IsCovariant θ v) (hvN : ∀ A : Auxiliary170.Shape, ‖v A.val‖ ≤ N) (A : Auxiliary170.Shape) :
    markedBlock L β (fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ)) v A.val =
      Auxiliary77.operate (fun C => (Auxiliary170.prob L β C).toReal) (shapeBlock L β θ f t)
        (fun C : Auxiliary170.Shape => v C.val) A := by
  let g : ContactMultiplier := fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ)
  let V (C : Finset Site) :=
    (∑' z : Site, markedContactKernel L β g A.val (z +ᵥ C) * v ((z +ᵥ C : Finset Site) : Set Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.card : ℝ) : ℂ)
  have he (C : Auxiliary170.Shape) : finLift V C.val = shapeBlock L β θ f t A C * v C.val := by
    rw [finLift_coe]
    simp only [V, shapeBlock, Finset.coe_vadd_finset, hv _ C.val.finite_toSet, g, ← tsum_div_const,
      div_mul_eq_mul_div, ← tsum_mul_right]
    congr 1
    funext _
    ring
  have hV (C : Auxiliary170.Shape) : ‖finLift V C.val‖ₑ ≤ ENNReal.ofReal (d / flowG L β ^ 2 * N) := by
    rw [he, ← ofReal_norm, norm_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul
      (shapeBlock_domination hL hb θ A C f t ht hd hf).2 (hvN C) (norm_nonneg _) (by positivity))
  change markedBlock L β g v A.val = _
  rw [markedBlock, finLift_coe]
  change volumeBiasedComplex L β (fun _ C => finLift V C) = _
  rw [Auxiliary2975.PositiveTwoContactKernelAndBoundary.prob_vb_complex hb _ _ ENNReal.ofReal_ne_top hV]
  simp only [he, Auxiliary77.operate, Auxiliary2975.PositiveTwoContactKernelAndBoundary.prob, Auxiliary170.prob, mul_assoc]

private theorem marked_kernel_lift {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℂ) (t : ℕ → ℝ≥0) (A C : Finset Site) :
    markedContactKernel L β (fun η E x y => finLift (fun D => f D) E * (t (pivotalDist η x y) : ℂ)) A C =
      markedContactKernel L β (fun η E x y => f E * (t (pivotalDist η x y) : ℂ)) A C := by
  unfold markedContactKernel
  refine integral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => tsum_congr fun E => ?_)
  have hE : E.val.Finite := by
    obtain ⟨x, _, hE⟩ := E.property
    rw [hE]
    exact (hω x).subset fun _ hy => isUpperSet_connection _ _
      (show closeAt (A ∪ C) ω ≤ ω by intro e; cases h : ω e <;> simp [closeAt, h]) hy
  simp only [finLift, dite_eq_left hE, hE.coe_toFinset]

private theorem block_lift {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) (t : ℕ → ℝ≥0) :
    markedBlock L β (fun η E x y => finLift (fun D => f D) E * (t (pivotalDist η x y) : ℂ)) =
      markedBlock L β (fun η E x y => f E * (t (pivotalDist η x y) : ℂ)) := by
  funext g
  unfold markedBlock
  simp only [marked_kernel_lift hb]

private theorem shapeBlock_one {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A C : Auxiliary170.Shape) :
    shapeBlock L β θ (fun _ => 1) (fun _ => 1) A C = Auxiliary77.kernel L β θ A C := by
  unfold shapeBlock Auxiliary77.kernel
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  have hk : markedContactKernel L β (fun η E x y => finLift (fun _ : Finset Site => (1 : ℂ)) E *
      (((1 : ℝ≥0) : ℝ≥0) : ℂ)) A.val (z +ᵥ C.val) =
      (Auxiliary77.contact L β A (Auxiliary77.shift C z) : ℂ) := by
    have h1 := marked_kernel_lift hb (fun _ => (1 : ℂ)) (fun _ => (1 : ℝ≥0)) A.val (z +ᵥ C.val)
    simp only [NNReal.coe_one, Complex.ofReal_one, mul_one] at h1 ⊢
    rw [h1, Auxiliary2975.PositiveTwoContactKernelAndBoundary.shifted C z]
    exact marked_one_eq_contact L β A (Auxiliary77.shift C z)
  simp only [NNReal.coe_one, Complex.ofReal_one, mul_one] at hk ⊢
  rw [hk, div_eq_inv_mul]

private theorem contactAtom_shift (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ≥0)
    (A E C : Finset Site) (z : Site) :
    (∑' l, ∑' r, Auxiliary170.J L β (z +ᵥ A) (z +ᵥ E) (z +ᵥ C) t l r) =
      ∑' l, ∑' r, Auxiliary170.J L β A E C t l r := by
  rw [← Auxiliary170.image_eq_vadd, ← Auxiliary170.image_eq_vadd, ← Auxiliary170.image_eq_vadd]
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (D B : Finset Site) (v : Site × Site) :
      Auxiliary170.edgeWeight L (D.image (·+z)) (B.image (·+z)) (e v) = Auxiliary170.edgeWeight L D B v := by
    simp [Auxiliary170.edgeWeight,e]
  unfold Auxiliary170.J
  rw [hedge, hedge, ← Finset.image_union]
  congr 1
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp (Auxiliary170.measurable_offTest ..)]
  exact lintegral_congr (fun ω => Auxiliary170.offTest_shift ..)

private theorem shapeBlock_shift {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ δ : UnitAddTorus (Fin 6)) (f : Finset Site → ℂ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1)
    {d : ℝ≥0∞} (hd : d ≠ ⊤) (hbnd : ∀ E, ‖f E‖ₑ ≤ d)
    (hcov : ∀ E (z : Site), f (z +ᵥ E) = mFourier z δ * f E) (A C : Auxiliary170.Shape) (s r : Site) :
    shapeBlock L β θ f t (Auxiliary77.shift A s) (Auxiliary77.shift C r) =
      (mFourier s (δ + θ) * mFourier (-r) θ) * shapeBlock L β θ f t A C := by
  let g : ContactMultiplier := fun η E x y => finLift f E * (t (pivotalDist η x y) : ℂ)
  have he (A C : Finset Site) : markedContactKernel L β g A C =
      ∑' E : Finset Site, f E * ((∑' l, ∑' r, Auxiliary170.J L β A E C t l r).toReal : ℂ) :=
    marked_kernel_shape_sum hL hb A C t ht 0 f d hd (fun E => by
      simpa only [Auxiliary170.volumeMark, pow_zero, ENNReal.ofReal_one, mul_one] using hbnd E)
  have hshift (A C : Finset Site) (z : Site) : markedContactKernel L β g (z +ᵥ A) (z +ᵥ C) =
      mFourier z δ * markedContactKernel L β g A C := by
    rw [he, he, ← tsum_mul_left, ← (Auxiliary93.translate z).tsum_eq]
    refine tsum_congr fun E => ?_
    rw [Auxiliary93.translate_apply, Auxiliary170.image_eq_vadd, hcov, contactAtom_shift]
    exact mul_assoc ..
  simp only [shapeBlock, ← Auxiliary2975.PositiveTwoContactKernelAndBoundary.shifted, Finset.card_vadd_finset, ← tsum_mul_left]
  rw [← (Equiv.addRight (s-r)).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, mFourier_add, ← add_vadd]
  rw [show z + (s-r) + r = s + z by abel, add_vadd]
  change mFourier z θ * mFourier (s-r) θ * markedContactKernel L β g (s +ᵥ A.val)
    (s +ᵥ (z +ᵥ C.val)) / _ = _
  rw [hshift, Auxiliary2984.TwoFrequencyMarkedCycleProfile.char_add, sub_eq_add_neg, mFourier_add]
  ring

private noncomputable def phaseWord {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (i : Fin (2*m))
    (k : UnitAddTorus (Fin 6)) (t : Fin m → ℕ → ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (p : UnitAddTorus (Fin 6)) : ℂ :=
  ∑' A : Fin m → Auxiliary170.Shape, ∏ j, ∑' E, rowLabel i k j (A j).val E * ∑' z,
      ((coefficient L β t fe fo (fun q => (A q,E)) j z).toReal : ℂ) *
        mFourier z (if j ∈ Finset.Iio (Auxiliary170.half i) then p+k else p)

private noncomputable def phaseKernel {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (i : Fin (2*m))
    (k : UnitAddTorus (Fin 6)) (t : Fin m → ℕ → ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (p : UnitAddTorus (Fin 6)) (j : Fin m) (A C : Auxiliary170.Shape) : ℂ :=
  (fe j A.val).toReal *
    (if j = 0 then conj (fourierMark k A.val) else 1) *
    (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = false then fourierMark k A.val else 1) *
    ∑' z, mFourier z (if j ∈ Finset.Iio (Auxiliary170.half i) then p + k else p) *
      markedContactKernel L β (fun η E x y => finLift (fun D => (fo j D).toReal *
        (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true then fourierMark k D else 1)) E *
          (t j (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

private theorem phaseWord_eq_trace {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin (2*m)) (k : UnitAddTorus (Fin 6))
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1)
    (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C)) (hw : Summable (Auxiliary170.word L β a b t 0))
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (he : ∀ j A, fe j A ≤ fullAt L β a j A)
    (ho : ∀ j A, fo j A ≤ fullAt L β b j A) (p : UnitAddTorus (Fin 6)) :
    phaseWord L β i k t fe fo p = ∑' A : Fin m → Auxiliary170.Shape,
      ∏ j, ((Auxiliary170.prob L β (A j)).toReal : ℂ) * phaseKernel L β i k t fe fo p j (A j) (A (j+1)) := by
  classical
  obtain ⟨hrow,_⟩ := open_q hL hb a b t ht hs hw
  refine tsum_congr fun A => Finset.prod_congr rfl fun j _ => ?_
  let C := A (j+1)
  let θ := if j ∈ Finset.Iio (Auxiliary170.half i) then p+k else p
  let c (E : Finset Site) z := coefficient L β t fe fo (fun q => (A q,E)) j z
  let f (E : Finset Site) : ℂ := (fo j E).toReal *
    (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true then fourierMark k E else 1)
  let g : ℂ := (if j = 0 then conj (fourierMark k (A j).val) else 1) *
    (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = false then fourierMark k (A j).val else 1)
  let l (E : Finset Site) := rowLabel i k j (A j).val E
  have hl E : ‖l E‖ ≤ 1 := by
    unfold l rowLabel
    rw [norm_mul]
    have h₁ : ‖if j = 0 then conj (fourierMark k (A j).val) else 1‖ ≤ 1 := by
      split_ifs <;> simp only [norm_one, Complex.norm_conj] <;> first | exact le_rfl | exact Auxiliary265.norm_fourierMark_le ..
    apply (mul_le_of_le_one_right (norm_nonneg _) _).trans h₁
    split_ifs <;> first | exact Auxiliary265.norm_fourierMark_le .. | simp
  have hf E : ‖f E‖ₑ ≤ Auxiliary170.volumeMark L β (b j) E := by
    unfold f
    rw [eNorm_mul, Auxiliary93.enorm_real _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ho j E))]
    refine (mul_le_of_le_one_right' ?_).trans (ho j E)
    split_ifs
    · rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Auxiliary265.norm_fourierMark_le k E)
    · simp
  have hc E z : c E z ≤ coefficient L β t (fullAt L β a) (fullAt L β b) (fun q => (A q,E)) j z := by
    unfold c coefficient
    split_ifs
    · exact ENNReal.div_le_div_right
        (ENNReal.div_le_div_right (mul_le_mul_right (mul_le_mul' (he ..) (ho ..)) _) _) _
    · exact le_rfl
  have hcfin : (∑' x : Finset Site × Site, c x.1 x.2) ≠ ⊤ := by
    rw [tsum_prod', tsum_comm]
    exact ne_top_of_le_ne_top (hrow A j) (tsum_le_tsum fun z =>
      (tsum_le_tsum fun E => hc E z).trans_eq (row_total a b t A j z))
  let term (E : Finset Site) (z : Site) := l E * (((c E z).toReal : ℂ) * mFourier z θ)
  have hterm : Summable (fun x : Finset Site × Site => term x.1 x.2) := by
    apply (ENNReal.summable_toReal hcfin).of_norm_bounded
    intro x
    simp only [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Auxiliary77.phase_norm, mul_one]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hl _)
  have hcE z : (∑' E, term E z) =
      ((Auxiliary170.prob L β (A j)).toReal : ℂ) * (fe j (A j).val).toReal * g *
        (mFourier z θ * markedContactKernel L β (fun η E x y =>
          finLift f E * (t j (pivotalDist η x y) : ℂ)) (A j).val (z +ᵥ C.val) /
            ((flowG L β ^ 2 * chiReal L β * (A j).val.card * C.val.card : ℝ) : ℂ)) := by
    rw [marked_kernel_shape_sum hL hb _ _ _ (ht j) _ f 1 ENNReal.one_ne_top (by simpa using hf)]
    simp only [div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun E => ?_
    have hl' : l E * ((fo j E).toReal : ℂ) = g * f E := by
      cases hodd : (ContactGraph.cycle m).odd i <;> by_cases hj : j = Auxiliary170.half i <;>
        simp [l, rowLabel, g, f, hj, hodd]; ring
    calc
      _ = ((Auxiliary170.prob L β (A j)).toReal : ℂ) * (fe j (A j).val).toReal *
          (l E * ((fo j E).toReal : ℂ)) * (mFourier z θ *
            ((∑' l, ∑' r, Auxiliary170.J L β (A j).val E (z +ᵥ C.val) (t j) l r).toReal : ℂ) /
            ((flowG L β ^ 2 * chiReal L β * (A j).val.card * C.val.card : ℝ) : ℂ)) := by
        simp only [term, c, coefficient, Auxiliary170.prob, rowFactor, Auxiliary93.rootProb_eq, div_eq_mul_inv,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)]
        split_ifs <;> try simp only [ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero, zero_mul]
        rw [← chiReal_coe L β]
        dsimp only [C]
        simp only [ENNReal.toReal_mul, Complex.ofReal_mul]
        push_cast
        have hA : ((A j).val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (A j).property.card_ne_zero
        have hC : (C.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.property.card_ne_zero
        have hG : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast (Auxiliary243.flowG_pos hL hb).ne'
        have hχ : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast
          (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).ne'
        field_simp
      _ = _ := by rw [hl']; simp only [div_eq_mul_inv]; ac_rfl
  calc
    _ = ∑' E, ∑' z, term E z := tsum_congr fun E => by simp only [term, ← tsum_mul_left]; rfl
    _ = ∑' z, ∑' E, term E z := (hterm.tsum_comm' (fun E => hterm.prod_factor E)
      (fun z => hterm.prod_symm.prod_factor z)).symm
    _ = _ := by simp only [hcE, tsum_mul_left, phaseKernel, f, g, θ, C, mul_assoc]

private theorem phaseWord_integral {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β) (i : Fin (2*m)) (k : UnitAddTorus (Fin 6))
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1)
    (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C)) (hw : Summable (Auxiliary170.word L β a b t 0))
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (he : ∀ j A, fe j A ≤ fullAt L β a j A)
    (ho : ∀ j A, fo j A ≤ fullAt L β b j A)
    (hei : ∀ j A (z : Site), fe j (z +ᵥ A) = fe j A) (hoi : ∀ j A (z : Site), fo j (z +ᵥ A) = fo j A)
    (hf : (∑' A, massWeight L β 0 t fe fo A) ≠ ⊤) :
    Continuous (phaseWord L β i k t fe fo) ∧ wtPhase 0 i k (massWeight L β 0 t fe fo) = (∫ p, phaseWord L β i k t fe fo p ∂nuMeasure L β) / (continuumC4 : ℂ) := by
  classical
  obtain ⟨_,htot⟩ := open_q hL hb a b t ht hs hw
  let c := coefficient L β t fe fo
  let U := ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let arc := Finset.Iio (Auxiliary170.half i)
  let g (A : Fin m → PairShape) := rowPhase i k (fun j => (A j).1.val, fun j => (A j).2)
  have hgr (A) : ‖g A‖ ≤ 1 := by
    dsimp only [g,rowPhase]
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le ..)).trans (Auxiliary265.norm_fourierMark_le ..)
  have htot' := ENNReal.summable_toReal (open_mass a b t fe fo he ho htot)
  have hprod (A : Fin m → PairShape) (d : Fin m → Site) :
      (∏ j, ((c A j (d j)).toReal : ℂ)) = (((∏ j, c A j (d j)).toReal : ℝ) : ℂ) := by
    simp only [ENNReal.toReal_prod, Complex.ofReal_prod]
  let P (x : (Fin m → PairShape) × (Fin m → Site)) := g x.1 * ∏ j, ((c x.1 j (x.2 j)).toReal : ℂ)
  have hsum : Summable (fun x => ‖P x‖) := by
    apply htot'.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    dsimp only [P]
    rw [norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hgr _)
  obtain ⟨hsumRow,hcont,hi⟩ := shifted_inversion (fun A j z => ((c A j z).toReal : ℂ)) g arc k hsum
  let H (p : UnitAddTorus (Fin 6)) (B : Fin m → PairShape) j :=
    ∑' z, ((c B j z).toReal : ℂ) * mFourier z (if j ∈ arc then p+k else p)
  have hfold p : phaseWord L β i k t fe fo p = ∑' B, g B * ∏ j, H p B j := by
    let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Auxiliary170.Shape) (fun _ => Finset Site)
    let f (A : Fin m → Auxiliary170.Shape) j (E : Finset Site) := rowLabel i k j (A j).val E * H p (fun q => (A q,E)) j
    let G (B : Fin m → PairShape) := ∏ j, f (fun q => (B q).1) j (B j).2
    have he (B : Fin m → PairShape) : g B * ∏ j, H p B j = G B := by
      dsimp only [G,g,f]
      have hlocal (j) : H p (fun q => ((B q).1,(B j).2)) j = H p B j := rfl
      simp only [hlocal,Finset.prod_mul_distrib]
      rw [← label_product]
    have hsG : Summable G := (hsumRow p).congr he
    have hsE := e.symm.summable_iff.mpr hsG
    have hgu A : Summable (fun E : Fin m → Finset Site => 1 * ∏ j, f A j (E j)) :=
      (hsE.prod_factor A).congr (fun _ => (one_mul _).symm)
    calc
      _ = ∑' A, ∑' E, G (e.symm (A,E)) := tsum_congr fun A =>
        (by
          change (∏ j, ∑' E, f A j E) = ∑' E : Fin m → Finset Site, ∏ j, f A j (E j)
          simpa only [one_mul] using (tsum_product (f A) 1 (hgu A)).symm)
      _ = ∑' B, G B := ((hsE.tsum_prod' fun A => hsE.prod_factor A).symm).trans (e.symm.tsum_eq G)
      _ = _ := (tsum_congr he).symm
  refine ⟨(funext hfold) ▸ hcont, ?_⟩
  let F (x : (Fin m → PairShape) × (Fin m → Site)) := P x * mFourier (location x.2 (Auxiliary170.half i)) k
  have hF : Summable F := hsum.of_norm_bounded fun x => by simp [F]
  let incl (x : (Fin m → PairShape) × Closed m) : (Fin m → PairShape) × (Fin m → Site) := (x.1,x.2.val)
  have hinc : Function.Injective incl := by
    rintro ⟨A,d⟩ ⟨B,e⟩ h
    exact Prod.ext (congrArg (fun x : (Fin m → PairShape) × (Fin m → Site) => x.1) h)
      (Subtype.ext (congrArg (fun x : (Fin m → PairShape) × (Fin m → Site) => x.2) h))
  have hh := hF.comp_injective hinc
  let D := ENNReal.ofReal ((flowG L β * chiReal L β)^2)
  have hscale := trace_scale (m := m) hL hb hβ
  rw [nuMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,funext hfold,hi,
    show ∀ v : ℂ, (corrLength L β ^ 6 : ℝ) * v / (continuumC4 : ℂ) = (((D^m/U).toReal : ℝ) : ℂ) * v from
      fun v => by rw [hscale]; push_cast; ring, ← tsum_mul_left]
  rw [rephased_sum L β i k t fe fo hei hoi hf]
  let S : ℂ := (D^m/U).toReal
  calc
    _ = S * ∑' x, F (incl x) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [scale_product hL hb]
      simp only [S,D,U,F,incl,P,g,hprod,ENNReal.toReal_div,ENNReal.toReal_mul,Complex.ofReal_div,Complex.ofReal_mul]; ring
    _ = S * ∑' A, ∑' d : Closed m, F (A,d.1) := congrArg (S * ·) (hh.tsum_prod' (fun A => hh.prod_factor A))
    _ = _ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun A => congrArg (S * ·) ?_
      refine (tsum_subtype {d : Fin m → Site | ∑ j, d j = 0} (fun d => F (A,d))).trans ?_
      refine tsum_congr fun d => ?_
      by_cases hd : ∑ j, d j = 0 <;> simp [hd,F,P,location,arc]

end Auxiliary2984.TwoFrequencyMarkedCycleProfile
end Z6
