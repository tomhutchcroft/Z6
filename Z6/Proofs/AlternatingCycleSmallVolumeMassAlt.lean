module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.FourierVarianceThresholds

/-! # Small alternating clusters -/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary170 Auxiliary1034

private theorem aux29_energy_scale {B B' c x G : ℝ} (hB' : 0 ≤ B') (hB : B' ≤ B)
    (hc : 0 < c) (hx : 0 < x) (hx₁ : x ≤ 1) (hG : c * x ≤ G) :
    B' * G ^ (-(3 : ℤ)) ≤ (Real.sqrt (B * c⁻¹ ^ 3) * x ^ (-2 : ℝ)) ^ 2 := by
  have hB₀ : 0 ≤ B := hB'.trans hB
  have hG' : 0 < G := (mul_pos hc hx).trans_le hG
  have hinv : G⁻¹ ≤ c⁻¹ * x⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc hx) hG
  have hxinv : 1 ≤ x⁻¹ := by simpa using inv_anti₀ hx hx₁
  rw [zpow_neg, zpow_ofNat, ← inv_pow, Real.rpow_neg hx.le, Real.rpow_two, ← inv_pow,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B * c⁻¹ ^ 3), ← pow_mul]
  calc
    _ ≤ B * (c⁻¹ * x⁻¹) ^ 3 :=
      mul_le_mul hB (pow_le_pow_left₀ (inv_nonneg.mpr hG'.le) hinv _) (by positivity)
        (hB'.trans hB)
    _ = (B * c⁻¹ ^ 3) * (x⁻¹)^3 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxinv (by decide)) (by positivity)

private theorem aux29_tail_scale {x ν D C : ℝ} {Q n : ℕ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hQ : 1 ≤ ν * Q - 2 * n) :
    x ^ (ν * Q) * ((D * x ^ (-2 : ℝ))^n * C) ≤ D^n * C * x := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
  calc
    _ = (D^n * C) * (x ^ (ν * Q) * x ^ ((-2 : ℝ) * n)) := by ring
    _ = (D^n * C) * x ^ (ν * Q - 2 * n) := by rw [← Real.rpow_add hx]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx₁ hQ) (by positivity)

private theorem aux29_site_products {m : ℕ} (j : Fin m) (A : Tuple m) (f : Finset Site → ℝ≥0∞) :
    (∏ i : Fin (2*m), if (ContactGraph.cycle m).odd i then 1 else if half i = j then f (A i) else 1) =
        f (A (even j)) ∧
      (∏ i : Fin (2*m), if (ContactGraph.cycle m).odd i then (if half i = j then f (A i) else 1) else 1) =
        f (A (odd j)) := by
  constructor
  · rw [← Fintype.prod_ite_eq' (even j) (fun i => f (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (split_test j i).1
    by_cases hi : (ContactGraph.cycle m).odd i = true
    · rw [ite_eq_left hi] at h ⊢
      rw [ite_eq_right (fun hj => h.mpr hj)]
    · rw [ite_eq_right hi] at h ⊢
      by_cases hj : half i = j
      · rw [ite_eq_left hj, ite_eq_left (h.mp hj)]
      · rw [ite_eq_right hj, ite_eq_right (fun he => hj (h.mpr he))]
  · rw [← Fintype.prod_ite_eq' (odd j) (fun i => f (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (split_test j i).2
    by_cases hi : (ContactGraph.cycle m).odd i = true
    · rw [ite_eq_left hi] at h ⊢
      by_cases hj : half i = j
      · rw [ite_eq_left hj, ite_eq_left (h.mp hj)]
      · rw [ite_eq_right hj, ite_eq_right (fun he => hj (h.mpr he))]
    · rw [ite_eq_right hi] at h ⊢
      rw [ite_eq_right (fun hj => h.mpr hj)]

private theorem aux29_unmarked_normalized {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) :
    vol (m := m) L β 0 0 = normalizedMass (m := m) L β (fun _ => ∏ i : Fin (2*m),
      if (ContactGraph.cycle m).odd i then (1 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) else 1) := by
  have h : (fun _ : Fin (2*m) => volumeMark L β 0) = fun _ _ => 1 := by
    funext i A
    simp [volumeMark]
  simpa only [vol, degrees, Pi.zero_apply, ite_self, h, ENNReal.coe_one, mul_one]
    using (normalized_prod (m := m) L β (fun _ _ => 1)).symm

private theorem aux29_bound_site_moment {m k : ℕ} [NeZero m] [NeZero (k+k)] (hm : k+k+2 ≤ m)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ} (hD : 0 ≤ D) {q : ℕ} (hzero : Bounds L β 0 0 D)
    (heven : Bounds L β q 0 D) (hodd : Bounds L β 0 q D) (i : Fin (2*m)) :
    normalizedMass L β (fun A => volumeMark L β q (A i)) ≤
      ENNReal.ofReal (D^(m-(k+k))) * vol (m := k+k) L β 0 0 := by
  let F (j : Fin (2*m)) := normalizedMass L β (fun A => volumeMark L β q (A j))
  have hs : spike (half i) 0 = 0 := by funext j; simp [spike]
  rcases site_parity i with hi | hi
  · calc
      F i = F (even (half i)) := congrArg F hi
      _ = vol L β (spike (half i) q) 0 := (marked_site L β q (half i)).1.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := q) (b := 0) hm hL hb (half i) hD hzero heven
  · calc
      F i = F (odd (half i)) := congrArg F hi
      _ = vol L β 0 (spike (half i) q) := (marked_site L β q (half i)).2.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := 0) (b := q) hm hL hb (half i) hD hzero hodd

-- For a positive number of marks, a high moment of the largest volume bounds the tail.
private theorem aux29_cap_estimate {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (hn : ∑ i, a i ≤ 4)
    {x ν : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hν : 0 ≤ ν) (Q : ℕ)
    {Ctail : ℝ}
    (hTail : 0 < ∑ i, a i → ∀ i : Fin (2*m),
      ENNReal.ofReal (x ^ (ν*Q)) * normalizedMass L β (fun A => volumeMark L β (Q+4) (A i)) ≤
        ENNReal.ofReal (Ctail * x))
    (F : Tuple m → ℝ≥0∞) (f : Finset Site → ℝ≥0∞) (U : ℝ≥0∞)
    (hF : ∀ A, F A ≤ 1 ∧ F A ≤ ∑ i, f (A i))
    (hf : ∀ i : Fin (2*m), normalizedMass L β (fun A => f (A i)) ≤ U) :
    normalizedMass L β (fun A => marks L β a A * F A) ≤
      ENNReal.ofReal (x ^ (-4*ν)) * ((2*m : ℕ) * U) + ENNReal.ofReal ((↑(2*m : ℕ) : ℝ) * Ctail * x) := by
  let V := fun (i : Fin (2*m)) (A : Tuple m) => f (A i)
  have hsum : (∑ i, normalizedMass L β (V i)) ≤ (2*m : ℕ) * U := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*m)))) (fun i _ => hf i)
  by_cases ha₀ : ∑ i, a i = 0
  · have hzeroMark (A : Tuple m) : marks L β a A = 1 := by
      have ha' : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq ha₀)
      simp [marks, ha', volumeMark]
    refine (normalized_le L β _ (ENNReal.ofReal (x ^ (-4*ν))) 0 V (fun _ _ => 0) (fun A => ?_)).trans ?_
    · rw [hzeroMark, one_mul, zero_mul, add_zero]
      exact (hF A).2.trans (le_mul_of_one_le_left' (by
        simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx₁ (by linarith : -4 * ν ≤ 0))))
    · simp only [zero_mul, add_zero]
      exact le_add_right (mul_le_mul_right hsum _)
  · let W := fun (i : Fin (2*m)) (A : Tuple m) => volumeMark L β (Q+4) (A i)
    refine (normalized_le L β _ (ENNReal.ofReal (x ^ (-4*ν))) (ENNReal.ofReal (x ^ (ν*Q)))
      V W (fun A => ?_)).trans (add_le_add (mul_le_mul_right hsum _) ?_)
    · exact capped_product a hn (fun i => normalizedVolume L β (A i))
        (fun _ => div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        hx hx₁ hν Q (F A) (V · A) (hF A).1 (hF A).2
    · rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i : Fin (2*m), ENNReal.ofReal (Ctail * x) :=
          Finset.sum_le_sum fun i _ => hTail (Nat.pos_of_ne_zero ha₀) i
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg (2*m)), ENNReal.ofReal_natCast]

/-- The even and odd mark lists together are the degree list of the cycle. Each odd cluster is sampled
off its two neighbouring even shapes.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem alternating_cycle_small_volume_mass_of_inputs
    (h_alternating_volume_block_hilbert_schmidt : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (a b c : ℕ) (r : ℕ), 18 ≤ r → Even r →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (h_alternating_small_seed_scale : ∀ (γ : ℝ) (_hγ : 0 < γ) (_htr : γ ≤ 2e-6)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let p := volumeBiased L β (fun A =>
          if normalizedVolume L β A < lam ^ γ then 1 else 0)
        ∃ βy : ℝ≥0, βy < β ∧
          chiReal L βy / chiReal L β = flowB L β * lam ^ (γ / 2) ∧
          ((β : ℝ) - βy) * Real.sqrt (lam ^ γ * zetaReal L β) ≤ 2 ∧
          p ≤ ENNReal.ofReal (C * chiReal L βy / chiReal L β) ∧
          C * chiReal L βy / chiReal L β ≤ C * M * lam ^ (γ / 2))
    (m : ℕ) [NeZero m] (a : Fin (2 * m) → ℕ) (ha : ∀ i, a i ≤ 2) (hn : (∑ i, a i) ≤ 4)
    (hr : 4 * (∑ i, a i) + 1408 ≤ 2 * m) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 2e-6) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        exposureSum L β graph root
          (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
            clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
            else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
          (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
            else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ ∧
        exposureIe L β graph root a
            (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0) ≤
          C * flowLambda L β ^ (γ / 8) := by
  classical
  have _hunused := ha
  have _hunused' := hδ
  let ν := γ / 40
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨Q, hQ⟩ := exists_nat_ge ((2 * (m : ℝ) + 1) / ν)
  have hQ' := (div_le_iff₀ hν).mp hQ
  let q := Q + 4
  have hr' : 1408 ≤ 2 * m := by omega
  have : NeZero 704 := ⟨by decide⟩
  have : NeZero (352 + 352) := ⟨by decide⟩
  obtain ⟨τ₁, hτ₁, P⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τt, hτt, Pt⟩ := h_alternating_marked_trace_profiles m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, Pb⟩ := h_alternating_marked_trace_profiles 704 inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ (min τt τb), lt_min hτ₁ (lt_min hτt hτb), ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile
  have hτ₁' : τe ≤ τ₁ := hτ.trans (min_le_left _ _)
  have hτt' : τe ≤ τt := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτb' : τe ≤ τb := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have P₁ := P τe hτe hτ₁' 0 0 0 (2*m) (by omega) (even_two_mul m) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  have P₂ := P τe hτe hτ₁' q 0 0 (2*m) (by omega) (even_two_mul m) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  have P₃ := P τe hτe hτ₁' 0 q 0 (2*m) (by omega) (even_two_mul m) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₁, hC₁, L₁, H₁⟩ := P₁
  obtain ⟨C₂, hC₂, L₂, H₂⟩ := P₂
  obtain ⟨C₃, hC₃, L₃, H₃⟩ := P₃
  obtain ⟨Ct, hCt, Lt, Ht⟩ := Pt τe hτe hτt' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hprofile
  obtain ⟨Cb', hCb, Lb, Hb⟩ := Pb τe hτe hτb' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hprofile
  obtain ⟨Cs, hCs, Ls, Hs⟩ := h_alternating_small_seed_scale γ hγ hγ' δ M c₀ K K' hc₀ hc₁
  obtain ⟨c, hc, Lg, Hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  obtain ⟨Lj, Hj⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let B := C₁ + C₂ + C₃
  let D₀ := Real.sqrt (B * c⁻¹ ^ 3)
  have hD₀ : 0 ≤ D₀ := Real.sqrt_nonneg _
  let J := Cs * max M 1
  have hJ : 0 ≤ J := mul_nonneg hCs.le (zero_le_one.trans (le_max_right _ _))
  let Ccut := Ct * (J + 1)
  let Ctail := D₀^(m-704) * (2 * Cb')
  have hcut : 0 < Ccut := by dsimp [Ccut]; positivity
  have htail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  let N : ℝ := (2 * m : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < 2*m by omega)
  refine ⟨N * (Ccut + Ctail), by positivity, 1 + L₁ + L₂ + L₃ + Lt + Lb + Ls + Lg + Lj, ?_⟩
  intro L hL T H β hb hs hT
  have hL' : 1 ≤ L := by omega
  dsimp only
  let x := flowLambda L β
  obtain ⟨hbhalf, hxbound⟩ := Auxiliary269.lambda_le_of_stopped hL' H.1 hb hs hT
  have hx : 0 < x := flowLambda_pos hL' (by linarith) (by simpa using hb)
  have hx₁ : x ≤ 1 := hxbound.trans (Hj L (by omega) hL')
  obtain ⟨b₀, hb₀half, hb₀β, hb₀time⟩ := Auxiliary269.exists_entry_time hL' hb hs
  let β₀ : ℝ≥0 := ⟨b₀, by linarith⟩
  have hb₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := by
    exact (ENNReal.coe_le_coe.mpr (show β₀ ≤ β from NNReal.coe_le_coe.mp hb₀β)).trans_lt hb
  have hG : c * x ≤ flowG L β := by
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans (Hg L (by omega) T H.1 β₀ hb₀ hb₀time β hb hs hT).2.2
    have h := Real.rpow_le_rpow_of_exponent_ge hx hx₁ (show (0.287 : ℝ) ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using h
  let D := D₀ * x ^ (-2 : ℝ)
  have hD : 0 ≤ D := mul_nonneg hD₀ (Real.rpow_nonneg hx.le _)
  have mkBounds (u v : ℕ) (C : ℝ) (hC : 0 ≤ C) (hCB : C ≤ B)
      (h : ∀ θ, (∀ A P, Summable (term L β θ v (fun _ => 1) A P)) ∧
        energy L β (kernel L β u v (fun _ => 1) θ) ≤
          ENNReal.ofReal (C * flowG L β ^ (-(3 : ℤ)))) : Bounds L β u v D := by
    exact ⟨(h 0).1, fun θ => (h θ).2.trans (ENNReal.ofReal_le_ofReal (aux29_energy_scale hC hCB hc hx hx₁ hG))⟩
  have hzero : Bounds L β 0 0 D := by
    apply mkBounds 0 0 C₁ hC₁.le (by dsimp [B]; linarith)
    intro θ
    have h := (H₁ L (by omega) T H β hb hs hT).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun A P => (h.1 A P).1, by
      simpa only [energy, kernel, term, pow_zero, mul_one] using h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  have heven : Bounds L β q 0 D := by
    apply mkBounds q 0 C₂ hC₂.le (by dsimp [B]; linarith)
    intro θ
    have h := (H₂ L (by omega) T H β hb hs hT).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun A P => (h.1 A P).1, by
      simpa only [energy, kernel, term, pow_zero, mul_one] using h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  have hodd : Bounds L β 0 q D := by
    apply mkBounds 0 q C₃ hC₃.le (by dsimp [B]; linarith)
    intro θ
    have h := (H₃ L (by omega) T H β hb hs hT).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun A P => (h.1 A P).1, by
      simpa only [energy, kernel, term, pow_zero, mul_one, one_mul] using h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  have hprob : (∑' A : Shape, prob L β A) = 1 := by
    simpa only [prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
  have herr : x ^ (0.000002 : ℝ) ≤ 1 :=
    Real.rpow_le_one hx.le hx₁ (by norm_num)
  -- The constant shape test bounds the unmarked rank 1408 trace.
  have hbase : vol (m := 704) L β 0 0 ≤ ENNReal.ofReal (2 * Cb') := by
    have h := (Hb L (by omega) T H β hb hs hT).2 (by decide) 0 (fun _ => 1)
      (fun _ => le_rfl) (fun _ _ => rfl)
    refine le_trans ?_ (show ENNReal.ofReal Cb' * ((∑' A : Shape, prob L β A) +
        ENNReal.ofReal (x ^ (0.000002 : ℝ))) ≤ _ from ?_)
    · have hh := h.1
      simp only [ite_self, mul_one] at hh
      change normalizedMass (m := 704) L β (fun _ => ∏ i : Fin (2*704),
          if (ContactGraph.cycle 704).odd i then (1 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) else 1) ≤ _ at hh
      exact (aux29_unmarked_normalized (m := 704) L β).le.trans hh
    · rw [hprob, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hx.le _),
        ← ENNReal.ofReal_mul hCb.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hsite (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ 1)
      (hshift : ∀ A (t : Site), f (t +ᵥ A) = f A) (i : Fin (2*m)) :
      normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal Ct *
        ((∑' A : Shape, prob L β A * f A.val) + ENNReal.ofReal (x ^ (0.000002 : ℝ))) := by
    obtain ho | ho := site_parity i
    · rw [ho]
      have h := ((Ht L (by omega) T H β hb hs hT).2 hr' (half i) f hf hshift).1
      change normalizedMass L β (fun A => ∏ k : Fin (2*m), if (ContactGraph.cycle m).odd k then
        (1 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) else (if half k = half i then f else fun _ => 1) (A k)) ≤ _ at h
      simp only [ENNReal.coe_one, mul_one, ite_apply, (aux29_site_products (half i) _ f).1] at h
      exact h
    · rw [ho]
      have h := ((Ht L (by omega) T H β hb hs hT).2 hr' (half i) f hf hshift).2
      change normalizedMass L β (fun A => ∏ k : Fin (2*m), if (ContactGraph.cycle m).odd k then
        (if half k = half i then f else fun _ => 1) (A k) * ((1 : ℝ≥0) : ℝ≥0∞) else 1) ≤ _ at h
      simp only [ENNReal.coe_one, mul_one, ite_apply, (aux29_site_products (half i) _ f).2] at h
      exact h
  have hScaledTail (haPos : 0 < ∑ i, a i) (i : Fin (2*m)) :
      ENNReal.ofReal (x ^ (ν * Q)) * normalizedMass L β (fun A => volumeMark L β q (A i)) ≤
        ENNReal.ofReal (Ctail * x) := by
    have hm : 352+352+2 ≤ m := by omega
    have hw := aux29_bound_site_moment (k := 352) hm hL' hb hD hzero heven hodd i
    have hQN : 1 ≤ ν * Q - 2 * (↑(m - 704) : ℝ) := by
      have hle : (↑(m - 704) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 704
      linarith
    have hcoef : normalizedMass L β (fun A => volumeMark L β q (A i)) ≤
        ENNReal.ofReal (D^(m-704) * (2*Cb')) := hw.trans (by
      rw [ENNReal.ofReal_mul (pow_nonneg hD _)]
      exact mul_le_mul_right hbase _)
    refine (mul_le_mul_right hcoef _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    exact ENNReal.ofReal_le_ofReal (aux29_tail_scale hx hx₁ hD₀ (by positivity) hQN)
  have hest := aux29_cap_estimate L β a hn hx hx₁ hν.le Q hScaledTail
  have hden := denom_pos hL' hb hx a
  have heq (F : Tuple m → ℝ≥0∞) :
      exposureIe L β (ContactGraph.cycle m) (even 0) a (fun _ A _ _ => F A) =
        (normalizedMass L β (fun A => marks L β a A * F A)).toReal := by
    rw [ie_eq, ← normalized_marks hb, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le]
  constructor
  · change total L β a (fun _ => 1) < ⊤
    have hu := hsite (fun _ => 1) (fun _ => le_rfl) (fun _ _ => rfl) (even 0)
    have hfin := hest (fun _ => 1) (fun _ => 1)
      (ENNReal.ofReal Ct * (1 + ENNReal.ofReal (x ^ (0.000002 : ℝ))))
      (fun _ => ⟨le_rfl, Finset.single_le_sum (f := fun _ => (1 : ℝ≥0∞)) (fun _ _ => zero_le)
        (Finset.mem_univ (even (0 : Fin m)))⟩) (fun _ => by simpa only [mul_one, hprob] using hu)
    have htop := hfin.trans_lt (ENNReal.add_lt_top.mpr ⟨by finiteness, ENNReal.ofReal_lt_top⟩)
    rw [← normalized_marks hb] at htop
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at htop
    exact lt_irrefl _ htop
  · let f (A : Finset Site) : ℝ≥0∞ := if normalizedVolume L β A < x ^ γ then 1 else 0
    let F (A : Tuple m) : ℝ≥0∞ := if ∃ i, normalizedVolume L β (A i) < x ^ γ then 1 else 0
    obtain ⟨_, _, _, _, hp, hp'⟩ := Hs L (by omega) T H.1 β hb hs hT
    have hprobSmall : ∑' A : Shape, prob L β A * f A.val ≤ ENNReal.ofReal (J * x ^ (γ/2)) := by
      have hp'' := hp.trans (ENNReal.ofReal_le_ofReal hp')
      rw [prob_eval hb] at hp''
      refine hp''.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hCs.le) (Real.rpow_nonneg hx.le _)
    have hshift (A : Finset Site) (t : Site) : f (t +ᵥ A) = f A := by
      simp only [f, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ← image_eq_vadd,
        Finset.card_image_of_injective _ (add_left_injective t)]
    have hF (A : Tuple m) : F A ≤ 1 ∧ F A ≤ ∑ i, f (A i) := by
      by_cases h : ∃ i, normalizedVolume L β (A i) < x ^ γ
      · have hFA : F A = 1 := ite_eq_left h
        obtain ⟨i, hi⟩ := h
        have he : f (A i) = 1 := by simp [f, hi]
        refine ⟨hFA.le, ?_⟩
        rw [hFA, ← he]
        exact Finset.single_le_sum (f := fun j => f (A j)) (fun _ _ => zero_le) (Finset.mem_univ i)
      · simp [F, h]
    have hsbound (i : Fin (2*m)) :
        normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal (Ccut * x ^ (γ/2)) := by
      refine (hsite f (fun A => by unfold f; split_ifs <;> simp) hshift i).trans ?_
      have htailExp := Real.rpow_le_rpow_of_exponent_ge hx hx₁ (show γ/2 ≤ 0.000002 by linarith)
      refine (mul_le_mul_right (add_le_add hprobSmall (ENNReal.ofReal_le_ofReal htailExp)) _).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg hx.le _), ← ENNReal.ofReal_mul hCt.le]
      congr 1
      dsimp [Ccut]
      ring
    change exposureIe L β (ContactGraph.cycle m) (even 0) a (fun _ A _ _ => F A) ≤ _
    rw [heq]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine (hest F f _ hF hsbound).trans ?_
    have hcast : (((2*m : ℕ) : ℝ≥0∞)) = ENNReal.ofReal N := by simp [N]
    rw [hcast, ← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = N * Ccut * x ^ (γ/2 - 4*ν) + N * Ctail * x := by
        rw [show γ/2 - 4*ν = -4*ν + γ/2 by ring, Real.rpow_add hx]
        ring
      _ ≤ N * Ccut * x ^ (γ/8) + N * Ctail * x ^ (γ/8) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by dsimp [ν]; linarith)) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hx hx₁ (show γ/8 ≤ 1 by linarith)) (by positivity)
      _ = _ := by ring

end Z6
