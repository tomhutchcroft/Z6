module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Foundations.TwoPoint.Translation

/-!
# The rate piece of the general exploration estimate: helpers

* the truncated rate `ua` of a rooted shape and its translation invariance (with that of the
tested sum), so that the conditional mean `E_u` can be defined at the root moved to `0`;
* a measurable majorant with a second-moment bound for a function whose upper level sets are
  controlled by an exponential tail;
* the closing arithmetic of the Cauchy-Schwarz step.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2456

/-! ### The truncated rate and translations -/

/-- The truncated exploration rate `Υ_y^a` of a rooted shape `(C, w)` (the piece's `Ua`). -/
noncomputable def ua (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ)
    (q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) : ℝ≥0∞ :=
  finLift (fun C =>
    ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      ∫⁻ ω, min (testedSum g (clusterOff C ω i) q.2) (ENNReal.ofReal a)
        ∂percolationMeasure L βy) q.1

/-- The tested sum is translation invariant. -/
theorem testedSum_image_add (g : (Fin 6 → ℤ) → ℝ≥0∞) (K : Set (Fin 6 → ℤ))
    (w z : Fin 6 → ℤ) : testedSum g ((· + z) '' K) (w + z) = testedSum g K w := by
  unfold testedSum
  rw [← (Equiv.Set.image (· + z) K (add_left_injective z)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.Set.image_apply, add_sub_add_right_eq_sub]

/-- The truncated rate is translation invariant. -/
theorem ua_image_add (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ)
    (A : Set (Fin 6 → ℤ)) (v z : Fin 6 → ℤ) :
    ua L βy g a ((· + z) '' A, v + z) = ua L βy g a (A, v) := by
  unfold ua
  by_cases hA : A.Finite
  · obtain ⟨C, rfl⟩ := hA.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe]
    let e : {i : Fin 6 → ℤ // i ∉ C} ≃ {i : Fin 6 → ℤ // i ∉ C.image (· + z)} :=
      { toFun := fun i => ⟨i.1 + z, fun h => i.2 (by
            obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
            exact add_right_cancel hbx ▸ hb)⟩
        invFun := fun i => ⟨i.1 - z, fun h => i.2
          (Finset.mem_image.2 ⟨_, h, sub_add_cancel _ _⟩)⟩
        left_inv := fun i => Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun i => Subtype.ext (sub_add_cancel _ _) }
    rw [← e.tsum_eq]
    refine tsum_congr fun i => ?_
    simp only [e, Equiv.coe_fn_mk]
    rw [Auxiliary276.attachWeight_image]
    congr 1
    rw [← (measurePreserving_shiftConfig L βy z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
    refine lintegral_congr fun ω => ?_
    rw [Auxiliary276.clusterOff_shiftConfig, testedSum_image_add]
  · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
      hA ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, hA, hA', ↓reduceDIte]

/-! ### The exploration functionals of the input `_tail` -/

/-- The threshold variable `v_i = min(H_g(K^(i), 0)/a, 1)` of the `i`th step (root `0`). -/
noncomputable def vv (gr : (Fin 6 → ℤ) → ℝ) (a : ℝ)
    (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond) (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ))
    (ω : Auxiliary218.Om) (i : ℕ) : ℝ :=
  min ((∑' y : cluster ω.1 (far ω.1 (Auxiliary218.runF nx ω i)), gr ((y : Fin 6 → ℤ) - 0)) / a) 1

/-- `P_N = ∑_(i<N) p v_i` over the tested steps. -/
noncomputable def PP (p : ℝ) (gr : (Fin 6 → ℤ) → ℝ) (a : ℝ)
    (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond) (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ))
    (ω : Auxiliary218.Om) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    p * (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun _ => (1 : ℝ)) * vv gr a nx far ω i

/-- `S_N = ∑_(i<N) X_i v_i`. -/
noncomputable def SS (gr : (Fin 6 → ℤ) → ℝ) (a : ℝ)
    (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond) (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ))
    (ω : Auxiliary218.Om) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun e => if ω.2 e then (1 : ℝ) else 0) *
      vv gr a nx far ω i

/-! ### A measurable majorant from an exponential tail -/

/-- `∑_(k<n) (2k+1) = n²`. -/
theorem sum_range_odd (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The numerical series: `¼ ∑_k (2k+1) e^(-k/2) ≤ 9/e`. -/
theorem series_le :
    (4 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * ENNReal.ofReal (Real.exp (-((k : ℝ) / 2)))
      ≤ ENNReal.ofReal (9 / Real.exp 1) := by
  set x := Real.exp (-(1 / 2 : ℝ)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 8 / 13 := by
    have h := Real.quadratic_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num)
    rw [hx, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at h ⊢
    linarith
  have hxn : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith
  have hterm : ∀ k : ℕ, (2 * (k : ℝ≥0∞) + 1) * ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) =
      ENNReal.ofReal (2 * ((k : ℝ) * x ^ k) + x ^ k) := by
    intro k
    have he : Real.exp (-((k : ℝ) / 2)) = x ^ k := by
      rw [hx, ← Real.exp_nat_mul]; ring_nf
    rw [he, show 2 * ((k : ℝ) * x ^ k) + x ^ k = (2 * (k : ℝ) + 1) * x ^ k by ring,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two]
    simp
  have hs1 : Summable fun k : ℕ => (k : ℝ) * x ^ k :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hxn).summable
  have hs2 : Summable fun k : ℕ => x ^ k := summable_geometric_of_lt_one hx0.le (by linarith)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((hs1.mul_left 2).add hs2),
    (hs1.mul_left 2).tsum_add hs2, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hxn,
    tsum_geometric_of_lt_one hx0.le (by linarith)]
  rw [show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹) by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ he0]
  have hrw : 4⁻¹ * (2 * (x / (1 - x) ^ 2) + (1 - x)⁻¹) = (1 + x) / (4 * (1 - x) ^ 2) := by
    field_simp; ring
  rw [hrw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hx0 he0, sq_nonneg (1 - x)]

/-- **Measurable majorant.** If the sets `S k` decrease and `P(S k) ≤ e^(-k/2) c`, there is a
measurable `D` with `t ≤ D ω` whenever `ω ∈ S k` for every `k/2 < t`, and `∫ D² ≤ (9/e) c`. -/
theorem exists_majorant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : ℕ → Set Ω)
    (hS : Antitone S) (c : ℝ≥0∞)
    (hP : ∀ k : ℕ, P (S k) ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) * c) :
    ∃ D : Ω → ℝ≥0∞, Measurable D ∧
      (∀ ω (t : ℝ), (∀ k : ℕ, (k : ℝ) / 2 < t → ω ∈ S k) → ENNReal.ofReal t ≤ D ω) ∧
      ∫⁻ ω, D ω ^ 2 ∂P ≤ ENNReal.ofReal (9 / Real.exp 1) * c := by
  classical
  set M' : ℕ → Set Ω := fun k => ⋂ (j : ℕ) (_ : j ≤ k), toMeasurable P (S j) with hM'
  have hMm : ∀ k, MeasurableSet (M' k) := fun k =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_toMeasurable _ _
  have hSM : ∀ k, S k ⊆ M' k := fun k ω h =>
    mem_iInter₂.2 fun j hj => subset_toMeasurable _ _ (hS hj h)
  have hanti : ∀ {j k : ℕ}, j ≤ k → M' k ⊆ M' j := fun hjk ω h =>
    mem_iInter₂.2 fun i hi => mem_iInter₂.1 h i (hi.trans hjk)
  have hPM : ∀ k, P (M' k) ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) * c := by
    intro k
    refine le_trans (measure_mono fun ω h => mem_iInter₂.1 h k le_rfl) ?_
    rw [measure_toMeasurable]
    exact hP k
  set cnt : Ω → ℝ≥0∞ := fun ω => ∑' k, (M' k).indicator 1 ω with hcnt
  refine ⟨fun ω => 2⁻¹ * cnt ω, ?_, ?_, ?_⟩
  · exact (Measurable.tsum fun k => measurable_one.indicator (hMm k)).const_mul _
  · intro ω t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [ENNReal.ofReal_of_nonpos ht0]; exact zero_le
    set n := ⌈2 * t⌉₊ with hn
    have hsum : (n : ℝ≥0∞) ≤ cnt ω := by
      have h1 : ∀ k ∈ Finset.range n, (M' k).indicator (1 : Ω → ℝ≥0∞) ω = 1 := by
        intro k hk
        have hk' : (k : ℝ) < 2 * t := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
        rw [Set.indicator_of_mem (hSM k (ht k (by linarith)))]
        rfl
      calc (n : ℝ≥0∞) = ∑ k ∈ Finset.range n, (M' k).indicator (1 : Ω → ℝ≥0∞) ω := by
            rw [Finset.sum_congr rfl h1]; simp
        _ ≤ cnt ω := sum_le_tsum _
    calc ENNReal.ofReal t ≤ ENNReal.ofReal ((n : ℝ) * 2⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          have := Nat.le_ceil (2 * t)
          linarith
      _ = 2⁻¹ * (n : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_comm]
      _ ≤ 2⁻¹ * cnt ω := by gcongr
  · have hpt : ∀ ω, (2⁻¹ * cnt ω) ^ 2 ≤
        4⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * (M' k).indicator 1 ω := by
      intro ω
      by_cases hall : ∀ k, ω ∈ M' k
      · have hc : cnt ω = ⊤ := by
          simp only [hcnt, Set.indicator_of_mem (hall _), Pi.one_apply]
          exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
        have hr : ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * (M' k).indicator 1 ω = ⊤ := by
          refine top_le_iff.1 (hc ▸ tsum_le_tsum fun k => ?_)
          simp only [Set.indicator_of_mem (hall _), Pi.one_apply, mul_one]
          exact le_add_self
        rw [hr, ENNReal.mul_top (by norm_num)]
        exact le_top
      · push Not at hall
        let n := Nat.find hall
        have hmem : ∀ k, ω ∈ M' k ↔ k < n := by
          intro k
          constructor
          · intro h
            by_contra hk
            exact Nat.find_spec hall (hanti (not_lt.1 hk) h)
          · intro hk
            by_contra h
            exact Nat.find_min hall hk h
        have hind : ∀ k, (M' k).indicator (1 : Ω → ℝ≥0∞) ω = if k < n then 1 else 0 := by
          intro k
          by_cases hk : k < n
          · rw [Set.indicator_of_mem ((hmem k).2 hk)]; simp only [hk, ↓reduceIte]; rfl
          · rw [Set.indicator_of_notMem (fun h => hk ((hmem k).1 h))]; simp only [hk, ↓reduceIte]
        have hc : cnt ω = n := by
          simp only [hcnt, hind]
          rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
            have : ¬ k < n := by simpa using hk
            simp only [this, ↓reduceIte]]
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun k hk => by
            have : k < n := Finset.mem_range.1 hk
            simp only [this, ↓reduceIte]]
          simp
        have hr : ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * (M' k).indicator 1 ω = (n : ℝ≥0∞) ^ 2 := by
          simp only [hind]
          rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
            have : ¬ k < n := by simpa using hk
            simp only [this, ↓reduceIte, mul_zero]]
          rw [Finset.sum_congr rfl (fun k hk => by
            have : k < n := Finset.mem_range.1 hk
            simp only [this, ↓reduceIte, mul_one] : ∀ k ∈ Finset.range n,
              (2 * (k : ℝ≥0∞) + 1) * (if k < n then 1 else 0) = 2 * (k : ℝ≥0∞) + 1)]
          have := congrArg (fun m : ℕ => (m : ℝ≥0∞)) (sum_range_odd n)
          push_cast at this
          exact this
        rw [hc, hr, mul_pow, ← ENNReal.inv_pow]
        norm_num
    calc ∫⁻ ω, (2⁻¹ * cnt ω) ^ 2 ∂P
        ≤ ∫⁻ ω, 4⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * (M' k).indicator 1 ω ∂P :=
          lintegral_mono hpt
      _ = 4⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) * P (M' k) := by
          rw [lintegral_const_mul _ (Measurable.tsum fun k =>
            (measurable_one.indicator (hMm k)).const_mul _),
            lintegral_tsum fun k => ((measurable_one.indicator (hMm k)).const_mul _).aemeasurable]
          congr 1
          refine tsum_congr fun k => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hMm k)),
            lintegral_indicator_one (hMm k)]
      _ ≤ 4⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) *
            (ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) * c) := by
          gcongr with k
          exact hPM k
      _ = (4⁻¹ * ∑' k : ℕ, (2 * (k : ℝ≥0∞) + 1) *
            ENNReal.ofReal (Real.exp (-((k : ℝ) / 2)))) * c := by
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right, mul_assoc]
      _ ≤ ENNReal.ofReal (9 / Real.exp 1) * c := by
          gcongr
          exact series_le

/-! ### The closing arithmetic (Cauchy-Schwarz with `𝔼|K_0|² = χ ζ`) -/

theorem final_arith (V2 χ I K : ℝ≥0∞) (hV : V2 ≠ ⊤) (hχ1 : 1 ≤ χ) (hχ : χ ≠ ⊤) {a u : ℝ}
    (ha : 0 < a) (hI : I ≤ ENNReal.ofReal (9 * Real.exp (-u) / a) * K) :
    V2 ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) / χ ≤
      ENNReal.ofReal (3 * Real.exp (-u / 2)) *
        (ENNReal.ofReal (V2.toReal / χ.toReal) * K /
          ENNReal.ofReal (χ.toReal * a)) ^ (1 / 2 : ℝ) := by
  set v := V2.toReal
  set c := χ.toReal
  have hc1 : 1 ≤ c := by
    have := ENNReal.toReal_mono hχ hχ1
    simpa [c] using this
  have hc0 : 0 < c := by linarith
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hV2 : V2 = ENNReal.ofReal v := (ENNReal.ofReal_toReal hV).symm
  have hχ2 : χ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hχ).symm
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hE : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  -- the left side
  have hL : V2 ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) / χ ≤
      ENNReal.ofReal (Real.sqrt v * Real.sqrt (9 * Real.exp (-u) / a) / c) *
        K ^ (1 / 2 : ℝ) := by
    calc V2 ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) / χ
        ≤ V2 ^ (1 / 2 : ℝ) * (ENNReal.ofReal (9 * Real.exp (-u) / a) * K) ^ (1 / 2 : ℝ) / χ := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hh, hV2, hχ2,
            ENNReal.ofReal_rpow_of_nonneg hv0 hh,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hh, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow, div_eq_mul_inv (Real.sqrt v * _) c,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            ENNReal.ofReal_inv_of_pos hc0, ENNReal.div_eq_inv_mul]
          ring
  have hR : ENNReal.ofReal (3 * Real.exp (-u / 2)) *
        (ENNReal.ofReal (v / c) * K / ENNReal.ofReal (c * a)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (3 * Real.exp (-u / 2) * Real.sqrt (v / c / (c * a))) *
        K ^ (1 / 2 : ℝ) := by
    have h1 : ENNReal.ofReal (v / c) * K / ENNReal.ofReal (c * a) =
        ENNReal.ofReal (v / c / (c * a)) * K := by
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hh, ENNReal.ofReal_rpow_of_nonneg (by positivity) hh,
      ← Real.sqrt_eq_rpow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine hL.trans (le_of_eq ?_)
  rw [hR]
  congr 2
  -- the real identity
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have h9 : Real.sqrt (9 * Real.exp (-u) / a) = 3 * Real.exp (-u / 2) / Real.sqrt a := by
    rw [Real.sqrt_div' _ ha.le, Real.sqrt_mul (by norm_num)]
    have h3 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have he : Real.sqrt (Real.exp (-u)) = Real.exp (-u / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]; ring_nf
    rw [h3, he]
  have hvc : Real.sqrt (v / c / (c * a)) = Real.sqrt v / (c * Real.sqrt a) := by
    rw [show v / c / (c * a) = v / (c ^ 2 * a) by field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hc0.le]
  rw [h9, hvc]
  field_simp

end Auxiliary2456

end Z6
