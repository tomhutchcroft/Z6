module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FourierMarkNorm

/-! # Small-frequency estimate for the normalized two-point transform. -/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

private def mapBond (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) : Bond ≃ Bond where
  toFun b := ⟨b.1.map e, (Sym2.isDiag_map e.injective).not.mpr b.2⟩
  invFun b := ⟨b.1.map e.symm, (Sym2.isDiag_map e.symm.injective).not.mpr b.2⟩
  left_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp
  right_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp

private noncomputable def mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) :
    (Bond → Bool) ≃ᵐ (Bond → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (mapBond e)

private theorem mapConfig_apply (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) (h : x ≠ y) :
    mapConfig e ω ⟨s(e x, e y), Sym2.mk_isDiag_iff.not.mpr (e.injective.ne h)⟩ =
      ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) (mapBond e) ω
    ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩

private theorem mem_cluster_mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) : e y ∈ cluster (mapConfig e ω) (e x) ↔ y ∈ cluster ω x := by
  have hadj (u v : Fin 6 → ℤ) :
      (∃ h : e u ≠ e v, mapConfig e ω ⟨s(e u, e v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
    constructor
    · rintro ⟨h, hω⟩
      have h' := fun huv => h (congrArg e huv)
      exact ⟨h', (mapConfig_apply e ω u v h').symm.trans hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨e.injective.ne h, (mapConfig_apply e ω u v h).trans hω⟩
  simp only [cluster, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift
      (p := fun a b => ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
      e.symm (fun u v huv => by
      apply (hadj (e.symm u) (e.symm v)).1
      simpa only [Equiv.apply_symm_apply] using huv) _ _ h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'
  · exact Relation.ReflTransGen.lift e (fun u v => (hadj u v).2) _ _

/-- Relabelling the lattice preserves the two-point law if it fixes the origin and
preserves the interaction of each bond. -/
private theorem normalizedTwoPoint_map (L : ℕ) (β : ℝ≥0) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (x : Fin 6 → ℤ) : normalizedTwoPoint L β (e x) = normalizedTwoPoint L β x := by
  have law : MeasurePreserving (mapConfig e) (percolationMeasure L β)
      (percolationMeasure L β) := by
    refine ⟨(mapConfig e).measurable, ?_⟩
    unfold percolationMeasure
    apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ (mapBond e))
    congr 1
    exact congrArg Measure.infinitePi (funext fun ⟨b, hb⟩ => by
      induction b using Sym2.ind with
      | _ u v => simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.lift_mk, hJ])
  simp only [normalizedTwoPoint, twoPoint]
  rw [← law.measure_preimage (measurableSet_mem_cluster (e x)).nullMeasurableSet]
  congr 3
  ext ω
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, h0] using mem_cluster_mapConfig e ω 0 x

private theorem interaction_map (L : ℕ) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (z : Fin 6 → ℤ)
    (hb : (∀ i, |e z i| ≤ (L : ℤ)) ↔ ∀ i, |z i| ≤ (L : ℤ)) :
    interaction L (e z) = interaction L z := by
  have hz : e z = e 0 ↔ z = 0 := e.injective.eq_iff
  rw [h0] at hz
  simp only [interaction, ne_eq, hz, hb]

private def reflectCoord (i : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x j := if j = i then -x j else x j
  invFun x j := if j = i then -x j else x j
  left_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]

private theorem normalizedTwoPoint_reflect (L : ℕ) (β : ℝ≥0) (i : Fin 6) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β (reflectCoord i x) = normalizedTwoPoint L β x := by
  have h0 : reflectCoord i 0 = 0 := by
    ext j
    simp [reflectCoord]
  refine normalizedTwoPoint_map L β (reflectCoord i) h0 (fun u v => ?_) x
  have hsub : reflectCoord i v - reflectCoord i u = reflectCoord i (v - u) := by
    ext j
    by_cases h : j = i
    · simp [reflectCoord, h, Pi.sub_apply, sub_eq_add_neg, add_comm]
    · simp [reflectCoord, h, Pi.sub_apply]
  have habs (j : Fin 6) : |reflectCoord i (v - u) j| = |(v - u) j| := by
    by_cases h : j = i
    · simp only [reflectCoord, Equiv.coe_fn_mk, ite_eq_left h, abs_neg]
    · simp only [reflectCoord, Equiv.coe_fn_mk, ite_eq_right h]
  rw [hsub]
  exact interaction_map L (reflectCoord i) h0 (v - u) (by simp only [habs])

private def swapCoords (i j : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

private theorem normalizedTwoPoint_swap (L : ℕ) (β : ℝ≥0) (i j : Fin 6) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β (swapCoords i j x) = normalizedTwoPoint L β x := by
  have h0 : swapCoords i j 0 = 0 := rfl
  refine normalizedTwoPoint_map L β (swapCoords i j) h0 (fun u v => ?_) x
  change interaction L (swapCoords i j (v - u)) = interaction L (v - u)
  apply interaction_map L (swapCoords i j) h0 (v - u)
  exact ((Equiv.swap i j).surjective.forall (p := fun a => |(v - u) a| ≤ (L : ℤ))).symm

/-- The normalized spatial moment is the weighted sum of squared lattice lengths. -/
private theorem hasSum_normalized_spatialMoment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasSum (fun x : Fin 6 → ℤ => normalizedTwoPoint L β x * ∑ i, (x i : ℝ) ^ 2)
      (xiSqReal L β) := by
  let w (x : Fin 6 → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2
  have hw (x : Fin 6 → ℤ) : 0 ≤ w x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hmoment : spatialSecondMoment L β = ∑' x, ENNReal.ofReal (w x) * twoPoint L β x := by
    change (∫⁻ ω, ∑' x : cluster ω 0, ENNReal.ofReal (w x) ∂percolationMeasure L β) = _
    simp_rw [show ∀ ω : Bond → Bool, (∑' x : cluster ω 0, ENNReal.ofReal (w x)) =
      ∑' x, {η : Bond → Bool | x ∈ cluster η 0}.indicator (fun _ => ENNReal.ofReal (w x)) ω by
      intro ω
      rw [tsum_subtype (cluster ω 0) fun x => ENNReal.ofReal (w x)]
      exact tsum_congr fun x => rfl]
    rw [lintegral_tsum fun x =>
      (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable]
    exact tsum_congr fun x => lintegral_indicator_const (measurableSet_mem_cluster x) _
  have hfin : (∑' x, ENNReal.ofReal (w x) * twoPoint L β x) ≠ ⊤ := by
    rw [← hmoment]
    exact (spatialSecondMoment_lt_top hβ).ne
  have hs := ENNReal.summable_toReal hfin
  have hv := ENNReal.tsum_toReal_eq (fun x =>
    ENNReal.mul_ne_top (a := ENNReal.ofReal (w x)) ENNReal.ofReal_ne_top (twoPoint_ne_top L β x))
  rw [← hmoment] at hv
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _), mul_comm (w _)] at hs hv
  have hsum : HasSum (fun x => (twoPoint L β x).toReal * w x)
      (spatialSecondMoment L β).toReal := hv ▸ hs.hasSum
  simpa only [normalizedTwoPoint, xiSqReal, Real.toNNReal_coe, div_mul_eq_mul_div] using
    hsum.div_const (chiReal L β)

/-- Lattice reflections and coordinate swaps give a scalar second-moment matrix. -/
private theorem hasSum_projected_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Fin 6 → ℝ) :
    HasSum (fun x : Fin 6 → ℤ => normalizedTwoPoint L β x * (∑ i, k i * (x i : ℝ)) ^ 2)
      ((∑ i, k i ^ 2) * xiSqReal L β / 6) := by
  let M (i j : Fin 6) (x : Fin 6 → ℤ) := normalizedTwoPoint L β x * ((x i : ℝ) * (x j : ℝ))
  have hM (i j : Fin 6) : Summable (M i j) := by
    refine Summable.of_norm_bounded (hasSum_normalized_spatialMoment hβ).summable fun x => ?_
    dsimp only [M]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalizedTwoPoint_nonneg L β x)]
    apply mul_le_mul_of_nonneg_left _ (normalizedTwoPoint_nonneg L β x)
    rw [Real.norm_eq_abs]
    have hcoord (l : Fin 6) : (x l : ℝ) ^ 2 ≤ ∑ a, (x a : ℝ) ^ 2 :=
      Finset.single_le_sum (fun a _ => sq_nonneg (x a : ℝ)) (Finset.mem_univ l)
    exact abs_le.2 ⟨by nlinarith only [hcoord i, hcoord j, sq_nonneg ((x i : ℝ) + x j)],
      by nlinarith only [hcoord i, hcoord j, sq_nonneg ((x i : ℝ) - x j)]⟩
  have hcross (i j : Fin 6) (hij : i ≠ j) : ∑' x, M i j x = 0 := by
    have hflip (x : Fin 6 → ℤ) : M i j (reflectCoord i x) = -M i j x := by
      dsimp only [M]
      rw [normalizedTwoPoint_reflect]
      simp only [reflectCoord, Equiv.coe_fn_mk, ite_true, ite_eq_right hij.symm,
        Int.cast_neg, neg_mul, mul_neg]
    have h := (reflectCoord i).tsum_eq (M i j)
    simp_rw [hflip, tsum_neg] at h
    linarith only [h]
  have hdiag (i j : Fin 6) : ∑' x, M i i x = ∑' x, M j j x := by
    have hswap (x : Fin 6 → ℤ) : M i i (swapCoords i j x) = M j j x := by
      dsimp only [M]
      rw [normalizedTwoPoint_swap]
      simp only [swapCoords, Equiv.coe_fn_mk, Equiv.swap_apply_left]
    have h := (swapCoords i j).tsum_eq (M i i)
    simpa only [hswap] using h.symm
  have htrace (i : Fin 6) : xiSqReal L β = 6 * ∑' x, M i i x := calc
    xiSqReal L β = ∑' x : Fin 6 → ℤ, ∑ j, M j j x := by
      simp only [M, ← Finset.mul_sum, ← pow_two, (hasSum_normalized_spatialMoment hβ).tsum_eq]
    _ = ∑ j : Fin 6, ∑' x, M j j x := Summable.tsum_finsetSum fun j _ => hM j j
    _ = _ := by simp only [fun j => hdiag j i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  let term (i j : Fin 6) (x : Fin 6 → ℤ) := (k i * k j) * M i j x
  have hterm (i j : Fin 6) : Summable (term i j) := (hM i j).mul_left _
  have hexpand (x : Fin 6 → ℤ) :
      normalizedTwoPoint L β x * (∑ i, k i * (x i : ℝ)) ^ 2 = ∑ i, ∑ j, term i j x := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term, M]
    ring
  have htotal : Summable fun x => ∑ i, ∑ j, term i j x :=
    summable_sum fun i _ => summable_sum fun j _ => hterm i j
  have hinner (i : Fin 6) : ∑' x, ∑ j, term i j x = k i ^ 2 * (xiSqReal L β / 6) := by
    rw [Summable.tsum_finsetSum fun j _ => hterm i j, Finset.sum_eq_single i]
    · dsimp only [term]
      rw [tsum_mul_left, htrace i]
      ring
    · intro j _ hji
      dsimp only [term]
      rw [tsum_mul_left, hcross i j hji.symm, mul_zero]
    · simp
  simp_rw [hexpand]
  convert htotal.hasSum using 1
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hterm i j]
  simp_rw [hinner, ← Finset.sum_mul]
  ring

/-- Choose frequency coordinates in the centered fundamental interval. -/
private theorem exists_frequency_rep (θ : UnitAddTorus (Fin 6)) :
    ∃ k : Fin 6 → ℝ, (∀ x : Fin 6 → ℤ, (mFourier x θ).re = Real.cos (∑ i, k i * (x i : ℝ))) ∧
      ∑ i, k i ^ 2 = torusFreqNorm θ ^ 2 := by
  let a (i : Fin 6) : ℝ := AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)
  have hcoe : (fun i => (a i : UnitAddCircle)) = θ :=
    funext fun i => AddCircle.coe_equivIoc
  have hnorm (i : Fin 6) : ‖θ i‖ = |a i| := by
    rw [← congrFun hcoe i]
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    have ha : a i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).property
    rw [abs_one]
    exact abs_le.2 ⟨ha.1.le, by linarith only [ha.2]⟩
  refine ⟨fun i => 2 * Real.pi * a i, fun x => ?_, ?_⟩
  · rw [← hcoe]
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · unfold torusFreqNorm
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖θ i‖), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnorm, sq_abs, mul_pow]

set_option linter.unusedVariables false in
/-- **Small-frequency bound** `1 - φ_k ≤ |k|² ξ²/12` below `β_c`, with `|k|` the Euclidean norm of the
representative of `k = 2πθ` in `[-π, π]⁶` (`torusFreqNorm`). -/
theorem one_sub_phi_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12 := by
  obtain ⟨k, hphase, hk⟩ := exists_frequency_rep θ
  have hmass : HasSum (normalizedTwoPoint L β) 1 :=
    tsum_normalizedTwoPoint hβ ▸ (summable_normalizedTwoPoint hβ).hasSum
  have hphi : HasSum (fun x => normalizedTwoPoint L β x * (mFourier x θ).re) (phi L β θ) := by
    rw [Auxiliary23.phi_eq_tsum hβ θ]
    simpa only [normalizedTwoPoint, div_mul_eq_mul_div] using
      (Auxiliary23.summable_twoPoint_mul_re hβ θ).hasSum.div_const (chiReal L β)
  have hdefect : HasSum (fun x => normalizedTwoPoint L β x * (1 - (mFourier x θ).re))
      (1 - phi L β θ) := by
    simpa only [mul_sub, mul_one] using hmass.sub hphi
  have hbound := hasSum_le (fun x => by
      rw [hphase, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (normalizedTwoPoint_nonneg L β x)
      linarith only [Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (x i : ℝ))])
    hdefect ((hasSum_projected_moment hβ k).div_const 2)
  rw [hk] at hbound
  simpa only [div_div, show (6 : ℝ) * 2 = 12 by norm_num] using hbound

end Z6

end
