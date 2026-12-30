module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
import Z6.Foundations.FourierMarkNorm

/-!
# Second-order Taylor expansion of lattice Fourier transforms

Hypercubic symmetry of the two-point function and of the joining-pair law, and the expansion `∑ w
cos(k·x) = ∑ w - |k|² m₂ / 12 + O(|k|⁴ m₄)` for symmetric nonnegative weights.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary383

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

private theorem twoPoint_map (L : ℕ) (β : ℝ≥0) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (x : Fin 6 → ℤ) : twoPoint L β (e x) = twoPoint L β x := by
  have law : MeasurePreserving (mapConfig e) (percolationMeasure L β)
      (percolationMeasure L β) := by
    refine ⟨(mapConfig e).measurable, ?_⟩
    unfold percolationMeasure
    apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ (mapBond e))
    congr 1
    exact congrArg Measure.infinitePi (funext fun ⟨b, hb⟩ => by
      induction b using Sym2.ind with
      | _ u v => simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.lift_mk, hJ])
  simp only [twoPoint]
  rw [← law.measure_preimage (measurableSet_mem_cluster (e x)).nullMeasurableSet]
  congr 1
  ext ω
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, h0] using mem_cluster_mapConfig e ω 0 x

private theorem interaction_map (L : ℕ) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (z : Fin 6 → ℤ)
    (hb : (∀ i, |e z i| ≤ (L : ℤ)) ↔ ∀ i, |z i| ≤ (L : ℤ)) :
    interaction L (e z) = interaction L z := by
  have hz : e z = e 0 ↔ z = 0 := e.injective.eq_iff
  rw [h0] at hz
  simp only [interaction, ne_eq, hz, hb]

/-- The reflection of the `i`th coordinate. -/
def reflectCoord (i : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x j := if j = i then -x j else x j
  invFun x j := if j = i then -x j else x j
  left_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]

/-- The swap of two coordinates. -/
def swapCoords (i j : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

theorem twoPoint_reflect (L : ℕ) (β : ℝ≥0) (i : Fin 6) (x : Fin 6 → ℤ) :
    twoPoint L β (reflectCoord i x) = twoPoint L β x := by
  have h0 : reflectCoord i 0 = 0 := by
    ext j
    simp [reflectCoord]
  refine twoPoint_map L β (reflectCoord i) h0 (fun u v => ?_) x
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

theorem twoPoint_swap (L : ℕ) (β : ℝ≥0) (i j : Fin 6) (x : Fin 6 → ℤ) :
    twoPoint L β (swapCoords i j x) = twoPoint L β x := by
  have h0 : swapCoords i j 0 = 0 := rfl
  refine twoPoint_map L β (swapCoords i j) h0 (fun u v => ?_) x
  change interaction L (swapCoords i j (v - u)) = interaction L (v - u)
  apply interaction_map L (swapCoords i j) h0 (v - u)
  exact ((Equiv.swap i j).surjective.forall (p := fun a => |(v - u) a| ≤ (L : ℤ))).symm

theorem normalizedTwoPoint_reflect (L : ℕ) (β : ℝ≥0) (i : Fin 6) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β (reflectCoord i x) = normalizedTwoPoint L β x := by
  simp only [normalizedTwoPoint, twoPoint_reflect]

theorem normalizedTwoPoint_swap (L : ℕ) (β : ℝ≥0) (i j : Fin 6) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β (swapCoords i j x) = normalizedTwoPoint L β x := by
  simp only [normalizedTwoPoint, twoPoint_swap]

theorem sigmaLaw_reflect (L : ℕ) (β : ℝ) (i : Fin 6) (x : Fin 6 → ℤ) :
    sigmaLaw L β (reflectCoord i x) = sigmaLaw L β x := by
  simp only [sigmaLaw, twoPoint_reflect]

theorem sigmaLaw_swap (L : ℕ) (β : ℝ) (i j : Fin 6) (x : Fin 6 → ℤ) :
    sigmaLaw L β (swapCoords i j x) = sigmaLaw L β x := by
  simp only [sigmaLaw, twoPoint_swap]

/-- Choose frequency coordinates in the centered fundamental interval. -/
theorem exists_frequency_rep (θ : UnitAddTorus (Fin 6)) :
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

/-- Reflections and swaps give a scalar second-moment matrix. -/
theorem hasSum_projected_moment {w : (Fin 6 → ℤ) → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hrefl : ∀ i x, w (reflectCoord i x) = w x) (hswap : ∀ i j x, w (swapCoords i j x) = w x)
    (h2 : Summable fun x : Fin 6 → ℤ => w x * ∑ i, (x i : ℝ) ^ 2) (k : Fin 6 → ℝ) :
    HasSum (fun x : Fin 6 → ℤ => w x * (∑ i, k i * (x i : ℝ)) ^ 2)
      ((∑ i, k i ^ 2) * (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) / 6) := by
  let M (i j : Fin 6) (x : Fin 6 → ℤ) := w x * ((x i : ℝ) * (x j : ℝ))
  have hM (i j : Fin 6) : Summable (M i j) := by
    refine Summable.of_norm_bounded h2 fun x => ?_
    dsimp only [M]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    apply mul_le_mul_of_nonneg_left _ (hw0 x)
    rw [Real.norm_eq_abs]
    have hcoord (l : Fin 6) : (x l : ℝ) ^ 2 ≤ ∑ a, (x a : ℝ) ^ 2 :=
      Finset.single_le_sum (fun a _ => sq_nonneg (x a : ℝ)) (Finset.mem_univ l)
    exact abs_le.2 ⟨by nlinarith only [hcoord i, hcoord j, sq_nonneg ((x i : ℝ) + x j)],
      by nlinarith only [hcoord i, hcoord j, sq_nonneg ((x i : ℝ) - x j)]⟩
  have hcross (i j : Fin 6) (hij : i ≠ j) : ∑' x, M i j x = 0 := by
    have hflip (x : Fin 6 → ℤ) : M i j (reflectCoord i x) = -M i j x := by
      dsimp only [M]
      rw [hrefl]
      simp only [reflectCoord, Equiv.coe_fn_mk, ite_true, ite_eq_right hij.symm,
        Int.cast_neg, neg_mul, mul_neg]
    have h := (reflectCoord i).tsum_eq (M i j)
    simp_rw [hflip, tsum_neg] at h
    linarith only [h]
  have hdiag (i j : Fin 6) : ∑' x, M i i x = ∑' x, M j j x := by
    have hswap' (x : Fin 6 → ℤ) : M i i (swapCoords i j x) = M j j x := by
      dsimp only [M]
      rw [hswap]
      simp only [swapCoords, Equiv.coe_fn_mk, Equiv.swap_apply_left]
    have h := (swapCoords i j).tsum_eq (M i i)
    simpa only [hswap'] using h.symm
  have htrace (i : Fin 6) : (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) =
      6 * ∑' x, M i i x := calc
    (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) = ∑' x : Fin 6 → ℤ, ∑ j, M j j x := by
      simp only [M, ← Finset.mul_sum, ← pow_two]
    _ = ∑ j : Fin 6, ∑' x, M j j x := Summable.tsum_finsetSum fun j _ => hM j j
    _ = _ := by simp only [fun j => hdiag j i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  let term (i j : Fin 6) (x : Fin 6 → ℤ) := (k i * k j) * M i j x
  have hterm (i j : Fin 6) : Summable (term i j) := (hM i j).mul_left _
  have hexpand (x : Fin 6 → ℤ) :
      w x * (∑ i, k i * (x i : ℝ)) ^ 2 = ∑ i, ∑ j, term i j x := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term, M]
    ring
  have htotal : Summable fun x => ∑ i, ∑ j, term i j x :=
    summable_sum fun i _ => summable_sum fun j _ => hterm i j
  have hinner (i : Fin 6) : ∑' x, ∑ j, term i j x =
      k i ^ 2 * ((∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) / 6) := by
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

theorem abs_cos_sub_le (s : ℝ) : |Real.cos s - 1 + s ^ 2 / 2| ≤ 3 * s ^ 4 := by
  by_cases hs : |s| ≤ 1
  · have h := Real.cos_bound hs
    have h4 : |s| ^ 4 = s ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    have : Real.cos s - 1 + s ^ 2 / 2 = Real.cos s - (1 - s ^ 2 / 2) := by ring
    rw [this]
    refine h.trans ?_
    rw [h4]
    nlinarith [sq_nonneg (s ^ 2)]
  · replace hs := not_le.mp hs
    have h1 : 1 < s ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hc := Real.abs_cos_le_one s
    have : |Real.cos s - 1 + s ^ 2 / 2| ≤ 2 + s ^ 2 / 2 := by
      rw [abs_le] at hc ⊢
      constructor <;> nlinarith [hc.1, hc.2, sq_nonneg s]
    refine this.trans ?_
    nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]

/-- Second-order expansion of the cosine transform of a symmetric nonnegative weight. -/
theorem taylor_cos {w : (Fin 6 → ℤ) → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hrefl : ∀ i x, w (reflectCoord i x) = w x) (hswap : ∀ i j x, w (swapCoords i j x) = w x)
    (hw : Summable w) (h2 : Summable fun x : Fin 6 → ℤ => w x * ∑ i, (x i : ℝ) ^ 2)
    (h4 : Summable fun x : Fin 6 → ℤ => w x * (∑ i, (x i : ℝ) ^ 2) ^ 2)
    (θ : UnitAddTorus (Fin 6)) :
    |(∑' x, w x * (mFourier x θ).re) - ∑' x, w x +
        torusFreqNorm θ ^ 2 * (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) / 12| ≤
      3 * torusFreqNorm θ ^ 4 * ∑' x : Fin 6 → ℤ, w x * (∑ i, (x i : ℝ) ^ 2) ^ 2 := by
  obtain ⟨k, hphase, hk⟩ := exists_frequency_rep θ
  have hP := hasSum_projected_moment hw0 hrefl hswap h2 k
  rw [hk] at hP
  have hf : Summable fun x => w x * (mFourier x θ).re := by
    refine Summable.of_norm_bounded hw fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    exact mul_le_of_le_one_right (hw0 x) (Auxiliary23.abs_re_mFourier_le θ x)
  have hG := (hf.hasSum.sub hw.hasSum).add (hP.div_const 2)
  have hb := h4.hasSum.mul_left (3 * torusFreqNorm θ ^ 4)
  have hnorm := tsum_of_norm_bounded hb (f := fun x : Fin 6 → ℤ =>
      w x * (mFourier x θ).re - w x + w x * (∑ i, k i * (x i : ℝ)) ^ 2 / 2) (fun x => by
    have e : w x * (mFourier x θ).re - w x + w x * (∑ i, k i * (x i : ℝ)) ^ 2 / 2 =
        w x * (Real.cos (∑ i, k i * (x i : ℝ)) - 1 + (∑ i, k i * (x i : ℝ)) ^ 2 / 2) := by
      rw [hphase]; ring
    rw [e, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 x), Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k (fun i => (x i : ℝ))
    have h4' : (∑ i, k i * (x i : ℝ)) ^ 4 ≤ (torusFreqNorm θ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ^ 2 := by
      rw [← hk, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by rw [hk]; rw [← hk]; exact hcs) 2
    calc w x * |Real.cos (∑ i, k i * (x i : ℝ)) - 1 + (∑ i, k i * (x i : ℝ)) ^ 2 / 2|
        ≤ w x * (3 * (∑ i, k i * (x i : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (abs_cos_sub_le _) (hw0 x)
      _ ≤ w x * (3 * (torusFreqNorm θ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw0 x)
      _ = 3 * torusFreqNorm θ ^ 4 * (w x * (∑ i, (x i : ℝ) ^ 2) ^ 2) := by ring)
  rw [hG.tsum_eq] at hnorm
  rw [Real.norm_eq_abs] at hnorm
  have e2 : (∑' x, w x * (mFourier x θ).re) - ∑' x, w x +
      torusFreqNorm θ ^ 2 * (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) / 12 =
      ∑' x, w x * (mFourier x θ).re - ∑' x, w x +
        torusFreqNorm θ ^ 2 * (∑' x : Fin 6 → ℤ, w x * ∑ i, (x i : ℝ) ^ 2) / 6 / 2 := by ring
  rw [e2]
  convert hnorm using 3

end Auxiliary383
end Z6

end
