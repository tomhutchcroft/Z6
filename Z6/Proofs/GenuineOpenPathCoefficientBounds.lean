module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Cycles.ForwardDifference
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Coefficients of the open path transforms -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary160

private lemma local_mem {x r : ℝ} (hx : x ∈ Ico 0 r) :
    ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y ∈ Ico 0 r := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.2)]
    with y hy hy'
  exact ⟨hy.1, hy'⟩

-- Use slopes restricted to the right of zero, since domination need not extend to negative times.
private lemma integral_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F D : ℝ → Ω → ℝ} {B : Ω → ℝ} {r x : ℝ} (hx : x ∈ Ico 0 r)
    (hi : ∀ y ∈ Ico 0 r, Integrable (F y) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ y ∈ Ico 0 r, HasDerivAt (fun t => F t ω) (D y ω) y)
    (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Ico 0 r, ‖D y ω‖ ≤ B ω)
    (hB : Integrable B μ) :
    HasDerivWithinAt (fun y => ∫ ω, F y ω ∂μ) (∫ ω, D x ω ∂μ) (Icc 0 1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l := 𝓝[Icc (0 : ℝ) 1 \ {x}] x
  have hloc : ∀ᶠ y in l, y ∈ Ico 0 r :=
    (local_mem hx).filter_mono (nhdsWithin_mono _ sdiff_subset)
  let H := fun y ω => (F y ω - F x ω) / (y - x)
  have hm : ∀ᶠ y in l, AEStronglyMeasurable (H y) μ :=
    hloc.mono fun y hy => (((hi y hy).sub (hi x hx)).div_const _).aestronglyMeasurable
  have hbound : ∀ᶠ y in l, ∀ᵐ ω ∂μ, ‖H y ω‖ ≤ B ω := by
    filter_upwards [hloc, self_mem_nhdsWithin] with y hy hne
    have hyx : y ≠ x := hne.2
    filter_upwards [hd, hb] with ω hω hω'
    dsimp only [H]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))]
    exact (convex_Ico (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => F t ω) (f' := fun t => D t ω)
      (fun t ht => (hω t ht).hasDerivWithinAt) hω' hx hy
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun y => H y ω) l (𝓝 (D x ω)) := by
    filter_upwards [hd] with ω hω
    have h := (hω x hx).hasDerivWithinAt (s := Icc 0 1)
    exact (hasDerivWithinAt_iff_tendsto_slope.mp h).congr fun y => slope_def_field _ _ _
  refine (tendsto_integral_filter_of_dominated_convergence B hm hbound hB ht).congr' ?_
  filter_upwards [hloc] with y hy
  simp only [H, integral_div, integral_sub (hi y hy) (hi x hx), slope_def_field]

private lemma integral_iter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (χ : ℝ) (F : ℕ → ℝ → Ω → ℝ) (B : ℕ → Ω → ℝ) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ k ≤ n, ∀ y ∈ Ico 0 r, AEStronglyMeasurable (F k y) μ)
    (hd : ∀ k < n, ∀ᵐ ω ∂μ, ∀ y ∈ Ico 0 r,
      HasDerivAt (fun t => F k t ω) (F (k+1) y ω) y)
    (hb : ∀ k ≤ n, ∀ᵐ ω ∂μ, ∀ y ∈ Ico 0 r, ‖F k y ω‖ ≤ B k ω)
    (hB : ∀ k ≤ n, Integrable (B k) μ) :
    iteratedDerivWithin n (fun y => (∫ ω, F 0 y ω ∂μ) / χ) (Icc 0 1) 0 =
      (∫ ω, F n 0 ω ∂μ) / χ := by
  suffices ∀ k ≤ n, ∀ x ∈ Ico 0 r, x ∈ Icc (0 : ℝ) 1 →
      iteratedDerivWithin k (fun y => (∫ ω, F 0 y ω ∂μ) / χ) (Icc 0 1) x =
        (∫ ω, F k x ω ∂μ) / χ from this n le_rfl 0 ⟨le_rfl, hr⟩ ⟨le_rfl, zero_le_one⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk x hx hx'
    have hk' := Nat.le_of_succ_le hk
    have hi : ∀ y ∈ Ico 0 r, Integrable (F k y) μ := fun y hy =>
      (hB k hk').mono' (hm k hk' y hy) ((hb k hk').mono fun _ h => h y hy)
    have h := integral_deriv hx hi (hd k hk) (hb _ hk) (hB _ hk)
    rw [iteratedDerivWithin_succ]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one x hx')
    refine (h.div_const χ).congr_of_eventuallyEq ?_ (ih hk' x hx hx')
    filter_upwards [local_mem hx, self_mem_nhdsWithin] with y hy hy'
    exact ih hk' y hy hy'

private noncomputable def term (a : ℝ) (k : ℕ) (t : ℝ) (d : ℕ) : ℝ :=
  ((-a) ^ k * (d.descFactorial k : ℝ)) * (1 - t * a) ^ (d - k)

private lemma term_deriv (a t : ℝ) (k d : ℕ) :
    HasDerivAt (fun u => term a k u d) (term a (k+1) t d) t := by
  have h : HasDerivAt (fun u : ℝ => 1 - u * a) (-a) t := by
    simpa using (((hasDerivAt_id' t).mul_const a).const_sub 1)
  unfold term
  convert ((h.pow (d - k)).const_mul ((-a) ^ k * (d.descFactorial k : ℝ))) using 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, ← Nat.sub_sub, pow_succ]
  ring

private lemma desc_bound {k n : ℕ} (hk : k ≤ n) (d : ℕ) :
    d.descFactorial k ≤ n.factorial * (1 + d.choose n) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.descFactorial_eq_factorial_mul_choose]
  rcases le_total d n with h | h
  · refine (Nat.descFactorial_le k h).trans (le_trans ?_ (Nat.le_add_right _ _))
    exact (Nat.le_mul_of_pos_left _ (n - k).factorial_pos).trans_eq
      (Nat.factorial_mul_descFactorial hk)
  · refine le_trans ?_ (Nat.le_add_left _ _)
    rw [← Nat.descFactorial_mul_descFactorial hk]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
      (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega)))

private lemma term_bound {k n : ℕ} (hk : k ≤ n) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Ico 0 (a + 1)⁻¹) (d : ℕ) :
    ‖term a k t d‖ ≤ a ^ k * n.factorial * (1 + (d.choose n : ℝ)) := by
  have hta : t * a ≤ 1 := by
    have hlt : t < 1 / (a + 1) := by rw [one_div]; exact ht.2
    have h := (lt_div_iff₀ (by positivity : 0 < a + 1)).mp hlt
    nlinarith [ht.1]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t * a := sub_nonneg.mpr hta
  rw [term, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ ht1 (sub_le_self _ (by positivity)))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast desc_bound hk d) (by positivity)

private abbrev Sample := Bond → Bool

private noncomputable def polySum (W : Sample → ℝ) (a : ℝ) (k : ℕ) (t : ℝ)
    (ω : Sample) : ℝ :=
  W ω * ∑' x : cluster ω 0, term a k t (pivotalDist ω 0 x)

private noncomputable def binSum (W : Sample → ℝ) (n : ℕ) (ω : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal (W ω) * ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)

private lemma sum_measurable {E : Type} [AddCommMonoid E] [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E] (f : ℕ → E) :
    Measurable fun ω : Sample => ∑' x : cluster ω 0, f (pivotalDist ω 0 x) := by
  have he : (fun ω : Sample => ∑' x : cluster ω 0, f (pivotalDist ω 0 x)) =
      fun ω => ∑' x : Fin 6 → ℤ, {w : Sample | x ∈ cluster w 0}.indicator
        (fun w => f (pivotalDist w 0 x)) ω := by
    funext ω
    rw [tsum_subtype (cluster ω 0) (fun x => f (pivotalDist ω 0 x))]
    rfl
  rw [he]
  apply Measurable.tsum
  intro x
  have hm : MeasurableSet {w : Sample | x ∈ cluster w 0} :=
    (Bridge.measurable_cluster 0) (measurableSet_mem x)
  exact ((measurable_of_countable f).comp (Auxiliary107.pivotalDist_measurable 0 x)).indicator hm

private lemma polySum_deriv (W : Sample → ℝ) (a : ℝ) (k : ℕ) {ω : Sample}
    (hω : (cluster ω 0).Finite) (t : ℝ) :
    HasDerivAt (fun u => polySum W a k u ω) (polySum W a (k+1) t ω) t := by
  let _ := hω.fintype
  simp only [polySum, tsum_fintype]
  exact (HasDerivAt.fun_sum fun (x : cluster ω 0) _ =>
    term_deriv a t k (pivotalDist ω 0 x)).const_mul _

private lemma binSum_real {W : Sample → ℝ} (hW : ∀ ω, 0 ≤ W ω) (n : ℕ)
    {ω : Sample} [Fintype (cluster ω 0)] :
    (binSum W n ω).toReal =
      W ω * ∑ x : cluster ω 0, ((pivotalDist ω 0 x).choose n : ℝ) := by
  rw [binSum, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW ω),
    ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp

private lemma polySum_bound {W : Sample → ℝ} (hW : ∀ ω, 0 ≤ W ω) {a : ℝ} (ha : 0 ≤ a)
    {k n : ℕ} (hk : k ≤ n) {ω : Sample} (hω : (cluster ω 0).Finite)
    {t : ℝ} (ht : t ∈ Ico 0 (a + 1)⁻¹) :
    ‖polySum W a k t ω‖ ≤
      a ^ k * n.factorial * (polySum W a 0 0 ω + (binSum W n ω).toReal) := by
  let _ := hω.fintype
  rw [binSum_real hW, polySum, polySum, tsum_fintype, tsum_fintype, norm_mul,
    Real.norm_of_nonneg (hW ω)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW ω)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun (x : cluster ω 0) _ => term_bound hk ha ht (pivotalDist ω 0 x)) (hW ω)).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, term, pow_zero, Nat.descFactorial_zero,
    Nat.cast_one, zero_mul, sub_zero, one_pow, mul_one]
  ring

private lemma polySum_zero {W : Sample → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    (a : ℝ) {n : ℕ} (heven : Even n) {ω : Sample} (hω : (cluster ω 0).Finite) :
    polySum W a n 0 ω = n.factorial * a ^ n * (binSum W n ω).toReal := by
  let _ := hω.fintype
  rw [binSum_real hW, polySum, tsum_fintype]
  simp only [term, heven.neg_pow, zero_mul, sub_zero, one_pow, mul_one,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← Finset.mul_sum]
  ring

private lemma polySum_base (W : Sample → ℝ) (q : ℝ) (t : ℝ) (ω : Sample) :
    polySum W q⁻¹ 0 t ω =
      W ω * ∑' x : cluster ω 0, (1 - t / q) ^ pivotalDist ω 0 x := by
  simp [polySum, term, div_eq_mul_inv]

private lemma transform_deriv {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {W : Sample → ℝ} (hm : Measurable W) (hW : ∀ ω, 0 ≤ W ω)
    {n : ℕ} (heven : Even n) {q : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun ω => W ω * ∑' x : cluster ω 0, (1 - (0 : ℝ) / q) ^
      pivotalDist ω 0 x) (percolationMeasure L β))
    (hfin : (∫⁻ ω, binSum W n ω ∂percolationMeasure L β) < ⊤) :
    iteratedDerivWithin n (fun t => (∫ ω, W ω * ∑' x : cluster ω 0,
      (1 - t / q) ^ pivotalDist ω 0 x ∂percolationMeasure L β) / chiReal L β)
      (Icc 0 1) 0 =
      n.factorial * (q⁻¹ ^ n * (∫⁻ ω, binSum W n ω ∂percolationMeasure L β).toReal /
        chiReal L β) := by
  let μ := percolationMeasure L β
  have hc : ∀ᵐ ω ∂μ, (cluster ω 0).Finite := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp (lt_top_iff_ne_top.mpr hω))
  have hb : Measurable (binSum W n) :=
    hm.ennreal_ofReal.mul (sum_measurable (fun d => (d.choose n : ℝ≥0∞)))
  have hbi := integrable_toReal_of_lintegral_ne_top hb.aemeasurable hfin.ne
  have h0 : Integrable (polySum W q⁻¹ 0 0) μ := by
    simpa only [← polySum_base] using hi
  let B := fun (k : ℕ) ω =>
    (q⁻¹) ^ k * n.factorial * (polySum W q⁻¹ 0 0 ω + (binSum W n ω).toReal)
  have hB : ∀ k ≤ n, Integrable (B k) μ := fun _ _ => (h0.add hbi).const_mul _
  have hh := integral_iter (μ := μ) (chiReal L β) (polySum W q⁻¹) B (n := n)
    (r := (q⁻¹ + 1)⁻¹) (by positivity)
    (fun k _ y _ => (hm.mul (sum_measurable (term q⁻¹ k y))).aestronglyMeasurable)
    (fun k _ => hc.mono fun ω hω y _ => polySum_deriv W _ k hω y)
    (fun _ hk => hc.mono fun _ hω _ ht => polySum_bound hW (inv_nonneg.mpr hq) hk hω ht) hB
  simp only [polySum_base] at hh
  rw [hh, integral_congr_ae (hc.mono fun _ hω => polySum_zero hW q⁻¹ heven hω),
    integral_const_mul, integral_toReal hb.aemeasurable (ae_lt_top hb hfin.ne)]
  ring

private noncomputable def model (m : ℕ) (t : ℝ) : ℝ := ((1 + t) ^ m)⁻¹

private lemma model_smooth (m k : ℕ) :
    ContDiffOn ℝ (k : ℕ) (model m) (Icc 0 1) := by
  refine ((contDiffOn_const.add contDiffOn_id).pow m).inv ?_
  intro x hx
  have : 0 ≤ x := hx.1
  change (1 + x) ^ m ≠ 0
  positivity

private lemma model_deriv (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (model m) (-(m : ℝ) * model (m + 1) x) x := by
  have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
  have h := (hasDerivAt_zpow (-(m : ℤ)) (1 + x) (.inl hx0)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have he : -(m : ℤ) - 1 = -((m+1 : ℕ) : ℤ) := by omega
  simpa only [model, Function.comp_def, he, zpow_neg, zpow_natCast, Int.cast_neg,
    Int.cast_natCast, mul_one] using! h

private lemma model_iter (m k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    iteratedDerivWithin k (model m) (Icc 0 1) x =
      ((-1 : ℝ) ^ k * m.ascFactorial k) * model (m+k) x := by
  induction k generalizing x with
  | zero => simp [Nat.ascFactorial]
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun y hy => ih hy) (ih hx)]
    have h := ((model_deriv (m+k) hx).const_mul
      ((-1 : ℝ) ^ k * m.ascFactorial k)).hasDerivWithinAt (s := Icc 0 1)
    rw [h.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx), Nat.ascFactorial_succ,
      Nat.cast_mul, pow_succ, ← Nat.add_assoc]
    ring

private lemma model_bound (m k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |iteratedDerivWithin k (model m) (Icc 0 1) x| ≤ m.ascFactorial k := by
  have h1 : 1 ≤ (1 + x) ^ (m+k) := one_le_pow₀ (le_add_of_nonneg_right hx.1)
  have h2 : 0 ≤ model (m+k) x := inv_nonneg.mpr (zero_le_one.trans h1)
  have h3 : model (m+k) x ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [model_iter _ _ hx, abs_mul, abs_of_nonneg h2]
  simpa [abs_mul] using mul_le_of_le_one_right
    (show 0 ≤ (m.ascFactorial k : ℝ) by positivity) h3

-- For large coupling the order-n estimate itself suffices. For small coupling
-- the order-(n+1) estimate bounds the Taylor remainder in the forward difference.
private lemma extract {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (m : ℕ)
    {p C D E : ℝ} (hp : 0 < p) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) :
    ∃ A > (0 : ℝ), ∀ (lam : ℝ) (f : ℝ → ℝ) (v v₀ : ℝ),
      0 ≤ lam →
      ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - model m x| ≤ C * lam ^ p) →
      (∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin (n+1) f (Icc 0 1) x| ≤ D) →
      |iteratedDerivWithin n f (Icc 0 1) 0| ≤ E →
      iteratedDerivWithin n f (Icc 0 1) 0 = n.factorial * v →
      (m.ascFactorial n : ℝ) = n.factorial * v₀ →
      |v - v₀| ≤ A * lam ^ (p * (1 / ((n : ℝ) + 1)) / 2) := by
  obtain ⟨F, hF, hfd⟩ := forward_difference_bound n hn
  let r := 1 / ((n : ℝ) + 1)
  let K := 1 + C + D + (m.ascFactorial (n + 1) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  have hr : 0 < r := by unfold r; positivity
  let A := F * K * C ^ r + (E + (m.ascFactorial n : ℝ))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, fun lam f v v₀ hl hf hclose hhigh hlow hv hv₀ => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmod : iteratedDerivWithin n (model m) (Icc 0 1) 0 = n.factorial * v₀ := by
    rw [model_iter m n h0, heven.neg_one_pow, hv₀]
    simp [model]
  have hf' : ContDiffOn ℝ (n : ℕ) f (Icc 0 1) :=
    hf.of_le (Nat.cast_le.mpr n.le_succ)
  have hsub := iteratedDerivWithin_sub h0 (uniqueDiffOn_Icc zero_lt_one)
    (hf' 0 h0) (model_smooth m n 0 h0)
  have hleft : |v - v₀| ≤ |iteratedDerivWithin n (f - model m) (Icc 0 1) 0| := by
    rw [hsub, hv, hmod, ← mul_sub, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast n.factorial_pos)
  refine hleft.trans ?_
  rcases le_total lam 1 with hl1 | hl1
  · have hε : C * lam ^ p ≤ K := by
      refine (mul_le_of_le_one_right hC.le (Real.rpow_le_one hl hl1 hp.le)).trans ?_
      unfold K
      linarith [Nat.cast_nonneg (α := ℝ) (m.ascFactorial (n+1))]
    have hK1 : 1 ≤ K := by
      unfold K
      linarith [Nat.cast_nonneg (α := ℝ) (m.ascFactorial (n+1))]
    have htop : ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin (n+1) (f - model m) (Icc 0 1) x| ≤ K := by
      intro x hx
      rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc zero_lt_one)
        (hf x hx) (model_smooth m _ x hx)]
      exact (abs_sub _ _).trans ((add_le_add (hhigh x hx) (model_bound m _ hx)).trans
        (by unfold K; linarith))
    refine (hfd _ _ _ (hf.sub (model_smooth m _)) (by positivity) hε hK1 hclose htop).trans ?_
    change F * K * (C * lam ^ p) ^ r ≤ A * lam ^ (p * r / 2)
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hl _), ← Real.rpow_mul hl, ← mul_assoc]
    apply mul_le_mul _ _ (by positivity) hA.le
    · exact le_add_of_nonneg_right (by positivity)
    · exact Real.rpow_le_rpow_of_exponent_ge' hl hl1 (by positivity)
        (half_le_self (by positivity))
  · rw [hsub]
    refine (abs_sub _ _).trans ((add_le_add hlow (model_bound m _ h0)).trans ?_)
    exact le_trans (show E + (m.ascFactorial n : ℝ) ≤ A from
      le_add_of_nonneg_left (by positivity))
      (le_mul_of_one_le_right hA.le (Real.one_le_rpow hl1 (by positivity)))

private lemma unweighted_deriv {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (heven : Even n) {q : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun ω => ∑' x : cluster ω 0, (1 - (0 : ℝ) / q) ^
      pivotalDist ω 0 x) (percolationMeasure L β))
    (hfin : (∫⁻ ω, ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
      ∂percolationMeasure L β) < ⊤) :
    iteratedDerivWithin n (fun t => (∫ ω, ∑' x : cluster ω 0,
      (1 - t / q) ^ pivotalDist ω 0 x ∂percolationMeasure L β) / chiReal L β)
      (Icc 0 1) 0 =
      n.factorial * (q⁻¹ ^ n * (∫⁻ ω, ∑' x : cluster ω 0,
        (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β) := by
  simpa only [binSum, ENNReal.ofReal_one, one_mul] using
    transform_deriv hβ (W := fun _ => 1) measurable_const (fun _ => zero_le_one) heven hq
      (by simpa only [one_mul] using hi)
      (by simpa only [binSum, ENNReal.ofReal_one, one_mul] using hfin)

private lemma two_asc (n : ℕ) :
    ((2 : ℕ).ascFactorial n : ℝ) = n.factorial * ((n : ℝ) + 1) := by
  have h : (2 : ℕ).ascFactorial n = (n + 1).factorial := by
    simpa [Nat.add_comm] using Nat.factorial_mul_ascFactorial 1 n
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_comm]

end Auxiliary160
open Auxiliary160

theorem genuine_open_path_coefficient_bounds_of_inputs
    (h_genuine_open_path_switching_counts :
      ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let g := ContactGraph.path n false
            let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
            let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
            let marks : Option (Fin g.n) → Fin g.n → ℕ :=
              fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
            let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
            let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := flowG L β * chiReal L β / aβ
            let binom := fun (ω : Bond → Bool) =>
              ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
            let wbinom := fun (ω : Bond → Bool) =>
              ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * binom ω
            let μ := percolationMeasure L β
            (∫⁻ ω, binom ω ∂μ) < ⊤ ∧ (∫⁻ ω, wbinom ω ∂μ) < ⊤ ∧
            mass none = nχ⁻¹ ^ n * (∫⁻ ω, binom ω ∂μ).toReal / chiReal L β ∧
            (∑ j : Fin g.n, mass (some j)) =
              nχ⁻¹ ^ n * (∫⁻ ω, wbinom ω ∂μ).toReal / chiReal L β)
    (h_open_path_thinned_pivotal_transforms :
      ∀ (j : ℕ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
        ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let χ := chiReal L β
            let lam := flowLambda L β
            let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := flowG L β * χ / aβ
            let w := fun (θ : ℝ) (ω : Bond → Bool) =>
              ∑' x : cluster ω 0, (1 - θ / nχ) ^ pivotalDist ω 0 x
            let wz := fun (θ : ℝ) (ω : Bond → Bool) =>
              normalizedVolume L β (cluster ω 0) * w θ ω
            let g := fun θ => (∫ ω, w θ ω ∂percolationMeasure L β) / χ
            let h := fun θ => (∫ ω, wz θ ω ∂percolationMeasure L β) / χ
            ContDiffOn ℝ (j : ℕ) g (Icc 0 1) ∧ ContDiffOn ℝ (j : ℕ) h (Icc 0 1) ∧
            ∀ θ ∈ Icc (0 : ℝ) 1,
              Integrable (w θ) (percolationMeasure L β) ∧
              Integrable (wz θ) (percolationMeasure L β) ∧
              |g θ - (1 + θ)⁻¹| ≤ C * lam ∧
              |h θ - ((1 + θ) ^ 2)⁻¹| ≤ C * lam ^ (1 / 3 : ℝ) ∧
              |iteratedDerivWithin j g (Icc 0 1) θ| ≤ Cj ∧
              |iteratedDerivWithin j h (Icc 0 1) θ| ≤ Cj)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        |mass none - 1| ≤ C * lam ^ (1 / (2 * ((n : ℝ) + 1))) ∧
        |(∑ j : Fin g.n, mass (some j)) - ((n : ℝ) + 1)| ≤
          C * lam ^ (1 / (6 * ((n : ℝ) + 1))) := by
  -- Switching gives the moment identities and finiteness for the two dominators.
  obtain ⟨L₁, hs⟩ :=
    h_genuine_open_path_switching_counts n hn heven δ M c₀ K K' hc₀ hc₀1
  -- Thinning supplies the approximation, integrability at zero and both derivative bounds.
  obtain ⟨C, D, hC, hD, L₂, ht⟩ :=
    h_open_path_thinned_pivotal_transforms (n+1) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, E, _, hE, L₃, hu⟩ :=
    h_open_path_thinned_pivotal_transforms n δ M c₀ K K' hc₀ hc₀1
  have hn' : 1 ≤ n := by omega
  obtain ⟨A, hA, h₁⟩ := Auxiliary160.extract hn' heven 1 (p := 1) zero_lt_one hC hD hE
  obtain ⟨B, hB, h₂⟩ := Auxiliary160.extract hn' heven 2 (p := 1/3) (by norm_num) hC hD hE
  refine ⟨max A B, hA.trans_le (le_max_left _ _), max L₁ (max L₂ L₃), ?_⟩
  intro L hL T hh β hβ hs₀ hT
  obtain ⟨hf, hwf, hmass, hsum⟩ := hs L (by omega) T hh β hβ hs₀ hT
  obtain ⟨hg, hh', ht'⟩ := ht L (by omega) T hh β hβ hs₀ hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, _, _, _, hg0, hh0⟩ := (hu L (by omega) T hh β hβ hs₀ hT).2.2 0 h0
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hl : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4 flowS xiSqReal
    have := Real.pi_pos
    positivity
  let q := flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
  have hq : 0 ≤ q := by
    have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
    exact div_nonneg (mul_nonneg (flowG_nonneg hb) hχ.le)
      (div_nonneg hj (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
  have hm : Measurable fun ω => normalizedVolume L β (cluster ω 0) :=
    measurable_encard_cluster.ennreal_toReal.div_const _
  have hw : ∀ ω, 0 ≤ normalizedVolume L β (cluster ω 0) := fun _ =>
    div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal hb))
  dsimp only at hmass hsum ⊢
  rw [hmass, hsum]
  constructor
  · have hd := unweighted_deriv hβ heven hq (ht' 0 h0).1 hf
    have he := h₁ _ _ _ 1 hl hg (fun x hx => by
      simpa only [model, pow_one, Real.rpow_one] using (ht' x hx).2.2.1)
      (fun x hx => (ht' x hx).2.2.2.2.1) hg0 hd (by simp)
    rw [show (1 : ℝ) * (1 / ((n : ℝ) + 1)) / 2 = 1 / (2 * ((n : ℝ) + 1)) by field_simp] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl _))
  · have hd := transform_deriv hβ hm hw heven hq (ht' 0 h0).2.1 hwf
    have he := h₂ _ _ _ ((n : ℝ) + 1) hl hh' (fun x hx => (ht' x hx).2.2.2.1)
      (fun x hx => (ht' x hx).2.2.2.2.2) hh0 hd (two_asc n)
    rw [show (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) / 2 = 1 / (6 * ((n : ℝ) + 1)) by
      field_simp; norm_num] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl _))

end Z6
