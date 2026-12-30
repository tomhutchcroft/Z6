module
public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Martingale moment inequality

A power expansion and conditional Jensen's inequality control the terminal
moment by the moment of the sum of squared increments.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

universe u

namespace Z6

private theorem power_remainder (x d b : ℝ) (hx : |x| ≤ b) (hy : |x + d| ≤ b)
    (k : ℕ) :
    |(x + d) ^ (k + 2) - x ^ (k + 2) - (k + 2 : ℝ) * x ^ (k + 1) * d| ≤
      (k + 2 : ℝ) ^ 2 * b ^ k * d ^ 2 := by
  let R (k : ℕ) := (x + d) ^ (k + 2) - x ^ (k + 2) - (k + 2 : ℝ) * x ^ (k + 1) * d
  change |R k| ≤ _
  have hb : 0 ≤ b := (abs_nonneg x).trans hx
  induction k with
  | zero =>
    have hR : R 0 = d ^ 2 := by dsimp [R]; ring
    rw [hR, abs_of_nonneg (sq_nonneg d)]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    nlinarith [sq_nonneg d]
  | succ k ih =>
    have hR : R (k + 1) = (x + d) * R k + (k + 2 : ℝ) * x ^ (k + 1) * d ^ 2 := by
      dsimp [R]
      simp only [Nat.cast_add, Nat.cast_one, show k + 1 + 2 = k + 2 + 1 by omega,
        show k + 1 + 1 = k + 2 by omega, pow_succ _ (k + 2)]
      ring
    have hcoef : (k + 2 : ℝ) ^ 2 + (k + 2) ≤ (k + 1 + 2 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      |R (k + 1)| ≤ |(x + d) * R k| + |(k + 2 : ℝ) * x ^ (k + 1) * d ^ 2| := by
        rw [hR]
        exact abs_add_le _ _
      _ = |x + d| * |R k| + (k + 2 : ℝ) * |x| ^ (k + 1) * d ^ 2 := by
        rw [abs_mul (x + d), abs_mul (_ * _), abs_mul (k + 2 : ℝ),
          abs_of_nonneg (by positivity : 0 ≤ (k + 2 : ℝ)), ← pow_abs x,
          abs_of_nonneg (sq_nonneg d)]
      _ ≤ b * ((k + 2 : ℝ) ^ 2 * b ^ k * d ^ 2) +
          (k + 2 : ℝ) * b ^ (k + 1) * d ^ 2 := by
        gcongr
      _ = ((k + 2 : ℝ) ^ 2 + (k + 2)) * b ^ (k + 1) * d ^ 2 := by
        rw [pow_succ b k]
        ring
      _ ≤ _ := by
        push_cast
        gcongr

private def momentCoefficient (r : ℕ) : ℝ := ((2 * r : ℕ) + 2 : ℝ) ^ 2 * 2 ^ (2 * r)

private theorem momentCoefficient_nonneg (r : ℕ) : 0 ≤ momentCoefficient r := by
  unfold momentCoefficient
  positivity

-- The remainder can be estimated using the value after the increment and the increment itself.
private theorem power_step (r : ℕ) (x d : ℝ) :
    (x + d) ^ (2 * r + 2) - x ^ (2 * r + 2) -
        ((2 * r : ℕ) + 2 : ℝ) * x ^ (2 * r + 1) * d ≤
      momentCoefficient r * ((x + d) ^ (2 * r) + d ^ (2 * r)) * d ^ 2 := by
  let b := max |x + d| |d|
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have hx : |x| ≤ 2 * b := calc
    |x| = |(x + d) + -d| := congrArg abs (by ring)
    _ ≤ |x + d| + |d| := by simpa only [abs_neg] using abs_add_le (x + d) (-d)
    _ ≤ 2 * b := by linarith [le_max_left |x + d| |d|, le_max_right |x + d| |d|]
  have hy : |x + d| ≤ 2 * b := (le_max_left _ _).trans (by linarith)
  have hmax : b ^ (2 * r) ≤ (x + d) ^ (2 * r) + d ^ (2 * r) := by
    rw [← pow_abs_two_mul (x + d), ← pow_abs_two_mul d]
    rcases le_total |x + d| |d| with h | h
    · rw [show b = |d| from max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show b = |x + d| from max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  refine (le_abs_self _).trans ((power_remainder x d (2 * b) hx hy (2 * r)).trans ?_)
  rw [mul_pow]
  calc
    ((2 * r : ℕ) + 2 : ℝ) ^ 2 * (2 ^ (2 * r) * b ^ (2 * r)) * d ^ 2 =
        momentCoefficient r * b ^ (2 * r) * d ^ 2 := by unfold momentCoefficient; ring
    _ ≤ _ := by gcongr; exact momentCoefficient_nonneg r

private theorem sum_succ_pow_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (r : ℕ) :
    ∑ i ∈ s, w i ^ (r + 1) ≤ (∑ i ∈ s, w i) ^ (r + 1) := by
  rw [pow_succ (∑ i ∈ s, w i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hw i hi) (Finset.single_le_sum hw hi) _) (hw i hi)

private theorem absorb_mixed_moment (r : ℕ) (A x v : ℝ) (hA : 0 ≤ A) (hv : 0 ≤ v) :
    A * (x ^ (2 * r) * v + v ^ (r + 1)) ≤
      x ^ (2 * r + 2) / 2 + (A * (2 * A) ^ r + A) * v ^ (r + 1) := by
  rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul x 2 r, pow_mul x 2 (r + 1),
    pow_succ (x ^ 2)]
  have hB : 0 ≤ A * (2 * A) ^ r := by positivity
  by_cases h : 2 * A * v ≤ x ^ 2
  · have hm := mul_le_mul_of_nonneg_left h (pow_nonneg (sq_nonneg x) r)
    have he := mul_nonneg hB (pow_nonneg hv (r + 1))
    linarith only [hm, he]
  · have hm := pow_le_pow_left₀ (sq_nonneg x) (le_of_not_ge h) r
    rw [mul_pow] at hm
    have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hA hv)
    rw [pow_succ v]
    have hx := mul_nonneg (pow_nonneg (sq_nonneg x) r) (sq_nonneg x)
    linarith only [hm', hx]

private theorem memLp_top_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f ∞ P) (k : ℕ) :
    MemLp (fun ω => f ω ^ k) ∞ P := by
  induction k with
  | zero => simpa only [pow_zero] using (memLp_top_const (μ := P) (1 : ℝ))
  | succ k ih => simpa only [pow_succ] using ih.fun_mul hf

-- Integrating against a bounded function measurable at the conditioning time permits
-- replacing the conditional expectation by the original function.
private theorem integral_mul_condExp_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {w f : Ω → ℝ}
    (hw : StronglyMeasurable[m] w) (hwTop : MemLp w ∞ P) (hf : Integrable f P) :
    (∫ ω, w ω * P[f | m] ω ∂P) = ∫ ω, w ω * f ω ∂P := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hw (hf.mul_of_top_right hwTop) hf
  calc
    (∫ ω, w ω * P[f | m] ω ∂P) = ∫ ω, P[w * f | m] ω ∂P :=
      (integral_congr_ae hpull).symm
    _ = ∫ ω, w ω * f ω ∂P := integral_condExp hm

private theorem integral_increment_mul_eq_zero {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (n : ℕ) {w : Ω → ℝ}
    (hw : StronglyMeasurable[ℱ n] w) (hwTop : MemLp w ∞ P) :
    (∫ ω, w ω * (M (n + 1) ω - M n ω) ∂P) = 0 := by
  have hcond : P[M (n + 1) - M n | ℱ n] =ᵐ[P] (0 : Ω → ℝ) := by
    refine (condExp_sub (hM.integrable (n + 1)) (hM.integrable n) _).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ n), hM.condExp_ae_eq (le_refl n)]
      with ω hnext hnow
    simp only [Pi.sub_apply, Pi.zero_apply, hnext, hnow, sub_self]
  have heq : (fun ω => w ω * P[M (n + 1) - M n | ℱ n] ω) =ᵐ[P] 0 := by
    filter_upwards [hcond] with ω hω
    simp [hω]
  calc
    (∫ ω, w ω * (M (n + 1) ω - M n ω) ∂P) =
        ∫ ω, w ω * P[M (n + 1) - M n | ℱ n] ω ∂P :=
      (integral_mul_condExp_eq (ℱ.le n) hw hwTop
        ((hM.integrable (n + 1)).sub (hM.integrable n))).symm
    _ = 0 := by simp only [integral_congr_ae heq, Pi.zero_apply, integral_zero]

private theorem integral_weighted_power_le {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (r : ℕ) {i N : ℕ} (hi : i ≤ N) {w : Ω → ℝ}
    (hw : StronglyMeasurable[ℱ i] w) (hwTop : MemLp w ∞ P) (hwn : ∀ ω, 0 ≤ w ω)
    (hiInt : Integrable (fun ω => M i ω ^ (2 * r)) P)
    (hNInt : Integrable (fun ω => M N ω ^ (2 * r)) P) :
    (∫ ω, w ω * M i ω ^ (2 * r) ∂P) ≤ ∫ ω, w ω * M N ω ^ (2 * r) ∂P := by
  let φ (x : ℝ) := x ^ (2 * r)
  have hconv : ConvexOn ℝ Set.univ φ := (even_two_mul r).convexOn_pow
  have hcont : Continuous φ := continuous_id.pow _
  have hJ := hconv.map_condExp_le_univ (ℱ.le i) hcont.lowerSemicontinuous
    (hM.integrable N) hNInt
  rw [← integral_mul_condExp_eq (ℱ.le i) hw hwTop hNInt]
  refine integral_mono_ae (hiInt.mul_of_top_right hwTop)
    (integrable_condExp.mul_of_top_right hwTop) ?_
  filter_upwards [hJ, hM.condExp_ae_eq hi] with ω hω hMi
  change φ (P[M N | ℱ i] ω) ≤ P[(fun ω => M N ω ^ (2 * r)) | ℱ i] ω at hω
  rw [hMi] at hω
  exact mul_le_mul_of_nonneg_left hω (hwn ω)

private theorem integral_martingale_moment_le {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hzero : ∀ ω, M 0 ω = 0)
    (K : ℝ) (hK : ∀ n ω, |M (n + 1) ω - M n ω| ≤ K) (r N : ℕ) :
    Integrable (fun ω => M N ω ^ (2 * r + 2)) P ∧
      Integrable (fun ω => (∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2) ^ (r + 1)) P ∧
      (∫ ω, M N ω ^ (2 * r + 2) ∂P) ≤
        (2 * (momentCoefficient r * (2 * momentCoefficient r) ^ r + momentCoefficient r)) *
          ∫ ω, (∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2) ^ (r + 1) ∂P := by
  let A := momentCoefficient r
  let d (n : ℕ) (ω : Ω) := M (n + 1) ω - M n ω
  let w (n : ℕ) (ω : Ω) := d n ω ^ 2
  let V (ω : Ω) := ∑ n ∈ Finset.range N, w n ω
  let f (n : ℕ) (ω : Ω) := M n ω ^ (2 * r + 2)
  let g (n : ℕ) (ω : Ω) := M n ω ^ (2 * r)
  have hA : 0 ≤ A := momentCoefficient_nonneg r
  have hw n ω : 0 ≤ w n ω := sq_nonneg _
  have hV ω : 0 ≤ V ω := Finset.sum_nonneg fun n _ => hw n ω
  have hMbound (n : ℕ) (ω : Ω) : |M n ω| ≤ (n : ℝ) * K := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      calc
        |M (n + 1) ω| = |M n ω + d n ω| := congrArg abs (by dsimp [d]; ring)
        _ ≤ |M n ω| + |d n ω| := abs_add_le _ _
        _ ≤ (n : ℝ) * K + K := add_le_add ih (hK n ω)
        _ = ((n + 1 : ℕ) : ℝ) * K := by push_cast; ring
  have hMTop (n : ℕ) : MemLp (M n) ∞ P :=
    memLp_top_of_bound ((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
      ((n : ℝ) * K) (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hMbound n ω)
  have hdTop (n : ℕ) : MemLp (d n) ∞ P := (hMTop (n + 1)).sub (hMTop n)
  have hwTop (n : ℕ) : MemLp (w n) ∞ P := memLp_top_pow (hdTop n) 2
  have hVTop : MemLp V ∞ P := memLp_finsetSum _ fun n _ => hwTop n
  have hfTop (n : ℕ) : MemLp (f n) ∞ P := memLp_top_pow (hMTop n) _
  have hgTop (n : ℕ) : MemLp (g n) ∞ P := memLp_top_pow (hMTop n) _
  have hInt {f : Ω → ℝ} (hf : MemLp f ∞ P) : Integrable f P := hf.integrable le_top
  -- The linear term has zero mean. Conditional Jensen's inequality moves the
  -- remaining weighted moment from time n + 1 to time N.
  have hstep (n : ℕ) (hn : n ∈ Finset.range N) :
      (∫ ω, f (n + 1) ω ∂P) - (∫ ω, f n ω ∂P) ≤
        A * ((∫ ω, w n ω * g N ω ∂P) + ∫ ω, w n ω ^ (r + 1) ∂P) := by
    let c : ℝ := (2 * r : ℕ) + 2
    let a (ω : Ω) := c * M n ω ^ (2 * r + 1)
    have ha : StronglyMeasurable[ℱ n] a :=
      (measurable_const.mul ((hM.stronglyMeasurable n).measurable.pow_const _)).stronglyMeasurable
    have haTop : MemLp a ∞ P := (memLp_top_pow (hMTop n) _).const_mul c
    have hlin : (∫ ω, a ω * d n ω ∂P) = 0 := integral_increment_mul_eq_zero hM n ha haTop
    have hlinInt : Integrable (fun ω => a ω * d n ω) P := hInt (haTop.fun_mul (hdTop n))
    have hwg (i : ℕ) : Integrable (fun ω => w n ω * g i ω) P :=
      hInt ((hwTop n).fun_mul (hgTop i))
    have hwp : Integrable (fun ω => w n ω ^ (r + 1)) P :=
      hInt (memLp_top_pow (hwTop n) _)
    have hdiff : Integrable (fun ω => f (n + 1) ω - f n ω) P :=
      (hInt (hfTop (n + 1))).sub (hInt (hfTop n))
    have hlocal :
        (∫ ω, f (n + 1) ω - f n ω - a ω * d n ω ∂P) ≤
          ∫ ω, A * (w n ω * g (n + 1) ω + w n ω ^ (r + 1)) ∂P := by
      refine integral_mono (hdiff.sub hlinInt) (((hwg (n + 1)).add hwp).const_mul A) ?_
      intro ω
      have hid : M n ω + d n ω = M (n + 1) ω := by dsimp [d]; ring
      have h := power_step r (M n ω) (d n ω)
      rw [hid] at h
      change _ ≤ A * (d n ω ^ 2 * M (n + 1) ω ^ (2 * r) + (d n ω ^ 2) ^ (r + 1))
      rw [pow_succ (d n ω ^ 2), ← pow_mul, mul_comm (d n ω ^ 2), ← add_mul, ← mul_assoc]
      exact h
    rw [integral_sub hdiff hlinInt,
      integral_sub (hInt (hfTop (n + 1))) (hInt (hfTop n)), hlin, sub_zero,
      integral_const_mul, integral_add (hwg (n + 1)) hwp] at hlocal
    have hdMeas : StronglyMeasurable[ℱ (n + 1)] (d n) :=
      (hM.stronglyMeasurable (n + 1)).sub
        ((hM.stronglyMeasurable n).mono (ℱ.mono (Nat.le_succ n)))
    have hwMeas : StronglyMeasurable[ℱ (n + 1)] (w n) :=
      (hdMeas.measurable.pow_const 2).stronglyMeasurable
    have hweighted := integral_weighted_power_le hM r
      (Nat.succ_le_of_lt (Finset.mem_range.mp hn)) hwMeas (hwTop n) (hw n)
      (hInt (hgTop (n + 1))) (hInt (hgTop N))
    exact hlocal.trans (mul_le_mul_of_nonneg_left (add_le_add_left hweighted _) hA)

  have hsumWeighted :
      (∑ n ∈ Finset.range N, ∫ ω, w n ω * g N ω ∂P) = ∫ ω, V ω * g N ω ∂P := by
    rw [← integral_finsetSum _ (fun n _ => hInt ((hwTop n).fun_mul (hgTop N)))]
    exact integral_congr_ae (ae_of_all _ fun ω => (Finset.sum_mul ..).symm)
  have hVInt : Integrable (fun ω => V ω ^ (r + 1)) P := hInt (memLp_top_pow hVTop _)
  have hsumPower :
      (∑ n ∈ Finset.range N, ∫ ω, w n ω ^ (r + 1) ∂P) ≤ ∫ ω, V ω ^ (r + 1) ∂P := by
    have hpowTop (n : ℕ) := memLp_top_pow (hwTop n) (r + 1)
    rw [← integral_finsetSum _ (fun n _ => hInt (hpowTop n))]
    exact integral_mono (hInt (memLp_finsetSum _ fun n _ => hpowTop n)) hVInt fun ω =>
      sum_succ_pow_le _ (fun n => w n ω) (fun n _ => hw n ω) r
  -- Summing the one-step inequalities telescopes the differences of powers.
  have hmom :
      (∫ ω, f N ω ∂P) ≤ A * ((∫ ω, V ω * g N ω ∂P) + ∫ ω, V ω ^ (r + 1) ∂P) := by
    calc
      (∫ ω, f N ω ∂P) =
          ∑ n ∈ Finset.range N, ((∫ ω, f (n + 1) ω ∂P) - ∫ ω, f n ω ∂P) := by
        rw [Finset.sum_range_sub (fun n => ∫ ω, f n ω ∂P) N]
        simp [f, hzero]
      _ ≤ ∑ n ∈ Finset.range N,
          A * ((∫ ω, w n ω * g N ω ∂P) + ∫ ω, w n ω ^ (r + 1) ∂P) :=
        Finset.sum_le_sum hstep
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsumWeighted]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hsumPower _) hA

  have hMixInt : Integrable (fun ω => V ω * g N ω) P := hInt (hVTop.fun_mul (hgTop N))
  have habsorb :
      (∫ ω, A * (V ω * g N ω + V ω ^ (r + 1)) ∂P) ≤
        ∫ ω, (1 / 2 : ℝ) * f N ω + (A * (2 * A) ^ r + A) * V ω ^ (r + 1) ∂P := by
    refine integral_mono ((hMixInt.add hVInt).const_mul A)
      (((hInt (hfTop N)).const_mul _).add (hVInt.const_mul _)) ?_
    intro ω
    simpa only [f, g, mul_comm (V ω) (M N ω ^ (2 * r)), div_eq_mul_inv, one_mul,
      mul_comm (2 : ℝ)⁻¹] using absorb_mixed_moment r A (M N ω) (V ω) hA (hV ω)
  rw [integral_const_mul, integral_add hMixInt hVInt,
    integral_add ((hInt (hfTop N)).const_mul _) (hVInt.const_mul _),
    integral_const_mul, integral_const_mul] at habsorb
  refine ⟨hInt (hfTop N), hVInt, ?_⟩
  change (∫ ω, f N ω ∂P) ≤ (2 * (A * (2 * A) ^ r + A)) * ∫ ω, V ω ^ (r + 1) ∂P
  linarith only [hmom.trans habsorb]

/-- **Martingale moment inequality (Burkholder).** For every integer `j ≥ 1` there is `C_j` such that
every real martingale `M` with `M_0 = 0` and bounded increments satisfies `𝔼|M_N|^(2j) ≤ C_j 𝔼
Q^j` whenever `Q` bounds the quadratic variation `∑_(n<N) (M_(n+1) - M_n)²`. -/
theorem martingale_moment_inequality (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
      Martingale M ℱ P → (∀ ω, M 0 ω = 0) →
      (∃ K : ℝ, ∀ n ω, |M (n + 1) ω - M n ω| ≤ K) →
      ∀ (N : ℕ) (Q : Ω → ℝ),
        (∀ ω, ∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2 ≤ Q ω) →
        ∫⁻ ω, ENNReal.ofReal (|M N ω| ^ (2 * j)) ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (Q ω ^ j) ∂P := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let A := momentCoefficient r
  let C := 2 * (A * (2 * A) ^ r + A)
  have hA : 0 ≤ A := momentCoefficient_nonneg r
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ ℱ M hM hzero hbounded N Q hQ
  obtain ⟨K, hK⟩ := hbounded
  let V (ω : Ω) := ∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2
  have hV (ω : Ω) : 0 ≤ V ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hf, hVInt, hMoment⟩ := integral_martingale_moment_le hM hzero K hK r N
  have hp : 2 * (r + 1) = 2 * r + 2 := by omega
  have heven : Even (2 * r + 2) := hp ▸ even_two_mul (r + 1)
  simp only [pow_abs_two_mul]
  change (∫⁻ ω, ENNReal.ofReal (M N ω ^ (2 * (r + 1))) ∂P) ≤ _
  rw [hp]
  calc
    (∫⁻ ω, ENNReal.ofReal (M N ω ^ (2 * r + 2)) ∂P) =
        ENNReal.ofReal (∫ ω, M N ω ^ (2 * r + 2) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun ω => heven.pow_nonneg _)).symm
    _ ≤ ENNReal.ofReal (C * ∫ ω, V ω ^ (r + 1) ∂P) := ENNReal.ofReal_le_ofReal hMoment
    _ = ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (V ω ^ (r + 1)) ∂P := by
      rw [ENNReal.ofReal_mul hC,
        ofReal_integral_eq_lintegral_ofReal hVInt (ae_of_all _ fun ω => pow_nonneg (hV ω) _)]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hV ω) (hQ ω) _))

end Z6
