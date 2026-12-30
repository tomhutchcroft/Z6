module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Filter and admissible error lemmas for the coupled clock estimate

clk:coupled
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Pointwise Topology

namespace Z6.Auxiliary708

noncomputable section

-- to cover both the joint measure and the exterior clock marginal.
private def D (n : ℝ) (k : ℕ) (x : ℝ) (N : ℕ) : ℝ :=
  N.descFactorial k * (-1 / n) ^ k * (1 - x / n) ^ (N-k)

private lemma D_deriv (n : ℝ) (k N : ℕ) (x : ℝ) :
    HasDerivAt (fun y => D n k y N) (D n (k+1) x N) x := by
  have h := ((((hasDerivAt_id' x).div_const n).const_sub 1).pow (N-k)).const_mul
    ((N.descFactorial k : ℝ) * (-1/n)^k)
  unfold D
  convert h using 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.sub_sub]
  ring

private lemma D_bound {n x : ℝ} (hn : 1 ≤ n) (hx : x ∈ Set.Ioo (1/8 : ℝ) (1/2))
    (k N : ℕ) : |D n k x N| ≤ k.factorial * (8 : ℝ)^k := by
  have hn' : 0 < n := by linarith
  have hx' : 0 < x := by linarith [hx.1]
  have hu : 0 ≤ 1 - x/n := sub_nonneg.mpr ((div_le_one hn').mpr (by linarith [hx.2]))
  have ht : (x/n)^k * (1-x/n)^(N-k) * N.choose k ≤ 1 := by
    by_cases hk : k ≤ N
    · have H := Finset.single_le_sum (s := Finset.range (N+1))
        (f := fun j => (x/n)^j * (1-x/n)^(N-j) * (N.choose j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      rwa [← add_pow, add_sub_cancel, one_pow] at H
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hk)]
  have hb : 1/n ≤ 8 * (x/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hx.1]) hn'.le
  simp only [D, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, abs_mul, abs_pow,
    abs_div, abs_neg, abs_one, abs_of_pos hn', Nat.abs_cast, abs_of_nonneg hu]
  calc
    _ ≤ (k.factorial : ℝ) * N.choose k * (8 * (x/n))^k * (1-x/n)^(N-k) := by gcongr
    _ = k.factorial * (8 : ℝ)^k * ((x/n)^k * (1-x/n)^(N-k) * N.choose k) := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

private lemma D_eq (n : ℝ) (k N : ℕ) :
    iteratedDeriv k (fun z : ℝ => clockTest n z N) = fun x => D n k x N := by
  induction k with
  | zero => simp [clockTest, D]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (D_deriv n k N x).deriv

private lemma filter_integral {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] {n : ℝ} (hn : 1 ≤ n) (m : ℕ)
    {μ : Measure X} (a : X → ℝ) (N : X → ℕ) (ha : Integrable a μ) :
    let W := fun N => clockFilter m (fun z : ℝ => clockTest n z N)
    ContDiffAt ℝ (m : ℕ) (fun z : ℝ => ∫ p, a p * clockTest n z (N p) ∂μ) (1 / 4) ∧
    clockFilter m (fun z : ℝ => ∫ p, a p * clockTest n z (N p) ∂μ) =
      ∫ p, a p * W (N p) ∂μ := by
  intro W
  let S := Set.Ioo (1/8 : ℝ) (1/2)
  let F (k : ℕ) (x : ℝ) (p : X) := a p * D n k x (N p)
  let B (k : ℕ) (p : X) := |a p| * (k.factorial * (8 : ℝ)^k)
  have bi (k) : Integrable (B k) μ := ha.abs.mul_const _
  have bound (k) (p) (x) (hx : x ∈ S) : ‖F k x p‖ ≤ B k p := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (D_bound hn hx _ _) (abs_nonneg _)
  have fi (k x) (hx : x ∈ S) : Integrable (F k x) μ :=
    (bi k).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun p => bound k p x hx)
  let I (k : ℕ) (x : ℝ) := ∫ p, F k x p ∂μ
  have hD (k : ℕ) (x : ℝ) (hx : x ∈ S) : HasDerivAt (I k) (I (k + 1) x) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F k) (F' := F (k+1))
      (isOpen_Ioo.mem_nhds hx)
      (Eventually.of_forall fun y => (measurable_of_countable _).aestronglyMeasurable)
      (fi k x hx) (fi _ _ hx).aestronglyMeasurable (ae_of_all _ (bound _)) (bi _)
      (ae_of_all _ fun p y _ => (D_deriv n k (N p) y).const_mul (a p))).2
  have eq (k : ℕ) (x : ℝ) (hx : x ∈ S) :
      iteratedDeriv k (I 0) x = I k x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have he : iteratedDeriv k (I 0) =ᶠ[𝓝 x] I k :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) ih
      rw [iteratedDeriv_succ, he.deriv_eq, (hD k x hx).deriv]
  have hsmooth (k j : ℕ) : ContDiffOn ℝ (k : ℕ) (I j) S := by
    induction k generalizing j with
    | zero =>
      exact contDiffOn_zero.mpr fun x hx => (hD j x hx).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun x hx => (hD j x hx).differentiableAt.differentiableWithinAt,
        by simp, (ih (j + 1)).congr fun x hx => (hD j x hx).deriv⟩
  have hI : (fun z : ℝ => ∫ p, a p * clockTest n z (N p) ∂μ) = I 0 := by
    simp [I, F, D, clockTest]
  have hx : (1/4 : ℝ) ∈ S := by constructor <;> norm_num
  have e : (fun p : X => a p * W (N p)) =
      fun p => ((-1 / 4 : ℝ) ^ m / m.factorial) * F m (1/4) p := by
    funext p
    simp only [W, clockFilter, smul_eq_mul, D_eq, F]
    ring
  rw [e]
  rw [hI]
  refine ⟨(hsmooth m 0).contDiffAt (isOpen_Ioo.mem_nhds hx), ?_⟩
  rw [clockFilter, eq _ _ hx, smul_eq_mul, integral_const_mul]

lemma filter_nonneg {n : ℝ} (hn : 1 ≤ n) (m N : ℕ) :
    0 ≤ clockFilter m (fun z : ℝ => clockTest n z N) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hu : 0 ≤ 1 - (1 / 4 : ℝ) / n := by
    exact sub_nonneg.mpr ((div_le_one hn').mpr (by linarith))
  unfold clockFilter
  rw [D_eq]
  simp only [D, smul_eq_mul]
  calc
    0 ≤ ((-1 / 4 : ℝ) * (-1 / n)) ^ m *
        ((N.descFactorial m : ℝ) / m.factorial) * (1 - (1 / 4 : ℝ) / n) ^ (N - m) := by
          have h : 0 ≤ (-1 / 4 : ℝ) * (-1 / n) :=
            mul_nonneg_of_nonpos_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn'.le)
          exact mul_nonneg (mul_nonneg (pow_nonneg h _) (by positivity)) (pow_nonneg hu _)
    _ = _ := by rw [mul_pow]; ring

private lemma filter_sub {f g : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ (m : ℕ) f (1 / 4)) (hg : ContDiffAt ℝ (m : ℕ) g (1 / 4)) :
    clockFilter m (fun z => f z - g z) = clockFilter m f - clockFilter m g := by
  simp only [clockFilter, iteratedDeriv_fun_sub hf hg, smul_sub]

private lemma filter_congr {f g : ℝ → ℝ} {m : ℕ}
    (h : f =ᶠ[𝓝 (1 / 4 : ℝ)] g) : clockFilter m f = clockFilter m g := by
  unfold clockFilter
  rw [(h.iteratedDeriv m).eq_of_nhds]

lemma filtered_joint_identity {L m : ℕ} {β : ℝ≥0}
    (hn : 1 ≤ clockScale L β)
    (hm : ContDiffAt ℝ (m : ℕ)
      (fun z : ℝ => clockMTransform L β z + deriv (clockHTransform L β) z) (1 / 4))
    (hg : ContDiffAt ℝ (m : ℕ)
      (fun z : ℝ => z / clockScale L β * deriv (clockHTransform L β) z) (1 / 4))
    (hi : Integrable (fun p : Finset Site × ℕ =>
        normalizedVolume L β p.1 - scaledClock (clockScale L β) p.2)
        (ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β))
    (hk : Integrable (fun _ : ℕ => (1 : ℝ)) (clockK L β))
    (h : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (1 / 2),
      (∫ p : Finset Site × ℕ, (normalizedVolume L β p.1 - scaledClock (clockScale L β) p.2) *
           clockTest (clockScale L β) z p.2
           ∂(ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β)) =
       clockMTransform L β z - (∫ N, clockTest (clockScale L β) z N ∂clockK L β) +
         (1 - z / clockScale L β) * deriv (clockHTransform L β) z) :
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
    clockFilter m (fun z : ℝ => clockMTransform L β z + deriv (clockHTransform L β) z) -
      clockFilter m (fun z : ℝ => z / clockScale L β * deriv (clockHTransform L β) z) =
        (∫ p : Finset Site × ℕ, (normalizedVolume L β p.1 - scaledClock (clockScale L β) p.2) *
          W p.2 ∂(ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β)) +
          ∫ N, W N ∂clockK L β := by
  intro W
  let n := clockScale L β
  let a (p : Finset Site × ℕ) := normalizedVolume L β p.1 - scaledClock n p.2
  let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
  let J (z : ℝ) := ∫ p, a p * clockTest n z p.2 ∂μ
  let K (z : ℝ) := ∫ N, clockTest n z N ∂clockK L β
  let F (z : ℝ) := clockMTransform L β z + deriv (clockHTransform L β) z
  let G (z : ℝ) := z / n * deriv (clockHTransform L β) z
  have hJ : clockFilter m J = ∫ p, a p * W p.2 ∂μ :=
    (filter_integral hn m a Prod.snd hi).2
  obtain ⟨hKd, hK⟩ : ContDiffAt ℝ (m : ℕ) K (1 / 4) ∧
      clockFilter m K = ∫ N, W N ∂clockK L β := by
    simpa only [id_eq, one_mul] using filter_integral hn m (fun _ : ℕ => (1 : ℝ)) id hk
  have he : J =ᶠ[𝓝 (1 / 4 : ℝ)] fun z => (F z - G z) - K z := by
    apply Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (1 / 4 : ℝ) ∈
      Set.Ioo (1 / 8 : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩))
    intro z hz
    change J z = F z - G z - K z
    calc
      J z = clockMTransform L β z - K z +
          (1 - z / n) * deriv (clockHTransform L β) z := h z hz
      _ = _ := by dsimp [F, G]; ring
  have hf := filter_congr (m := m) he
  rw [filter_sub (hm.sub hg) hKd, filter_sub hm hg, hJ, hK] at hf
  linarith

abbrev ErrorShape := ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)

@[expose] def errorShape (e : ClockErrorTerm) : ErrorShape :=
  (e.power, e.base, e.exponent)

@[expose] def unitError (p : ErrorShape) : ClockErrorTerm :=
  ⟨1, p.1, p.2.1, p.2.2⟩

@[expose] def rescaleError (η : Set.Ioi (0 : ℝ)) (R : ℝ) (e : ClockErrorTerm) : ClockErrorTerm :=
  { e with coefficient := R * max 0 e.coefficient, exponent := η }

lemma error_append (A B : List ClockErrorTerm) (m : ℕ) (x : ℝ) :
    clockAdmissibleError (A ++ B) m x = clockAdmissibleError A m x + clockAdmissibleError B m x := by
  simp [clockAdmissibleError]

lemma error_unit_bound {E : List ClockErrorTerm} {powers : List ErrorShape}
    (hE : E.map errorShape = powers) {R x : ℝ} (hx : 0 < x)
    (hR : ∀ e ∈ E, e.coefficient ≤ R) (m : ℕ) :
    clockAdmissibleError E m x ≤ R * clockAdmissibleError (powers.map unitError) m x := by
  subst powers
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    rw [mul_add]
    refine add_le_add ?_ (ih fun a ha => hR a (List.mem_cons_of_mem _ ha))
    have hbase : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.property
    change e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (e.exponent : ℝ) ≤
      R * (1 * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (e.exponent : ℝ))
    rw [one_mul, ← mul_assoc, ← mul_assoc]
    gcongr
    exact hR e (by simp)

lemma coefficient_bound (E : List ClockErrorTerm) :
    ∀ e ∈ E, e.coefficient ≤ (E.map fun e => |e.coefficient|).sum := by
  intro e he
  exact (le_abs_self _).trans
    (List.single_le_sum (by
      intro r hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact abs_nonneg _) _ (List.mem_map_of_mem he))

lemma common_exponent (E : List ClockErrorTerm) :
    ∃ η : Set.Ioi (0 : ℝ), ∀ e ∈ E, (η : ℝ) ≤ (e.exponent : ℝ) := by
  induction E with
  | nil => exact ⟨⟨1, one_pos⟩, by simp⟩
  | cons e E ih =>
    obtain ⟨η, hη⟩ := ih
    refine ⟨⟨min (η : ℝ) (e.exponent : ℝ), lt_min η.property e.exponent.property⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hη a ha)

lemma error_rescale_bound (E : List ClockErrorTerm) (m : ℕ) {x R : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hR : 0 ≤ R) (η : Set.Ioi (0 : ℝ))
    (hη : ∀ e ∈ E, (η : ℝ) ≤ (e.exponent : ℝ)) :
    R * clockAdmissibleError E m x ≤ clockAdmissibleError (E.map (rescaleError η R)) m x := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    rw [mul_add]
    refine add_le_add ?_ (ih fun a ha => hη a (List.mem_cons_of_mem _ ha))
    change R * (e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
      x ^ (e.exponent : ℝ)) ≤
        R * max 0 e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (η : ℝ)
    have hbase : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.property
    calc
      _ = R * e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
        x ^ (e.exponent : ℝ) := by ring
      _ ≤ R * max 0 e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
        x ^ (e.exponent : ℝ) := by gcongr; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (hη e (by simp))) (by positivity)

lemma wti_eq {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (ht : (βt : ℝ≥0∞) < criticalIntensity L) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) f =
      ∫ b in (βs : ℝ)..(βt : ℝ), (flowLambda L b * (flowG L b * chiReal L b)) * f b.toNNReal := by
  rw [Auxiliary774.wti_eq_integral hL f βs.coe_nonneg (by exact_mod_cast hst) (by simpa using ht)]
  apply intervalIntegral.integral_congr
  intro b _
  ring

lemma abs_weighted_sub_integral {a b : ℝ} (hab : a ≤ b)
    {w f g err : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable (fun x => w x * f x) volume a b)
    (hg : IntervalIntegrable (fun x => w x * g x) volume a b)
    (he : IntervalIntegrable (fun x => w x * err x) volume a b)
    (hw₀ : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {A R : ℝ}
    (h : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ A + R * err x) :
    |(∫ x in a..b, w x * f x) - ∫ x in a..b, w x * g x| ≤
      A * (∫ x in a..b, w x) + R * ∫ x in a..b, w x * err x := by
  rw [← intervalIntegral.integral_sub hf hg]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc
    _ ≤ ∫ x in a..b, A * w x + R * (w x * err x) := by
      refine intervalIntegral.integral_mono_on hab (hf.sub hg).abs
        ((hw.const_mul A).add (he.const_mul R)) fun x hx => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw₀ x hx)]
      calc
        _ ≤ w x * (A + R * err x) := mul_le_mul_of_nonneg_left (h x hx) (hw₀ x hx)
        _ = _ := by ring
    _ = _ := by rw [intervalIntegral.integral_add (hw.const_mul A) (he.const_mul R),
                    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma kernel_decay {m : ℕ} (hm : 1 ≤ m) {F : ℝ} (hF : 0 ≤ F) :
    F / (m : ℝ) ^ (3 : ℝ) ≤ F / (m : ℝ) ^ (5 / 2 : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left hF (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num))

lemma divide_coupling {m : ℕ} (hm : 1 ≤ m) {B A ell R X Y H D : ℝ}
    (hB : B ≤ 3 * clockFilterAlpha m) (hA : 0 ≤ A) (hell : 0 ≤ ell) (hR : 0 ≤ R)
    (hX : 0 ≤ X)
    (hκ : 8 * clockFilterKernel m 1 / (5 * ((m : ℝ) + 2)) ≤ clockFilterKappa m)
    (hrat : clockFilterAlpha m / clockFilterKappa m ≤ 2 / ((m : ℝ) + 1))
    (h : clockFilterKappa m * |D| ≤
      B * |H| + A * ell * (clockFilterKernel m 1 / (m : ℝ) ^ (5 / 2 : ℝ)) + R * X)
    (hY : (m : ℝ) * (5 : ℝ) ^ m * X ≤ Y) :
    |D| ≤ (6 + 2 * A) / (m : ℝ) * |H| + (6 + 2 * A) * ell / (m : ℝ) ^ (3 / 2 : ℝ) +
      (3 * R) * Y := by
  let F := clockFilterKernel m 1
  let κ := clockFilterKappa m
  let M : ℝ := m
  have hm₁ : 1 ≤ M := by
    change (1 : ℝ) ≤ (m : ℝ)
    exact_mod_cast hm
  have hm₀ : 0 < M := zero_lt_one.trans_le hm₁
  have hF : 0 < F := by rw [show F = clockFilterKernel m 1 from rfl, clockFilterKernel_one]; positivity
  have hk₀ : 0 < κ := (show 0 < 8 * F / (5 * (M + 2)) by positivity).trans_le hκ
  have hBF : B / κ ≤ 6 / M := by
    calc
      B / κ ≤ (3 * clockFilterAlpha m) / κ := div_le_div_of_nonneg_right hB hk₀.le
      _ = 3 * (clockFilterAlpha m / κ) := by ring
      _ ≤ 3 * (2 / (M + 1)) := by gcongr
      _ = 6 / (M + 1) := by ring
      _ ≤ 6 / M := div_le_div_of_nonneg_left (by norm_num) hm₀ (by linarith)
  have hFk : F / κ ≤ 2 * M := by
    have h := (div_le_iff₀ (show 0 < 5 * (M + 2) by positivity)).mp hκ
    apply (div_le_iff₀ hk₀).mpr
    nlinarith [mul_nonneg hk₀.le (sub_nonneg.mpr hm₁)]
  have hInvF : 1 / F = 5 / 4 * (5 : ℝ) ^ m := by
    change 1 / clockFilterKernel m 1 = _
    rw [clockFilterKernel_one, one_div, mul_inv_rev, ← inv_pow]
    norm_num [mul_comm]
  have hInv : 1 / κ ≤ 3 * M * (5 : ℝ) ^ m := by
    calc
      1 / κ = (F / κ) * (1 / F) := by field_simp
      _ ≤ (2 * M) * (1 / F) := mul_le_mul_of_nonneg_right hFk (by positivity)
      _ = (5 / 2) * M * (5 : ℝ) ^ m := by rw [hInvF]; ring
      _ ≤ _ := by gcongr; norm_num
  have hp : M ^ (5 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * M := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add_one hm₀.ne']
  change κ * |D| ≤ B * |H| + A * ell * (F / M ^ (5 / 2 : ℝ)) + R * X at h
  calc
    |D| = (κ * |D|) / κ := by field_simp
    _ ≤ (B * |H| + A * ell * (F / M ^ (5 / 2 : ℝ)) + R * X) / κ :=
      div_le_div_of_nonneg_right h hk₀.le
    _ = (B / κ) * |H| + (F / κ) * (A * ell / M ^ (5 / 2 : ℝ)) + (1 / κ) * (R * X) := by ring
    _ ≤ (6 / M) * |H| + (2 * M) * (A * ell / M ^ (5 / 2 : ℝ)) +
        (3 * M * (5 : ℝ) ^ m) * (R * X) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hBF (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hFk (by positivity)))
        (mul_le_mul_of_nonneg_right hInv (mul_nonneg hR hX))
    _ = (6 / M) * |H| + (2 * A) * ell / M ^ (3 / 2 : ℝ) +
        (3 * R) * (M * (5 : ℝ) ^ m * X) := by rw [hp]; field_simp
    _ ≤ _ := by gcongr <;> linarith

end

end Z6.Auxiliary708
