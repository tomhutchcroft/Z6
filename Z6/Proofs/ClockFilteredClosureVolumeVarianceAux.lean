module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Analytic and algebraic identities for the volume-clock variance

clk:filtered-moments
-/

public section
open MeasureTheory Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff

namespace Z6.Auxiliary692
noncomputable section

abbrev Space := Finset Site × ℕ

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

lemma filter_integral {n : ℝ} (hn : 1 ≤ n) (m : ℕ)
    {μ : Measure Space} (a : Space → ℝ) (ha : Integrable a μ) :
    let W := fun N => clockFilter m (fun z : ℝ => clockTest n z N)
    Integrable (fun p => a p * W p.2) μ ∧
    clockFilter m (fun z : ℝ => ∫ p, a p * clockTest n z p.2 ∂μ) =
      ∫ p, a p * W p.2 ∂μ := by
  intro W
  let S := Set.Ioo (1/8 : ℝ) (1/2)
  let F (k : ℕ) (x : ℝ) (p : Space) := a p * D n k x p.2
  let B (k : ℕ) (p : Space) := |a p| * (k.factorial * (8 : ℝ)^k)
  have bi (k) : Integrable (B k) μ := ha.abs.mul_const _
  have bound (k) (p) (x) (hx : x ∈ S) : ‖F k x p‖ ≤ B k p := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (D_bound hn hx _ _) (abs_nonneg _)
  have fi (k x) (hx : x ∈ S) : Integrable (F k x) μ :=
    (bi k).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun p => bound k p x hx)
  have eq (k : ℕ) (x : ℝ) (hx : x ∈ S) :
      iteratedDeriv k (fun z : ℝ => ∫ p, a p * clockTest n z p.2 ∂μ) x =
        ∫ p, F k x p ∂μ := by
    induction k generalizing x with
    | zero => simp [F, D, clockTest]
    | succ k ih =>
      have he : iteratedDeriv k (fun z : ℝ => ∫ p, a p * clockTest n z p.2 ∂μ)
          =ᶠ[𝓝 x] fun y => ∫ p, F k y p ∂μ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) ih
      rw [iteratedDeriv_succ, he.deriv_eq]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F k) (F' := F (k+1))
        (isOpen_Ioo.mem_nhds hx)
        (Eventually.of_forall fun y => (measurable_of_countable _).aestronglyMeasurable)
        (fi k x hx) (fi _ _ hx).aestronglyMeasurable (ae_of_all _ (bound _)) (bi _)
        (ae_of_all _ fun p y _ => (D_deriv n k p.2 y).const_mul (a p))).2.deriv
  have hx : (1/4 : ℝ) ∈ S := by constructor <;> norm_num
  have e : (fun p : Space => a p * W p.2) =
      fun p => ((-1 / 4 : ℝ) ^ m / m.factorial) * F m (1/4) p := by
    funext p
    simp only [W, clockFilter, smul_eq_mul, D_eq, F]
    ring
  rw [e]
  refine ⟨(fi _ _ hx).const_mul _, ?_⟩
  rw [clockFilter, eq _ _ hx, smul_eq_mul, integral_const_mul]

open MvPolynomial in
lemma spec_coeff (p : MvPolynomial (Fin 2) ℝ) :
    let θ := X (R := ℝ) (0 : Fin 2)
    let spec := eval₂ (C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      (fun i : Fin 2 => if i = 0 then θ else -θ)
    let d (i j : ℕ) := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
    (spec p).coeff (Finsupp.single (0 : Fin 2) 2) =
      p.coeff (d 2 0) - p.coeff (d 1 1) + p.coeff (d 0 2) := by
  intro θ spec d
  have e (s : Fin 2 →₀ ℕ) (i j : ℕ) : s = d i j ↔ s 0 = i ∧ s 1 = j := by
    constructor
    · rintro rfl; simp [d]
    · rintro ⟨h₀, h₁⟩
      ext k
      fin_cases k <;> simp [d, h₀, h₁]
  have mono (s : Fin 2 →₀ ℕ) (a : ℝ) :
      (spec (monomial s a)).coeff (Finsupp.single (0 : Fin 2) 2) =
        (monomial s a).coeff (d 2 0) - (monomial s a).coeff (d 1 1) +
          (monomial s a).coeff (d 0 2) := by
    unfold spec
    rw [eval₂_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
    · simp only [ite_true, one_ne_zero, ite_false]
      rw [show C a * (θ ^ s 0 * (-θ) ^ s 1) =
          C ((-1 : ℝ) ^ s 1) * (C a * θ ^ (s 0 + s 1)) by
            rw [neg_pow θ, pow_add, map_pow, map_neg, map_one C]; ring]
      simp only [coeff_C_mul, θ, coeff_X_pow, coeff_monomial, e,
        (Finsupp.single_injective (0 : Fin 2)).eq_iff]
      by_cases hs : s 0 + s 1 = 2
      · have hh : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 := by omega
        rcases hh with h|h|h <;> simp [h, show s 0 = 2 - s 1 by omega]
      · simp [hs, show ¬(s 0 = 2 ∧ s 1 = 0) by omega, show ¬(s 0 = 1 ∧ s 1 = 1) by omega,
          show ¬(s 0 = 0 ∧ s 1 = 2) by omega]
    · simp
  induction p using MvPolynomial.monomial_add_induction_on with
  | C a => exact mono 0 a
  | monomial_add s a p _ _ ih =>
    have h : spec (monomial s a + p) = spec (monomial s a) + spec p := eval₂_add _ _
    simp only [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mono, ih]
    ring

lemma filter_combo {m : ℕ} {f g h t : ℝ → ℝ} (a b c : ℝ)
    (hf : ContDiffAt ℝ m f (1/4)) (hg : ContDiffAt ℝ m g (1/4))
    (hh : ContDiffAt ℝ m h (1/4))
    (he : ∀ᶠ z in 𝓝 (1/4 : ℝ), t z = a * f z + b * g z + c * h z) :
    clockFilter m t = a * clockFilter m f + b * clockFilter m g + c * clockFilter m h := by
  have e : t =ᶠ[𝓝 (1/4 : ℝ)] fun z => a * f z + b * g z + c * h z := he
  have ha : ContDiffAt ℝ m (fun z => a * f z) (1/4) := contDiffAt_const.mul hf
  have hb : ContDiffAt ℝ m (fun z => b * g z) (1/4) := contDiffAt_const.mul hg
  have hc : ContDiffAt ℝ m (fun z => c * h z) (1/4) := contDiffAt_const.mul hh
  simp only [clockFilter, smul_eq_mul, e.iteratedDeriv_eq m,
    iteratedDeriv_fun_add (ha.add hb) hc, iteratedDeriv_fun_add ha hb,
    iteratedDeriv_const_mul a hf, iteratedDeriv_const_mul b hg, iteratedDeriv_const_mul c hh]
  ring

lemma integral_combo {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h t : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ x, t x = 2 * (f x - g x + h x)) :
    Integrable t μ ∧ (∫ x, t x ∂μ) = 2 * ((∫ x, f x ∂μ) - (∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  rw [show t = fun x => 2 * (f x - g x + h x) from funext he]
  refine ⟨((hf.sub hg).add hh).const_mul _, ?_⟩
  erw [integral_const_mul, integral_add (hf.sub hg) hh, integral_sub hf hg]

/-- Explicit filtered power on the radial interval. -/
@[expose] def Q (m k : ℕ) (r : ℝ) :=
  ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
    ((1 + r / 4) ^ (k - 1))⁻¹

@[expose] def mainTerm (m : ℕ) (r : ℝ) := (1 + 2*r) * Q m 2 r

def smallTerm (n : ℝ) (m : ℕ) (r : ℝ) :=
  (1 + 2*r) * (n⁻¹ * Q m 2 r +
    n⁻¹ ^ 2 * (r⁻¹ * (Q m 1 r - 3 * Q m 2 r + 2 * Q m 3 r)))

lemma measurable_terms (n : ℝ) (m : ℕ) :
    Measurable (mainTerm m) ∧ Measurable (smallTerm n m) := by
  unfold mainTerm smallTerm Q clockFilterKernel
  constructor <;> fun_prop

lemma correction_filter {n r : ℝ} {m : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ k : ℕ, 1 ≤ k →
      ContDiffAt ℝ m (fun z : ℝ => clockRadialKernel z r ^ k) (1/4) ∧
      clockFilter m (fun z : ℝ => clockRadialKernel z r ^ k) = Q m k r) :
    let correction (z : ℝ) :=
      let g := clockRadialKernel z r
      (1 + 2*r) * (g^2 * ((1 - z/n)/n) + 2*r*(z/n)^2*g^3)
    clockFilter m correction = smallTerm n m r := by
  intro correction
  have h := filter_combo (t := correction) ((1+2*r) * n⁻¹^2 * r⁻¹)
    ((1+2*r) * (n⁻¹ - 3*n⁻¹^2*r⁻¹)) ((1+2*r) * 2*n⁻¹^2*r⁻¹)
    (hs 1 le_rfl).1 (hs 2 (by decide)).1 (hs 3 (by decide)).1
  have he : ∀ᶠ z in 𝓝 (1/4 : ℝ), 0 < z := lt_mem_nhds (by norm_num)
  rw [h, (hs 1 le_rfl).2, (hs 2 (by decide)).2, (hs 3 (by decide)).2]
  · unfold smallTerm
    ring
  · filter_upwards [he] with z hz
    simp [correction, clockRadialKernel]
    have hd : 1 + z*r ≠ 0 := by positivity
    field_simp
    ring

lemma square_bound {r : ℝ} (hr : 0 < r) (m : ℕ) :
    0 ≤ Q m 2 r ∧ Q m 2 r ≤ ((m : ℝ) + 1) * clockFilterKernel m r := by
  have hk : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
  simp only [Q, show m + 2 - 1 = m + 1 by omega, Nat.reduceSub, Nat.choose_one_right,
    Nat.cast_succ, pow_one]
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by linarith))⟩

private lemma Q_bound {r : ℝ} (hr : 0 < r) (m k : ℕ) (hk : k ≤ 3) :
    0 ≤ Q m k r ∧ Q m k r ≤ 4 * (8 : ℝ)^m * clockFilterKernel m r := by
  have hp : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
  have hb : ((m + k - 1).choose (k - 1) : ℝ) ≤ 4 * (8 : ℝ)^m := by
    calc
      _ ≤ (2 : ℝ)^(m+k-1) := by exact_mod_cast Nat.choose_le_two_pow _ _
      _ ≤ (2 : ℝ)^(m+2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * (2 : ℝ)^m := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; norm_num
  have ht : ((1+r/4)^(k-1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  unfold Q
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) ht).trans
    (mul_le_mul_of_nonneg_right hb hp)⟩

private lemma terms_bound {r n : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hn : 1 ≤ n)
    {m : ℕ} (hm : 1 ≤ m) :
    |mainTerm m r| ≤ (6 * m : ℝ) * (r⁻¹ * clockFilterKernel m r) ∧
    |smallTerm n m r| ≤ (84 * 8^m / n) * (r⁻¹ * clockFilterKernel m r) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have hn0 : 0 < n := by linarith
  have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have hp : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
  have h3 : 1 + 2 * r ≤ 3 := by linarith
  have hK := le_mul_of_one_le_left hp hi
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · obtain ⟨h0,h1⟩ := square_bound hr0 m
    unfold mainTerm
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 3 * ((m + 1 : ℝ) * clockFilterKernel m r) := by gcongr
      _ ≤ 3 * ((2 * m : ℝ) * (r⁻¹ * clockFilterKernel m r)) := by gcongr; linarith
      _ = _ := by ring
  · let B := 4 * (8 : ℝ)^m * clockFilterKernel m r
    have hB : 0 ≤ B := by unfold B; positivity
    obtain ⟨h10,h11⟩ := Q_bound hr0 m 1 (by decide)
    obtain ⟨h20,h21⟩ := Q_bound hr0 m 2 (by decide)
    obtain ⟨h30,h31⟩ := Q_bound hr0 m 3 (by decide)
    have hh : |Q m 1 r - 3 * Q m 2 r + 2 * Q m 3 r| ≤ 6 * B := by
      unfold B
      rw [abs_le]
      constructor <;> linarith
    have hn2 : n⁻¹ ^ 2 ≤ n⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hn)
    unfold smallTerm
    rw [abs_mul, abs_of_pos (show 0 < 1 + 2*r by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn0),
      abs_of_nonneg h20, abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr hr0)]
    have hb : Q m 2 r ≤ r⁻¹ * B := h21.trans (le_mul_of_one_le_left hB hi)
    calc
      _ ≤ 3 * (n⁻¹ * (r⁻¹ * B) + n⁻¹ * (r⁻¹ * (6 * B))) := by gcongr
      _ = _ := by unfold B; ring

private lemma radial_dom {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g clockRadialMeasure)
    (a : ℝ) (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |f r| ≤ a * g r) :
    Integrable f clockRadialMeasure ∧
    |∫ r, f r ∂clockRadialMeasure| ≤ a * ∫ r, g r ∂clockRadialMeasure := by
  have hae : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hb := hae.mono h
  have hi : Integrable f clockRadialMeasure :=
    (hg.const_mul a).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi, (abs_integral_le_integral_abs).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi.abs (hg.const_mul a) hb

lemma terms_integral {n A : ℝ} {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A)
    (hi : Integrable (fun r => r⁻¹ * clockFilterKernel m r) clockRadialMeasure)
    (hb : (∫ r, r⁻¹ * clockFilterKernel m r ∂clockRadialMeasure) ≤
      A * clockFilterKernel m 1 / (m : ℝ)^3) :
    Integrable (mainTerm m) clockRadialMeasure ∧
    Integrable (smallTerm n m) clockRadialMeasure ∧
    (∫ r, mainTerm m r ∂clockRadialMeasure) ≤ 6*A*clockFilterKernel m 1 / (m : ℝ)^2 ∧
    |∫ r, smallTerm n m r ∂clockRadialMeasure| ≤ 84*A*8^m/n := by
  have hn0 : 0 < n := by linarith
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  obtain ⟨hf,hg⟩ := measurable_terms n m
  obtain ⟨hf',hf''⟩ := radial_dom hf hi (6*m) fun r hr => (terms_bound hr hn hm).1
  obtain ⟨hg',hg''⟩ := radial_dom hg hi (84*8^m/n) fun r hr => (terms_bound hr hn hm).2
  refine ⟨hf',hg', (le_abs_self _).trans (hf''.trans ?_), hg''.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 6*m)).trans
    exact le_of_eq (by field_simp)
  · have h1 : clockFilterKernel m 1 ≤ 1 := by
      rw [clockFilterKernel_one]
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4/5)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)
    have ha : A * clockFilterKernel m 1 / (m : ℝ)^3 ≤ A := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (h1.trans (one_le_pow₀ hm')) hA.le
    apply (mul_le_mul_of_nonneg_left (hb.trans ha) (by positivity : 0 ≤ 84*8^m/n)).trans
    exact le_of_eq (by ring)

/-- The sign substitution in the coefficient comparison, after the closing weight. -/
lemma model_eq {n r : ℝ} {m : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ k : ℕ, 1 ≤ k →
      ContDiffAt ℝ m (fun z : ℝ => clockRadialKernel z r ^ k) (1/4) ∧
      clockFilter m (fun z : ℝ => clockRadialKernel z r ^ k) = Q m k r)
    (f g h : ℝ → ℝ) (hf : ContDiffAt ℝ m f (1/4))
    (hg : ContDiffAt ℝ m g (1/4)) (hh : ContDiffAt ℝ m h (1/4))
    (he : ∀ z : ℝ, 1 + z*r ≠ 0 →
      2 * (f z - g z + h z) =
        r * clockRadialKernel z r ^ 2 * (1 + (1 - z/n)/n) +
          2*r^2*(z/n)^2*clockRadialKernel z r ^ 3) :
    (mainTerm m r + smallTerm n m r) * r^4 =
      2 * (r^2 * clockMarkWeight 2 r * clockFilter m f -
        r^2 * clockMarkWeight 2 r * clockFilter m g +
        r^2 * clockMarkWeight 2 r * clockFilter m h) := by
  let t (z : ℝ) :=
    (1 + 2*r) * (clockRadialKernel z r ^ 2) +
    (1 + 2*r) * (clockRadialKernel z r ^ 2 * ((1 - z/n)/n) +
      2*r*(z/n)^2*clockRadialKernel z r ^ 3)
  have ht : clockFilter m t = mainTerm m r + smallTerm n m r := by
    have b := (hs 2 (by decide)).1
    have c := (hs 3 (by decide)).1
    let corr (z : ℝ) := (1 + 2*r) * (clockRadialKernel z r ^ 2 * ((1 - z/n)/n) +
      2*r*(z/n)^2*clockRadialKernel z r ^ 3)
    have hd : ContDiffAt ℝ m corr (1/4) := by
      unfold corr
      exact contDiffAt_const.mul ((b.mul (by fun_prop)).add ((by fun_prop :
        ContDiffAt ℝ m (fun z : ℝ => 2*r*(z/n)^2) (1/4)).mul c))
    have ec : clockFilter m corr = smallTerm n m r := correction_filter hn hr hs
    rw [mainTerm, ← ec, ← (hs 2 (by decide)).2]
    have hmul : ContDiffAt ℝ m (fun z : ℝ => (1+2*r) * clockRadialKernel z r ^ 2) (1/4) :=
      contDiffAt_const.mul b
    unfold clockFilter t
    erw [iteratedDeriv_fun_add hmul hd, iteratedDeriv_const_mul _ b]
    simp only [smul_eq_mul]
    ring
  let a := 2 * (1+2*r) / r
  have et : clockFilter m t = a * clockFilter m f + (-a) * clockFilter m g +
      a * clockFilter m h := by
    apply filter_combo _ _ _ hf hg hh
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num)] with z hz
    have e := he z (by positivity)
    rw [show a * f z + -a * g z + a * h z = (1+2*r)/r * (2*(f z - g z + h z)) by
        unfold a; ring, e]
    unfold t
    field_simp
    ring
  rw [← ht, et, show clockMarkWeight 2 r = r + 2*r^2 from rfl]
  unfold a
  field_simp
  ring

end
end Z6.Auxiliary692
