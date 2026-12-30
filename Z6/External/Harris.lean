module

public import Z6.External.ProductBernoulli
public import PercLib.Probability.Harris

/-!
# Harris inequality for product Bernoulli measures on `ι → Bool`

Adapted: the event form is PercLib's `infinitePi_harris` applied with `X i = Bool`
(`false < true`).
-/

@[expose] public section

open MeasureTheory Finset

namespace Z6

variable {ι : Type*}

/-- Harris for increasing measurable events under an independent product Bernoulli measure
on `ι → Bool` (no countability of `ι` needed). -/
theorem bernoulliPi_harris_events (p : ι → unitInterval) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    (bernoulliPi p).real A * (bernoulliPi p).real B ≤ (bernoulliPi p).real (A ∩ B) :=
  PercLib.Probability.infinitePi_harris _ hA hB hAm hBm

/-- The event form of Harris for `Z6.percolationMeasure`. -/
theorem percolationMeasure_harris_events (L : ℕ) (β : NNReal) {A B : Set (Bond → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    (percolationMeasure L β).real A * (percolationMeasure L β).real B ≤
      (percolationMeasure L β).real (A ∩ B) := by
  rw [percolationMeasure_eq_bernoulliPi]
  exact bernoulliPi_harris_events _ hA hB hAm hBm

section Functions

open Finset

/-- Discretization: for `y ∈ [-C, C]`, the level count at resolution `1 / n` recovers `y` up to
`1 / n`. -/
theorem abs_sub_levels_le (C : ℝ) (n N : ℕ) (hn : 0 < n) (y : ℝ) (hy : -C ≤ y)
    (hN : (n : ℝ) * (y + C) ≤ N) :
    |y - (-C + (1 / (n : ℝ)) *
      ∑ k ∈ range N, (if -C + ((k : ℝ) + 1) / n ≤ y then (1 : ℝ) else 0))| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := n * (y + C) with ht
  have ht0 : 0 ≤ t := mul_nonneg hn'.le (by linarith)
  have hcond : ∀ k : ℕ, (-C + ((k : ℝ) + 1) / n ≤ y) ↔ ((k + 1 : ℕ) : ℝ) ≤ t := by
    intro k
    rw [show -C + ((k : ℝ) + 1) / n ≤ y ↔ ((k : ℝ) + 1) / n ≤ y + C by
      constructor <;> intro h <;> linarith, div_le_iff₀ hn', ht]
    push_cast
    rw [mul_comm]
  have hfilter : (range N).filter (fun k : ℕ => -C + ((k : ℝ) + 1) / n ≤ y) = range ⌊t⌋₊ := by
    ext k
    simp only [mem_filter, mem_range, hcond]
    rw [Nat.le_floor_iff ht0 |>.symm, Nat.succ_le_iff] at *
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨lt_of_lt_of_le h ?_, h⟩
      exact Nat.floor_le_of_le hN
  rw [sum_boole, hfilter, card_range]
  have h1 := Nat.floor_le ht0
  have h2 := Nat.lt_floor_add_one t
  have e : y - (-C + 1 / (n : ℝ) * (⌊t⌋₊ : ℝ)) = (t - ⌊t⌋₊) / n := by
    rw [ht]; field_simp; ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hn'.le), div_le_div_iff_of_pos_right hn']
  linarith

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] [Preorder Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Positive correlation of increasing measurable events under `ν`. -/
def HarrisEvents : Prop :=
  ∀ ⦃A B : Set Ω⦄, IsUpperSet A → IsUpperSet B → MeasurableSet A → MeasurableSet B →
    ν.real A * ν.real B ≤ ν.real (A ∩ B)

variable {ν}

omit [Preorder Ω] in
theorem integrable_of_bdd {h : Ω → ℝ} (hm : Measurable h) {B : ℝ} (hb : ∀ ω, |h ω| ≤ B) :
    Integrable h ν :=
  Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hb ω)

omit [Preorder Ω] in
theorem abs_integral_le_of_bdd {h : Ω → ℝ} {B : ℝ} (hb : ∀ ω, |h ω| ≤ B) :
    |∫ ω, h ω ∂ν| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := h) (C := B)
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω)
  simpa [Real.norm_eq_abs] using this

/-- Finite sums of indicators of increasing events are positively correlated. -/
theorem harris_sums (hν : HarrisEvents ν) (N : ℕ) (U V : ℕ → Set Ω)
    (hU : ∀ k, IsUpperSet (U k)) (hV : ∀ k, IsUpperSet (V k))
    (hUm : ∀ k, MeasurableSet (U k)) (hVm : ∀ k, MeasurableSet (V k)) :
    (∫ ω, ∑ j ∈ range N, (U j).indicator (1 : Ω → ℝ) ω ∂ν) *
        (∫ ω, ∑ k ∈ range N, (V k).indicator (1 : Ω → ℝ) ω ∂ν) ≤
      ∫ ω, (∑ j ∈ range N, (U j).indicator (1 : Ω → ℝ) ω) *
        (∑ k ∈ range N, (V k).indicator (1 : Ω → ℝ) ω) ∂ν := by
  have hi : ∀ (W : ℕ → Set Ω), (∀ k, MeasurableSet (W k)) → ∀ k,
      Integrable ((W k).indicator (1 : Ω → ℝ)) ν := fun W hW k =>
    (integrable_const (1 : ℝ)).indicator (hW k)
  have h1 : ∀ j k, (fun ω => (U j).indicator (1 : Ω → ℝ) ω * (V k).indicator (1 : Ω → ℝ) ω) =
      (U j ∩ V k).indicator (1 : Ω → ℝ) := by
    intro j k
    funext ω; rw [Set.inter_indicator_one]; rfl
  have hint : ∀ j k, Integrable
      (fun ω => (U j).indicator (1 : Ω → ℝ) ω * (V k).indicator (1 : Ω → ℝ) ω) ν := by
    intro j k
    rw [h1]
    exact (integrable_const (1 : ℝ)).indicator ((hUm j).inter (hVm k))
  rw [integral_finsetSum _ (fun j _ => hi U hUm j), integral_finsetSum _ (fun j _ => hi V hVm j),
    sum_mul_sum]
  simp_rw [sum_mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint j k)]
  refine sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hint j k)]
  refine sum_le_sum fun k _ => ?_
  rw [h1, integral_indicator_one ((hUm j).inter (hVm k)),
    integral_indicator_one (hUm j), integral_indicator_one (hVm k)]
  exact hν (hU j) (hV k) (hUm j) (hVm k)

omit [Preorder Ω] in
/-- Transfer of the correlation inequality along a uniform approximation. -/
theorem harris_of_approx {f g f' g' : Ω → ℝ} {D ε : ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hf'm : Measurable f') (hg'm : Measurable g')
    (hfb : ∀ ω, |f ω| ≤ D) (hgb : ∀ ω, |g ω| ≤ D)
    (hf'b : ∀ ω, |f' ω| ≤ D + 1) (hg'b : ∀ ω, |g' ω| ≤ D + 1)
    (hff' : ∀ ω, |f ω - f' ω| ≤ ε) (hgg' : ∀ ω, |g ω - g' ω| ≤ ε) (hε : 0 ≤ ε)
    (h' : (∫ ω, f' ω ∂ν) * (∫ ω, g' ω ∂ν) ≤ ∫ ω, f' ω * g' ω ∂ν) :
    (∫ ω, f ω ∂ν) * (∫ ω, g ω ∂ν) ≤ (∫ ω, f ω * g ω ∂ν) + 2 * (ε * D + (D + 1) * ε) := by
  have iF := integrable_of_bdd (ν := ν) hfm hfb
  have iG := integrable_of_bdd (ν := ν) hgm hgb
  have iF' := integrable_of_bdd (ν := ν) hf'm hf'b
  have iG' := integrable_of_bdd (ν := ν) hg'm hg'b
  have hbound : ∀ (a a' b b' : ℝ), |a - a'| ≤ ε → |b - b'| ≤ ε → |b| ≤ D → |a'| ≤ D + 1 →
      |a * b - a' * b'| ≤ ε * D + (D + 1) * ε := by
    intro a a' b b' h1 h2 h3 h4
    have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul h1 h3 (abs_nonneg _) hε) (mul_le_mul h4 h2 (abs_nonneg _)
      ((abs_nonneg _).trans h4))
  have k1 : |(∫ ω, f ω ∂ν) - ∫ ω, f' ω ∂ν| ≤ ε := by
    rw [← integral_sub iF iF']; exact abs_integral_le_of_bdd hff'
  have k2 : |(∫ ω, g ω ∂ν) - ∫ ω, g' ω ∂ν| ≤ ε := by
    rw [← integral_sub iG iG']; exact abs_integral_le_of_bdd hgg'
  have k3 := hbound _ _ _ _ k1 k2 (abs_integral_le_of_bdd hgb) (abs_integral_le_of_bdd hf'b)
  have k4 : |(∫ ω, f ω * g ω ∂ν) - ∫ ω, f' ω * g' ω ∂ν| ≤ ε * D + (D + 1) * ε := by
    have iFG := integrable_of_bdd (ν := ν) (h := fun ω => f ω * g ω) (hfm.mul hgm) (B := D * D) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans (hfb ω))
    have iFG' := integrable_of_bdd (ν := ν) (h := fun ω => f' ω * g' ω) (hf'm.mul hg'm) (B := (D + 1) * (D + 1)) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hf'b ω) (hg'b ω) (abs_nonneg _) ((abs_nonneg _).trans (hf'b ω))
    rw [← integral_sub iFG iFG']
    exact abs_integral_le_of_bdd fun ω => hbound _ _ _ _ (hff' ω) (hgg' ω) (hgb ω) (hf'b ω)
  have := abs_le.1 k3
  have := abs_le.1 k4
  linarith [this.1, this.2]

omit [Preorder Ω] in
/-- Correlation is preserved by affine changes of the two functions. -/
theorem cov_affine {a b : Ω → ℝ} {B : ℝ} (ham : Measurable a) (hbm : Measurable b)
    (hab : (∫ ω, a ω ∂ν) * (∫ ω, b ω ∂ν) ≤ ∫ ω, a ω * b ω ∂ν)
    (ha : ∀ ω, |a ω| ≤ B) (hb : ∀ ω, |b ω| ≤ B) (c d s : ℝ) :
    (∫ ω, (c + s * a ω) ∂ν) * (∫ ω, (d + s * b ω) ∂ν) ≤
      ∫ ω, (c + s * a ω) * (d + s * b ω) ∂ν := by
  have iA := integrable_of_bdd (ν := ν) ham ha
  have iB := integrable_of_bdd (ν := ν) hbm hb
  have iAB : Integrable (fun ω => a ω * b ω) ν :=
    integrable_of_bdd (ham.mul hbm) (B := B * B) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))
  have e1 : ∫ ω, (c + s * a ω) ∂ν = c + s * ∫ ω, a ω ∂ν := by
    rw [integral_add (integrable_const c) (iA.const_mul s), integral_const, integral_const_mul]
    simp
  have e2 : ∫ ω, (d + s * b ω) ∂ν = d + s * ∫ ω, b ω ∂ν := by
    rw [integral_add (integrable_const d) (iB.const_mul s), integral_const, integral_const_mul]
    simp
  have e3 : ∫ ω, (c + s * a ω) * (d + s * b ω) ∂ν =
      c * d + c * s * ∫ ω, b ω ∂ν + s * d * ∫ ω, a ω ∂ν + s ^ 2 * ∫ ω, a ω * b ω ∂ν := by
    have : (fun ω => (c + s * a ω) * (d + s * b ω)) = fun ω =>
        c * d + c * s * b ω + s * d * a ω + s ^ 2 * (a ω * b ω) := by
      funext ω; ring
    rw [this]
    have i1 : Integrable (fun _ : Ω => c * d) ν := integrable_const _
    have i2 : Integrable (fun ω => c * s * b ω) ν := iB.const_mul _
    have i3 : Integrable (fun ω => s * d * a ω) ν := iA.const_mul _
    have i4 : Integrable (fun ω => s ^ 2 * (a ω * b ω)) ν := iAB.const_mul _
    have i12 : Integrable (fun ω => c * d + c * s * b ω) ν := i1.add i2
    have i123 : Integrable (fun ω => c * d + c * s * b ω + s * d * a ω) ν := i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  rw [e1, e2, e3]
  nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg s)]

theorem harris_bounded (hν : HarrisEvents ν) {f g : Ω → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfm : Measurable f) (hgm : Measurable g) {C : ℝ} (hfb : ∀ ω, |f ω| ≤ C)
    (hgb : ∀ ω, |g ω| ≤ C) :
    (∫ ω, f ω ∂ν) * (∫ ω, g ω ∂ν) ≤ ∫ ω, f ω * g ω ∂ν := by
  set D : ℝ := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hfD : ∀ ω, |f ω| ≤ D := fun ω => (hfb ω).trans (le_max_left _ _)
  have hgD : ∀ ω, |g ω| ≤ D := fun ω => (hgb ω).trans (le_max_left _ _)
  -- level approximation of a monotone bounded function
  have approx : ∀ (n : ℕ), 0 < n → ∀ {h : Ω → ℝ}, Monotone h → Measurable h →
      (∀ ω, |h ω| ≤ D) → ∃ U : ℕ → Set Ω, (∀ k, IsUpperSet (U k)) ∧
        (∀ k, MeasurableSet (U k)) ∧ ∀ ω,
        |h ω - (-D + (1 / (n : ℝ)) *
          ∑ k ∈ range ⌈(n : ℝ) * (2 * D)⌉₊, (U k).indicator (1 : Ω → ℝ) ω)| ≤
          1 / n := by
    intro n hn h hh hhm hhb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun k => {ω | -D + ((k : ℝ) + 1) / n ≤ h ω}, ?_, ?_, ?_⟩
    · intro k a b hab ha
      exact le_trans ha (hh hab)
    · intro k
      exact measurableSet_le measurable_const hhm
    · intro ω
      have := abs_sub_levels_le D n ⌈(n : ℝ) * (2 * D)⌉₊ hn (h ω) (by linarith [(abs_le.1 (hhb ω)).1])
        (by
          refine le_trans ?_ (Nat.le_ceil _)
          have := (abs_le.1 (hhb ω)).2
          exact mul_le_mul_of_nonneg_left (by linarith) hn'.le)
      simpa [Set.indicator_apply] using this
  have key : ∀ n : ℕ, 0 < n → (∫ ω, f ω ∂ν) * (∫ ω, g ω ∂ν) ≤
      (∫ ω, f ω * g ω ∂ν) + 2 * ((1 / (n : ℝ)) * D + (D + 1) * (1 / (n : ℝ))) := by
    intro n hn
    have hn1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
    obtain ⟨U, hU, hUm, hUf⟩ := approx n hn hf hfm hfD
    obtain ⟨V, hV, hVm, hVg⟩ := approx n hn hg hgm hgD
    set N : ℕ := ⌈(n : ℝ) * (2 * D)⌉₊
    have hsum : ∀ (W : ℕ → Set Ω), (∀ k, MeasurableSet (W k)) →
        Measurable (fun ω => ∑ k ∈ range N, (W k).indicator (1 : Ω → ℝ) ω) := fun W hW =>
      Finset.measurable_sum _ fun k _ => measurable_const.indicator (hW k)
    have hsumb : ∀ (W : ℕ → Set Ω), ∀ ω,
        |∑ k ∈ range N, (W k).indicator (1 : Ω → ℝ) ω| ≤ N := by
      intro W ω
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
      by_cases h : ω ∈ W k <;> simp [h]
    have hab := harris_sums hν N U V hU hV hUm hVm
    have h' := cov_affine (ν := ν) (hsum U hUm) (hsum V hVm) hab (hsumb U) (hsumb V)
      (-D) (-D) (1 / (n : ℝ))
    have hfa : ∀ ω, |f ω - (-D + (1 / (n : ℝ)) *
        ∑ k ∈ range N, (U k).indicator (1 : Ω → ℝ) ω)| ≤ 1 / n := hUf
    have hga : ∀ ω, |g ω - (-D + (1 / (n : ℝ)) *
        ∑ k ∈ range N, (V k).indicator (1 : Ω → ℝ) ω)| ≤ 1 / n := hVg
    have hpos : (0 : ℝ) ≤ 1 / n := by positivity
    refine harris_of_approx (f' := fun ω => -D + (1 / (n : ℝ)) *
        ∑ k ∈ range N, (U k).indicator (1 : Ω → ℝ) ω)
      (g' := fun ω => -D + (1 / (n : ℝ)) * ∑ k ∈ range N, (V k).indicator (1 : Ω → ℝ) ω)
      hfm hgm (measurable_const.add ((hsum U hUm).const_mul _))
      (measurable_const.add ((hsum V hVm).const_mul _)) hfD hgD ?_ ?_ hfa hga hpos h'
    · intro ω
      have h1 := abs_le.1 (hfD ω)
      have h2 := abs_le.1 (hfa ω)
      rw [abs_le]; constructor <;> linarith
    · intro ω
      have h1 := abs_le.1 (hgD ω)
      have h2 := abs_le.1 (hga ω)
      rw [abs_le]; constructor <;> linarith
  by_contra hcon
  rw [not_le] at hcon
  set δ := (∫ ω, f ω ∂ν) * (∫ ω, g ω ∂ν) - ∫ ω, f ω * g ω ∂ν with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (D + (D + 1)) / δ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have := key n hn0
  rw [div_lt_iff₀ hδ0] at hn
  have e : 2 * ((1 / (n : ℝ)) * D + (D + 1) * (1 / (n : ℝ))) = 2 * (D + (D + 1)) / n := by
    field_simp
  rw [e] at this
  have h3 : 2 * (D + (D + 1)) / n < δ := by
    rw [div_lt_iff₀ hnr]; linarith
  linarith

/-- Harris' inequality for increasing square-integrable functions, given it for events. -/
theorem harris_of_memLp (hν : HarrisEvents ν) {f g : Ω → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfm : Measurable f) (hgm : Measurable g) (hf2 : MemLp f 2 ν) (hg2 : MemLp g 2 ν) :
    (∫ ω, f ω ∂ν) * (∫ ω, g ω ∂ν) ≤ ∫ ω, f ω * g ω ∂ν := by
  have iF : Integrable f ν := hf2.integrable one_le_two
  have iG : Integrable g ν := hg2.integrable one_le_two
  have iFG : Integrable (fun ω => f ω * g ω) ν := hf2.integrable_mul hg2
  let T : ℕ → (Ω → ℝ) → Ω → ℝ := fun n h ω => max (-(n : ℝ)) (min (h ω) n)
  have Tmono : ∀ n {h : Ω → ℝ}, Monotone h → Monotone (T n h) := fun n h hh a b hab =>
    max_le_max le_rfl (min_le_min (hh hab) le_rfl)
  have Tm : ∀ n {h : Ω → ℝ}, Measurable h → Measurable (T n h) := fun n h hh =>
    measurable_const.max (hh.min measurable_const)
  have Tb : ∀ n (h : Ω → ℝ) ω, |T n h ω| ≤ n := fun n h ω => by
    simp only [T]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (min_le_right _ _)⟩
  have Tabs : ∀ n (h : Ω → ℝ) ω, |T n h ω| ≤ |h ω| := fun n h ω => by
    simp only [T]
    rw [abs_le]
    have := abs_le.1 (le_refl |h ω|)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · rcases le_total (-(n : ℝ)) (min (h ω) n) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total (h ω) n with h2 | h2
        · rw [min_eq_left h2]; linarith
        · rw [min_eq_right h2]; linarith [le_abs_self (h ω)]
      · rw [max_eq_left h1]
        rcases min_le_iff.1 h1 with h3 | h3
        · linarith [neg_abs_le (h ω)]
        · linarith [abs_nonneg (h ω)]
    · rcases le_total (-(n : ℝ)) (min (h ω) n) with h1 | h1
      · rw [max_eq_right h1]; exact (min_le_left _ _).trans (le_abs_self _)
      · rw [max_eq_left h1]; linarith [abs_nonneg (h ω)]
  have Tlim : ∀ (h : Ω → ℝ) ω, Filter.Tendsto (fun n => T n h ω) Filter.atTop (nhds (h ω)) := by
    intro h ω
    obtain ⟨N, hN⟩ := exists_nat_ge |h ω|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := abs_le.1 (hN.trans hn')
    simp only [T]
    rw [min_eq_left h1.2, max_eq_right h1.1]
  have hlim := fun n => harris_bounded hν (Tmono n hf) (Tmono n hg) (Tm n hfm) (Tm n hgm)
    (Tb n f) (Tb n g)
  have t1 : Filter.Tendsto (fun n => ∫ ω, T n f ω ∂ν) Filter.atTop (nhds (∫ ω, f ω ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |f ω|) (fun n => (Tm n hfm).aestronglyMeasurable)
      iF.abs (fun n => ae_of_all _ fun ω => by simpa using Tabs n f ω)
      (ae_of_all _ (Tlim f))
  have t2 : Filter.Tendsto (fun n => ∫ ω, T n g ω ∂ν) Filter.atTop (nhds (∫ ω, g ω ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |g ω|) (fun n => (Tm n hgm).aestronglyMeasurable)
      iG.abs (fun n => ae_of_all _ fun ω => by simpa using Tabs n g ω)
      (ae_of_all _ (Tlim g))
  have t3 : Filter.Tendsto (fun n => ∫ ω, T n f ω * T n g ω ∂ν) Filter.atTop
      (nhds (∫ ω, f ω * g ω ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |f ω * g ω|)
      (fun n => ((Tm n hfm).mul (Tm n hgm)).aestronglyMeasurable) iFG.abs
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (Tabs n f ω) (Tabs n g ω) (abs_nonneg _) (abs_nonneg _))
      (ae_of_all _ fun ω => (Tlim f ω).mul (Tlim g ω))
  exact le_of_tendsto_of_tendsto' (t1.mul t2) t3 hlim

end Abstract

end Functions

theorem harrisEvents_bernoulliPi (p : ι → unitInterval) : HarrisEvents (bernoulliPi p) :=
  fun _ _ hA hB hAm hBm => bernoulliPi_harris_events p hA hB hAm hBm

/-- Harris' inequality for an independent product Bernoulli measure on `ι → Bool`: increasing
(measurable, square-integrable) functions are positively correlated, `E[f] E[g] ≤ E[f g]`, i.e.
`Cov(f, g) ≥ 0`.

(Measurability of `f` and `g` is assumed; `ι` is arbitrary.) -/
theorem bernoulliPi_harris (p : ι → unitInterval) {f g : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp f 2 (bernoulliPi p)) (hg2 : MemLp g 2 (bernoulliPi p)) :
    (∫ ω, f ω ∂bernoulliPi p) * (∫ ω, g ω ∂bernoulliPi p) ≤ ∫ ω, f ω * g ω ∂bernoulliPi p :=
  harris_of_memLp (harrisEvents_bernoulliPi p) hf hg hfm hgm hf2 hg2

/-- Harris' inequality for `Z6.percolationMeasure`. -/
theorem percolationMeasure_harris (L : ℕ) (β : NNReal) {f g : (Bond → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp f 2 (percolationMeasure L β)) (hg2 : MemLp g 2 (percolationMeasure L β)) :
    (∫ ω, f ω ∂percolationMeasure L β) * (∫ ω, g ω ∂percolationMeasure L β) ≤
      ∫ ω, f ω * g ω ∂percolationMeasure L β := by
  rw [percolationMeasure_eq_bernoulliPi] at *
  exact bernoulliPi_harris _ hf hg hfm hgm hf2 hg2

end Z6
