module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo

/-! # Tilted queries for small clusters -/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

private theorem exp_increment_le (u v : ℝ) :
    Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
  calc
    Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show v + -(v - u) = u by ring]
    _ ≤ Real.exp v * (v - u) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_le_exp_neg (v - u)])
        (Real.exp_pos _).le

private theorem rpow_taylor_bound {r a B z : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hB₁ : 1 ≤ B) (haz : a ≤ z) (hzB : z ≤ B) :
    z ^ r - (1 + r * (z - 1)) ≤
      r * (r - 1) * (B ^ r / a ^ 2) / 2 * (z - 1) ^ 2 := by
  by_cases hz : z = 1
  · simp [hz]
  let f : ℝ → ℝ := fun x => x ^ r
  have hs : uIcc (1 : ℝ) z ⊆ Icc a B := uIcc_subset_Icc ⟨ha₁, hB₁⟩ ⟨haz, hzB⟩
  have hf : ContDiffOn ℝ (1 + 1) f (uIcc 1 z) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (ha.trans_le (hs hx).1))).contDiffWithinAt
  obtain ⟨w, hw, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (Ne.symm hz) hf
  have hw' := hs (uIoo_subset_uIcc_self hw)
  have hwpos := ha.trans_le hw'.1
  have hfirst : iteratedDerivWithin 1 f (uIcc 1 z) 1 = r := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hz))
      (Real.contDiffAt_rpow_const_of_ne (by norm_num)) left_mem_uIcc]
    simp
  have hsecond : iteratedDeriv 2 f w = r * (r - 1) * w ^ (r - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [f]
    rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const]
    rw [show r - 1 - 1 = r - 2 by ring]
    ring
  have hwbound : w ^ (r - 2) ≤ B ^ r / a ^ 2 := by
    rw [Real.rpow_sub hwpos, Real.rpow_two]
    exact div_le_div₀ (Real.rpow_nonneg (by linarith : 0 ≤ B) _)
      (Real.rpow_le_rpow hwpos.le hw'.2 (by linarith))
      (by positivity) (pow_le_pow_left₀ ha.le hw'.1 2)
  norm_num [taylorWithinEval_succ, hfirst, hsecond, f, smul_eq_mul] at ht
  calc
    z ^ r - (1 + r * (z - 1)) = r * (r - 1) * w ^ (r - 2) / 2 * (z - 1) ^ 2 := by
      linarith only [ht]
    _ ≤ _ := by
      gcongr

private theorem bernoulli_moment_bound {r a B py px : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hB₁ : 1 ≤ B) (hy : 0 < py) (hy₁ : 0 < 1 - py)
    (hlo : px / py ∈ Icc a B) (hlc : (1 - px) / (1 - py) ∈ Icc a B) :
    py * (px / py) ^ r + (1 - py) * ((1 - px) / (1 - py)) ^ r - 1 ≤
      (r * (r - 1) * (B ^ r / a ^ 2) / 2) * (px - py) ^ 2 / (py * (1 - py)) := by
  let lo := px / py
  let lc := (1 - px) / (1 - py)
  let K := r * (r - 1) * (B ^ r / a ^ 2) / 2
  have ho := mul_le_mul_of_nonneg_left
    (rpow_taylor_bound hr ha ha₁ hB₁ hlo.1 hlo.2) hy.le
  have hc := mul_le_mul_of_nonneg_left
    (rpow_taylor_bound hr ha ha₁ hB₁ hlc.1 hlc.2) hy₁.le
  change py * (lo ^ r - (1 + r * (lo - 1))) ≤ py * (K * (lo - 1) ^ 2) at ho
  change (1 - py) * (lc ^ r - (1 + r * (lc - 1))) ≤ (1 - py) * (K * (lc - 1) ^ 2) at hc
  -- The weighted linear terms cancel, leaving the Bernoulli chi-square term.
  have hmean : py * (lo - 1) + (1 - py) * (lc - 1) = 0 := by
    dsimp only [lo, lc]
    field_simp [hy.ne', hy₁.ne']
    ring
  have hvar : py * (lo - 1) ^ 2 + (1 - py) * (lc - 1) ^ 2 =
      (px - py) ^ 2 / (py * (1 - py)) := by
    dsimp only [lo, lc]
    field_simp [hy.ne', hy₁.ne']
    ring
  have hlin := congrArg (fun t : ℝ => r * t) hmean
  have hquad := congrArg (fun t : ℝ => K * t) hvar
  change py * lo ^ r + (1 - py) * lc ^ r - 1 ≤ K * (px - py) ^ 2 / (py * (1 - py))
  simp only [mul_zero] at hlin
  rw [mul_div_assoc]
  linear_combination ho + hc + hlin + hquad

private theorem rpow_increment_bound {r B q : ℝ} (hr : 0 ≤ r) (hq : 1 ≤ q)
    (hqB : q ≤ B) : q ^ r - 1 ≤ r * B ^ r * (q - 1) := by
  have hqpos := zero_lt_one.trans_le hq
  calc
    q ^ r - 1 = Real.exp (Real.log q * r) - Real.exp 0 := by
      rw [Real.rpow_def_of_pos hqpos, Real.exp_zero]
    _ ≤ Real.exp (Real.log q * r) * (Real.log q * r - 0) := exp_increment_le _ _
    _ = q ^ r * (r * Real.log q) := by rw [Real.rpow_def_of_pos hqpos]; ring
    _ ≤ B ^ r * (r * (q - 1)) := by
      exact mul_le_mul (Real.rpow_le_rpow hqpos.le hqB hr)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hqpos) hr)
        (mul_nonneg hr (Real.log_nonneg hq)) (Real.rpow_nonneg (by linarith : 0 ≤ B) _)
    _ = _ := by ring

/-- The first equality is the local Bernoulli change of weight, for both responses. The uniform
product bound is for every possible number of reached queries. -/
theorem small_seed_tilted_query_bounds (r : ℝ) (hr : 1 ≤ r) :
    ∃ C₁ : ℝ, ∀ C₀ : ℝ, ∃ C₂ : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
        1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
        let py := p βy
        let px := p βx
        let lo := px / py
        let lc := (1 - px) / (1 - py)
        let mr := py * lo ^ r + (1 - py) * lc ^ r
        let pt := py * lo ^ r / mr
        let ν (b : Bool) : ℝ := if b then pt else 1 - pt
        (∀ b : Bool,
          (if b then py else 1 - py) * (if b then lo else lc) ^ r = mr * ν b) ∧
        mr - 1 ≤ C₁ * (px - py) ^ 2 / (py * (1 - py)) ∧
        (px - py) ^ 2 / (py * (1 - py)) ≤
          C₁ * entryJ L * ((βx : ℝ) - βy) ^ 2 ∧
        (∀ N : ℕ, (N : ℝ) ≤ (rangeCount L : ℝ) * (R + 1) → mr ^ N ≤ C₂) ∧
        ∃ βt : ℝ≥0, p βt = pt ∧
          Real.log (Real.exp ((βt : ℝ) * entryJ L) - 1) -
              Real.log (Real.exp ((βy : ℝ) * entryJ L) - 1) =
            r * (Real.log (Real.exp ((βx : ℝ) * entryJ L) - 1) -
              Real.log (Real.exp ((βy : ℝ) * entryJ L) - 1)) ∧
          (βt : ℝ) - βy ≤ C₂ * ((βx : ℝ) - βy) := by
  let a := Real.exp (-2)
  let B := 1 + 4 / a
  let K := r * (r - 1) * (B ^ r / a ^ 2) / 2
  let C₁ := max K (2 / a ^ 2)
  have ha : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hC₁ : 0 ≤ C₁ := (by positivity : 0 ≤ 2 / a ^ 2).trans (le_max_right _ _)
  refine ⟨C₁, fun C₀ => ⟨max (Real.exp (C₁ ^ 2 * (C₀ ^ 2 + 4))) (r * B ^ r / a), ?_⟩⟩
  intro L hL βy βx R hy hyx hx hR hRbound p py px lo lc mr pt ν
  let j := entryJ L
  let y := (βy : ℝ)
  let x := (βx : ℝ)
  let δ := x - y
  have hyx' : y < x := NNReal.coe_lt_coe.mpr hyx
  have hδ : 0 ≤ δ := sub_nonneg.mpr hyx'.le
  have hδ₂ : δ ≤ 2 := by dsimp [δ, x, y]; linarith
  have hj : 0 < j := entryJ_pos hL
  have hD : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  have hjD : j * (rangeCount L : ℝ) = 1 := inv_mul_cancel₀ hD.ne'
  have hj₁ : j ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL)
  have hyj : j / 2 ≤ y * j := by nlinarith only [mul_le_mul_of_nonneg_right hy hj.le]
  have hyjpos : 0 < y * j := (by positivity : 0 < j / 2).trans_le hyj
  have hyjxj : y * j < x * j := mul_lt_mul_of_pos_right hyx' hj
  have hxj : x * j ≤ 2 := (mul_le_mul_of_nonneg_right hx hj.le).trans (by linarith)
  -- The probability gap is of order j times the intensity gap.
  have hclosed (b : ℝ≥0) : 1 - p b = Real.exp (-((b : ℝ) * j)) := by
    change 1 - (1 - Real.exp (-((b : ℝ) * j))) = _
    ring
  have hprob (b : ℝ≥0) : p b = Real.exp (-((b : ℝ) * j)) * (Real.exp ((b : ℝ) * j) - 1) := by
    change 1 - Real.exp (-((b : ℝ) * j)) = _
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hclosedx : a ≤ 1 - px := by
    rw [hclosed βx]
    exact Real.exp_le_exp.mpr (by linarith)
  have hclosedy : a ≤ 1 - py := by
    rw [hclosed βy]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpy_lower : a * (j / 2) ≤ py := by
    change a * (j / 2) ≤ p βy
    rw [hprob βy]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (hyj.trans (by linarith [Real.add_one_le_exp (y * j)])) (by positivity) (Real.exp_pos _).le
  have hpy : 0 < py := lt_of_lt_of_le (by positivity) hpy_lower
  have hcy : 0 < 1 - py := ha.trans_le hclosedy
  have hcx : 0 < 1 - px := ha.trans_le hclosedx
  have hpyx : py < px := by
    change 1 - Real.exp (-(y * j)) < 1 - Real.exp (-(x * j))
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hyjxj)) _
  have hpx_upper : px ≤ 2 * j := by
    change 1 - Real.exp (-(x * j)) ≤ 2 * j
    linarith [Real.one_sub_le_exp_neg (x * j), mul_le_mul_of_nonneg_right hx hj.le]
  have hgap : px - py ≤ j * δ := by
    change (1 - Real.exp (-(x * j))) - (1 - Real.exp (-(y * j))) ≤ j * δ
    rw [show (1 - Real.exp (-(x * j))) - (1 - Real.exp (-(y * j))) =
      Real.exp (-(y * j)) - Real.exp (-(x * j)) by ring]
    calc
      _ ≤ Real.exp (-(y * j)) * (-(y * j) - -(x * j)) := exp_increment_le _ _
      _ = Real.exp (-(y * j)) * (j * δ) := by dsimp [δ]; ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hj.le hδ)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hyjpos.le))
  have hlo₁ : 1 ≤ lo := (one_le_div hpy).mpr hpyx.le
  have hloB : lo ≤ B := by
    have hmul := mul_le_mul_of_nonneg_left hpy_lower (by positivity : 0 ≤ 4 / a)
    have hscale : 4 / a * (a * (j / 2)) = 2 * j := by field_simp [ha.ne']; ring
    rw [hscale] at hmul
    exact ((div_le_iff₀ hpy).mpr (hpx_upper.trans hmul)).trans (by dsimp [B]; linarith)
  have hlca : a ≤ lc := by
    apply (le_div_iff₀ hcy).mpr
    exact (mul_le_of_le_one_right ha.le (by linarith)).trans hclosedx
  have hlc₁ : lc ≤ 1 := (div_le_one hcy).mpr (by linarith)
  have hlo_pos : 0 < lo := zero_lt_one.trans_le hlo₁
  have hlc_pos : 0 < lc := ha.trans_le hlca
  let openWeight := py * lo ^ r
  let closedWeight := (1 - py) * lc ^ r
  have hOpenWeight : 0 < openWeight := mul_pos hpy (Real.rpow_pos_of_pos hlo_pos _)
  have hClosedWeight : 0 < closedWeight := mul_pos hcy (Real.rpow_pos_of_pos hlc_pos _)
  have hm : 0 < mr := add_pos hOpenWeight hClosedWeight
  have hmoment : mr - 1 ≤ C₁ * (px - py) ^ 2 / (py * (1 - py)) :=
    (bernoulli_moment_bound hr ha ha₁ hB₁ hpy hcy ⟨ha₁.trans hlo₁, hloB⟩
      ⟨hlca, hlc₁.trans hB₁⟩).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_nonneg hpy.le hcy.le))
  have hchi : (px - py) ^ 2 / (py * (1 - py)) ≤ C₁ * j * δ ^ 2 := by
    have hden : a ^ 2 * (j / 2) ≤ py * (1 - py) := by
      calc
        _ = (a * (j / 2)) * a := by ring
        _ ≤ _ := mul_le_mul hpy_lower hclosedy ha.le hpy.le
    calc
      _ ≤ (j * δ) ^ 2 / (a ^ 2 * (j / 2)) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (sub_nonneg.mpr hpyx.le) hgap 2)
          (by positivity) hden
      _ = (2 / a ^ 2) * j * δ ^ 2 := by field_simp [ha.ne', hj.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le) (sq_nonneg _)
  refine ⟨?_, hmoment, hchi, ?_, ?_⟩
  · have hmul : mr * pt = openWeight := by
      change mr * (openWeight / mr) = openWeight
      field_simp [hm.ne']
    intro b
    cases b
    · change closedWeight = mr * (1 - pt)
      rw [mul_sub, mul_one, hmul]
      change closedWeight = openWeight + closedWeight - openWeight
      ring
    · exact hmul.symm
  · -- The factor j in the one-query estimate cancels the range count.
    intro N hN
    have hmr_exp : mr ≤ Real.exp (C₁ ^ 2 * (j * δ ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hchi hC₁
      rw [mul_div_assoc] at hmoment
      linarith [Real.add_one_le_exp (C₁ ^ 2 * (j * δ ^ 2))]
    have hNj : (N : ℝ) * j ≤ R + 1 := by
      calc
        _ ≤ ((rangeCount L : ℝ) * (R + 1)) * j := mul_le_mul_of_nonneg_right hN hj.le
        _ = _ := by rw [show ((rangeCount L : ℝ) * (R + 1)) * j =
          (j * (rangeCount L : ℝ)) * (R + 1) by ring, hjD, one_mul]
    have hδR : δ ^ 2 * R ≤ C₀ ^ 2 := by
      have hs := pow_le_pow_left₀ (mul_nonneg hδ (Real.sqrt_nonneg R)) hRbound 2
      rwa [mul_pow, Real.sq_sqrt hR] at hs
    have hδsum : δ ^ 2 * (R + 1) ≤ C₀ ^ 2 + 4 := by
      nlinarith only [hδR, pow_le_pow_left₀ hδ hδ₂ 2]
    refine (pow_le_pow_left₀ hm.le hmr_exp N).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans (le_max_left _ _)
    calc
      (N : ℝ) * (C₁ ^ 2 * (j * δ ^ 2)) = C₁ ^ 2 * (δ ^ 2 * ((N : ℝ) * j)) := by ring
      _ ≤ C₁ ^ 2 * (δ ^ 2 * (R + 1)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hδsum (sq_nonneg _)
  · -- Construct the tilted intensity by inverting its odds.
    let oddsY := Real.exp (y * j) - 1
    let oddsX := Real.exp (x * j) - 1
    let q := oddsX / oddsY
    let oddsTilt := oddsY * q ^ r
    have hoy_lower : j / 2 ≤ oddsY :=
      hyj.trans (by dsimp [oddsY]; linarith [Real.add_one_le_exp (y * j)])
    have hoy : 0 < oddsY := (by positivity : 0 < j / 2).trans_le hoy_lower
    have hoyx : oddsY < oddsX := sub_lt_sub_right (Real.exp_lt_exp.mpr hyjxj) _
    have hox := hoy.trans hoyx
    have hq : 1 ≤ q := (one_le_div hoy).mpr hoyx.le
    have hqpos := zero_lt_one.trans_le hq
    have hqpow := Real.rpow_pos_of_pos hqpos r
    have hot : 0 < oddsTilt := mul_pos hoy hqpow
    have hoty : oddsY ≤ oddsTilt := by
      exact le_mul_of_one_le_right hoy.le (Real.one_le_rpow hq (by linarith))
    have hoddsgap : oddsX - oddsY ≤ (j * δ) / a := by
      calc
        _ ≤ Real.exp (x * j) * (x * j - y * j) := by
          dsimp [oddsX, oddsY]
          linarith [exp_increment_le (y * j) (x * j)]
        _ ≤ Real.exp 2 * (j * δ) := by
          rw [show x * j - y * j = j * δ by dsimp [δ]; ring]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxj) (mul_nonneg hj.le hδ)
        _ = _ := by dsimp [a]; rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
    have hqgap : q - 1 ≤ 4 / a := by
      have hm := mul_le_mul_of_nonneg_left hoy_lower (by positivity : 0 ≤ 4 / a)
      have hscale : 4 / a * (j / 2) = (j * 2) / a := by ring
      rw [hscale] at hm
      have hg := hoddsgap.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ₂ hj.le) ha.le)
      have h := (div_le_iff₀ hoy).mpr (hg.trans hm)
      rwa [sub_div, div_self hoy.ne'] at h
    have hqB : q ≤ B := by dsimp [B]; linarith
    have hotgap : oddsTilt - oddsY ≤ (r * B ^ r / a) * (j * δ) := by
      have hqEq : oddsY * (q - 1) = oddsX - oddsY := by dsimp [q]; field_simp [hoy.ne']
      calc
        _ = oddsY * (q ^ r - 1) := by dsimp [oddsTilt]; ring
        _ ≤ oddsY * (r * B ^ r * (q - 1)) :=
          mul_le_mul_of_nonneg_left (rpow_increment_bound (by linarith) hq hqB) hoy.le
        _ = r * B ^ r * (oddsX - oddsY) := by rw [← hqEq]; ring
        _ ≤ r * B ^ r * ((j * δ) / a) :=
          mul_le_mul_of_nonneg_left hoddsgap (by positivity)
        _ = _ := by ring
    let βt : ℝ≥0 := ⟨Real.log (1 + oddsTilt) / j, div_nonneg
      (Real.log_nonneg (by linarith)) hj.le⟩
    have htj : (βt : ℝ) * j = Real.log (1 + oddsTilt) := div_mul_cancel₀ _ hj.ne'
    have hexpt : Real.exp ((βt : ℝ) * j) = 1 + oddsTilt := by
      rw [htj, Real.exp_log (by positivity)]
    have hrat (b : ℝ≥0) :
        p b / (1 - p b) = Real.exp ((b : ℝ) * j) - 1 := by
      rw [hclosed b, hprob b, mul_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    have hratx : px / (1 - px) = oddsX := hrat βx
    have hraty : py / (1 - py) = oddsY := hrat βy
    have hratio : lo / lc = q := by
      change px / py / ((1 - px) / (1 - py)) = oddsX / oddsY
      rw [← hratx, ← hraty]
      field_simp [hpy.ne', hcx.ne', hcy.ne', (hpy.trans hpyx).ne']
    have hot_eq : oddsTilt = openWeight / closedWeight := by
      change oddsY * q ^ r = (py * lo ^ r) / ((1 - py) * lc ^ r)
      rw [← hratio, Real.div_rpow hlo_pos.le hlc_pos.le, ← hraty]
      rw [div_mul_div_comm]
    refine ⟨βt, ?_, ?_, ?_⟩
    · change 1 - Real.exp (-((βt : ℝ) * j)) = openWeight / (openWeight + closedWeight)
      rw [Real.exp_neg, hexpt, hot_eq]
      field_simp [hClosedWeight.ne', hm.ne', (add_pos hOpenWeight hClosedWeight).ne']
      ring
    · change Real.log (Real.exp ((βt : ℝ) * j) - 1) - Real.log oddsY =
        r * (Real.log oddsX - Real.log oddsY)
      rw [hexpt, add_sub_cancel_left, show oddsTilt = oddsY * q ^ r from rfl,
        Real.log_mul hoy.ne' hqpow.ne', Real.log_rpow hqpos]
      dsimp [q]
      rw [Real.log_div hox.ne' hoy.ne']
      ring
    · have hlogy : Real.log (1 + oddsY) = y * j := by
        dsimp [oddsY]
        rw [show 1 + (Real.exp (y * j) - 1) = Real.exp (y * j) by ring, Real.log_exp]
      have hlog_gap : Real.log (1 + oddsTilt) - Real.log (1 + oddsY) ≤ oddsTilt - oddsY := by
        have hy1 : 0 < 1 + oddsY := by positivity
        have ht1 : 0 < 1 + oddsTilt := by positivity
        rw [← Real.log_div ht1.ne' hy1.ne']
        apply (Real.log_le_sub_one_of_pos (div_pos ht1 hy1)).trans
        rw [div_sub_one hy1.ne', show 1 + oddsTilt - (1 + oddsY) = oddsTilt - oddsY by ring]
        exact (div_le_iff₀ hy1).mpr (le_mul_of_one_le_right (sub_nonneg.mpr hoty) (by linarith))
      have hβj : ((βt : ℝ) - y) * j ≤ (r * B ^ r / a * δ) * j := by
        rw [sub_mul, htj, ← hlogy]
        exact (hlog_gap.trans hotgap).trans_eq (by ring)
      exact (le_of_mul_le_mul_right hβj hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

end Z6
