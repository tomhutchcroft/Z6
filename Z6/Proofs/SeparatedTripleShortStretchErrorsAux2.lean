module

public import Mathlib

/-!
# Real arithmetic for the separated-triple short-stretch errors

A stretched exponential `exp(-c d^(-ι))` beats every power of `d` for small `d`.
-/

public section

open Filter Real
open scoped Topology

namespace Z6

namespace Auxiliary2366

theorem exp_small (K q c ι : ℝ) (hc : 0 < c) (hι : 0 < ι) :
    ∃ d₀ > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ d₀ → K * exp (-c * d ^ (-ι)) ≤ d ^ q := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / ι) c hc
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  obtain ⟨U, hU⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hK))
  set U' := max U 1 with hU'
  have hU'pos : 0 < U' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨U' ^ (-1 / ι), rpow_pos_of_pos hU'pos _, fun d hd hdd => ?_⟩
  set u := d ^ (-ι) with hu
  have hupos : 0 < u := rpow_pos_of_pos hd _
  have hUu : U' ≤ u := by
    have h1 : d ^ (-ι) ≥ (U' ^ (-1 / ι)) ^ (-ι) :=
      rpow_le_rpow_of_nonpos hd hdd (by linarith)
    rwa [← rpow_mul hU'pos.le, show -1 / ι * -ι = 1 by field_simp, rpow_one] at h1
  have h2 := hU u ((le_max_left _ _).trans hUu)
  have hdq : d ^ q = (u ^ (q / ι))⁻¹ := by
    rw [hu, ← rpow_mul hd.le, ← rpow_neg hd.le]
    congr 1
    field_simp
  rw [hdq]
  have hpos : 0 < u ^ (q / ι) := rpow_pos_of_pos hupos _
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  have he : 0 < exp (-c * u) := exp_pos _
  have hlt : u ^ (q / ι) * exp (-c * u) < 1 / (|K| + 1) := h2
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * exp (-c * u) * u ^ (q / ι) ≤ |K| * (u ^ (q / ι) * exp (-c * u)) := by
        rw [show K * exp (-c * u) * u ^ (q / ι) = K * (u ^ (q / ι) * exp (-c * u)) by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ (|K| + 1) * (1 / (|K| + 1)) := by
        apply mul_le_mul (by linarith) hlt.le (by positivity) hK1.le
    _ = 1 := by field_simp

/-- The exponential argument of a short-stretch error is of order `d^(-ι)`. -/
theorem stretch_arg {b a G χ ζ B M d s ι k R : ℝ} {m : ℕ}
    (hb : 1 / 2 ≤ b) (ha : 0 < a) (hG : 0 < G) (hχ : 0 < χ) (hBpos : 0 < B) (hB : B ≤ M)
    (hd : 0 < d) (hk : 0 < k) (hζ : Real.sqrt ζ = B * G * χ)
    (hm : G * χ / a * d ^ s / k ≤ m) (hR : Real.sqrt R = Real.sqrt ζ * d ^ (s + ι)) :
    1 / (2 * k * M) * d ^ (-ι) ≤ b * a * m / Real.sqrt R := by
  have hM : 0 < M := hBpos.trans_le hB
  have hds : 0 < d ^ s := rpow_pos_of_pos hd _
  have hdι : 0 < d ^ ι := rpow_pos_of_pos hd _
  have hsplit : d ^ (s + ι) = d ^ s * d ^ ι := rpow_add hd _ _
  have hneg : d ^ (-ι) = (d ^ ι)⁻¹ := rpow_neg hd.le _
  rw [hR, hζ, hsplit, hneg]
  have hden : 0 < B * G * χ * (d ^ s * d ^ ι) := by positivity
  rw [le_div_iff₀ hden]
  have hm' : G * χ * d ^ s ≤ a * k * m := by
    have := (div_le_iff₀ hk).mp hm
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at this
    linarith
  have key : 1 / (2 * k * M) * (d ^ ι)⁻¹ * (B * G * χ * (d ^ s * d ^ ι)) =
      B / (2 * k * M) * (G * χ * d ^ s) := by
    field_simp
  rw [key]
  calc B / (2 * k * M) * (G * χ * d ^ s) ≤ B / (2 * k * M) * (a * k * m) := by
        gcongr
    _ = a * m * (B / (2 * M)) := by field_simp
    _ ≤ a * m * b := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = b * a * m := by ring

/-- The exact volume-cap comparison. -/
theorem cap_ratio {ζb ζx χb χx d κ ι : ℝ} (hd : 0 < d) (hχx : 0 < χx) (hχb : 0 < χb)
    (hζx : 0 < ζx) (hV : ζx / χx ^ 2 ≤ ζb / χb ^ 2) (hy : χx * d ^ (2 * κ) ≤ χb) :
    d ^ (-ι) ≤ ζb * d ^ (2 * ι) / (ζx * d ^ (4 * κ + 3 * ι)) := by
  have h4 : d ^ (4 * κ) ≤ ζb / ζx := by
    have hsq : (χx * d ^ (2 * κ)) ^ 2 ≤ χb ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy 2
    have hpow : (d ^ (2 * κ)) ^ 2 = d ^ (4 * κ) := by
      rw [← rpow_natCast, ← rpow_mul hd.le]
      norm_num
      ring_nf
    rw [mul_pow, hpow] at hsq
    rw [le_div_iff₀ hζx]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hV
    have : χx ^ 2 * (d ^ (4 * κ) * ζx) ≤ χx ^ 2 * ζb := by
      nlinarith [rpow_pos_of_pos hd (4 * κ)]
    exact le_of_mul_le_mul_left this (by positivity)
  have hsplit : d ^ (4 * κ + 3 * ι) = d ^ (4 * κ) * d ^ (2 * ι) * d ^ ι := by
    rw [← rpow_add hd, ← rpow_add hd]
    ring_nf
  have hneg : d ^ (-ι) = (d ^ ι)⁻¹ := rpow_neg hd.le _
  rw [hsplit, hneg]
  have h2 : 0 < d ^ (2 * ι) := rpow_pos_of_pos hd _
  have h1 : 0 < d ^ ι := rpow_pos_of_pos hd _
  have h4p : 0 < d ^ (4 * κ) := rpow_pos_of_pos hd _
  rw [le_div_iff₀ (by positivity)]
  have : (d ^ ι)⁻¹ * (ζx * (d ^ (4 * κ) * d ^ (2 * ι) * d ^ ι)) =
      ζx * d ^ (4 * κ) * d ^ (2 * ι) := by
    field_simp
  rw [this]
  have := (le_div_iff₀ hζx).mp h4
  nlinarith

/-- The ceiling corrections: `n⁻¹ ≤ d^20`. -/
theorem inv_le_pow {n lb Ca d : ℝ} (hCa : 0 < Ca) (hd : 0 < d) (hlb : 0 ≤ lb)
    (hn : n⁻¹ ≤ Ca * lb ^ (21 : ℝ)) (hl : lb ≤ 2 * d) (hsmall : d ≤ 1 / (Ca * 2 ^ 21)) :
    n⁻¹ ≤ d ^ 20 := by
  refine hn.trans ?_
  rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, rpow_natCast]
  calc Ca * lb ^ 21 ≤ Ca * (2 * d) ^ 21 := by gcongr
    _ = (Ca * 2 ^ 21 * d) * d ^ 20 := by ring
    _ ≤ 1 * d ^ 20 := by
        gcongr
        rw [le_div_iff₀ (by positivity)] at hsmall
        linarith
    _ = d ^ 20 := one_mul _

theorem inv_le_of_lower {G cG d : ℝ} (hcG : 0 < cG) (hd : 0 < d) (hd1 : d ≤ 1)
    (hG : cG * d ^ (287 / 1000 : ℝ) ≤ G) : G⁻¹ ≤ cG⁻¹ * d⁻¹ := by
  have hdp : 0 < d ^ (287 / 1000 : ℝ) := rpow_pos_of_pos hd _
  have hpow : d ≤ d ^ (287 / 1000 : ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge hd hd1 (show (287 / 1000 : ℝ) ≤ 1 by norm_num)
  have h1 : cG * d ≤ G := (mul_le_mul_of_nonneg_left hpow hcG.le).trans hG
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) h1

theorem rpow_neg_half_le {G : ℝ} (hG : 0 < G) : G ^ (-(1 / 2) : ℝ) ≤ 1 + G⁻¹ := by
  rcases le_total 1 G with h | h
  · have : G ^ (-(1 / 2) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h (by norm_num)
    have : 0 ≤ G⁻¹ := by positivity
    linarith
  · have : G ^ (-(1 / 2) : ℝ) ≤ G ^ (-1 : ℝ) :=
      rpow_le_rpow_of_exponent_ge hG h (by norm_num)
    rw [rpow_neg_one] at this
    linarith

/-- The real form of the short-stretch error estimate. -/
theorem small_errors (C1 C2 Cs W Mb cG : ℝ) (hW : 0 ≤ W) (hMb : 1 ≤ Mb) (hcG : 0 < cG) :
    ∃ d₀ > (0 : ℝ), d₀ ≤ 1 ∧ ∀ d G B qV qS xV xS e : ℝ, 0 < d → d ≤ d₀ →
      cG * d ^ (287 / 1000 : ℝ) ≤ G → 0 ≤ B → B ≤ Mb → 0 ≤ qV → qV ≤ 100 → 0 ≤ qS →
      qS ≤ 100 * d⁻¹ ^ 2 →
      d ^ (-(1 / 100000 : ℝ)) / (6400 * Mb) ≤ xV →
      d ^ (-(1 / 100000 : ℝ)) / (6400 * Mb) ≤ xS → 0 ≤ e →
      e ≤ exp (-d ^ (-(1 / 100000 : ℝ))) →
      |Cs| * G⁻¹ * (1 + B) * qV ^ (1 / 2 : ℝ) * exp (-xV) * W ≤ d ^ 2 / 28 ∧
      |Cs| * G⁻¹ * (1 + B) * qS ^ (1 / 2 : ℝ) * exp (-xS) * W ≤ d ^ 2 / 28 ∧
      e * (|C1| * G ^ (-(1 / 2) : ℝ) * B * W) ≤ d ^ 2 / 28 ∧
      Real.sqrt (|Cs| * G⁻¹ * (1 + B) * qS ^ (1 / 2 : ℝ) * exp (-xS) * W) *
        Real.sqrt (|C2| * G ^ (-(1 / 2) : ℝ) * B ^ 2 * W) ≤ d ^ 2 / 28 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (6400 * Mb) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith
  obtain ⟨K0, hK0d⟩ : ∃ K0 : ℝ, K0 = |C1| + |C2| + |Cs| + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = K0 * (1 + cG⁻¹) * (1 + Mb) ^ 2 * 10 * (W + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K0 := by rw [hK0d]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨d₁, hd₁, h₁⟩ := exp_small (28 * K) 4 c (1 / 100000) hcpos (by norm_num)
  obtain ⟨d₂, hd₂, h₂⟩ := exp_small (784 * K ^ 2) 7 c (1 / 100000) hcpos (by norm_num)
  refine ⟨min (min d₁ d₂) 1, by positivity, min_le_right _ _, ?_⟩
  intro d G B qV qS xV xS e hd hdd hG hB0 hB hqV0 hqV hqS0 hqS hxV hxS he0 he
  have hd1 : d ≤ 1 := hdd.trans (min_le_right _ _)
  have hdd₁ : d ≤ d₁ := hdd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdd₂ : d ≤ d₂ := hdd.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = d ^ (-(1 / 100000 : ℝ)) := ⟨_, rfl⟩
  have hupos : 0 < u := by rw [hu]; exact rpow_pos_of_pos hd _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = exp (-c * u) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; exact exp_pos _
  rw [← hu] at hxV hxS he
  have h₁' := h₁ d hd hdd₁
  have h₂' := h₂ d hd hdd₂
  rw [← hu, ← hE] at h₁' h₂'
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast] at h₁'
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast] at h₂'
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hdinv : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1
  have hdinv0 : 0 ≤ d⁻¹ := by positivity
  have hcGi : 0 < cG⁻¹ := inv_pos.mpr hcG
  have hlow := inv_le_of_lower hcG hd hd1 hG
  have hGinv : G⁻¹ ≤ (1 + cG⁻¹) * d⁻¹ := by
    rw [add_mul, one_mul]
    linarith
  have hGh : G ^ (-(1 / 2) : ℝ) ≤ (1 + cG⁻¹) * d⁻¹ := by
    have h1 := rpow_neg_half_le hGpos
    rw [add_mul, one_mul]
    linarith
  have hcu : c * u ≤ u := mul_le_of_le_one_left hupos.le hc1
  have hcu' : c * u = u / (6400 * Mb) := by rw [hc]; ring
  have hexpV : exp (-xV) ≤ E := by
    rw [hE, exp_le_exp]
    linarith
  have hexpS : exp (-xS) ≤ E := by
    rw [hE, exp_le_exp]
    linarith
  have hexpe : e ≤ E := he.trans (by rw [hE, exp_le_exp]; linarith)
  have hsqV : qV ^ (1 / 2 : ℝ) ≤ 10 * d⁻¹ := by
    have h := rpow_le_rpow hqV0 hqV (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    linarith
  have hsqS : qS ^ (1 / 2 : ℝ) ≤ 10 * d⁻¹ := by
    have h := rpow_le_rpow hqS0 hqS (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hx : (100 * d⁻¹ ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 10 * d⁻¹ := by
      rw [show (100 * d⁻¹ ^ 2 : ℝ) = (10 * d⁻¹) ^ (2 : ℝ) by rw [rpow_two]; ring,
        ← rpow_mul (by positivity)]
      norm_num
    linarith
  have hCs : |Cs| ≤ K0 := by rw [hK0d]; linarith [abs_nonneg C1, abs_nonneg C2]
  have hC1 : |C1| ≤ K0 := by rw [hK0d]; linarith [abs_nonneg Cs, abs_nonneg C2]
  have hC2 : |C2| ≤ K0 := by rw [hK0d]; linarith [abs_nonneg C1, abs_nonneg Cs]
  have hexp2 : (1 + Mb) ^ 2 = 1 + 2 * Mb + Mb ^ 2 := by ring
  have hMb2 : 0 ≤ Mb ^ 2 := sq_nonneg Mb
  have hB1 : 1 + B ≤ (1 + Mb) ^ 2 := by rw [hexp2]; linarith
  have hB2 : B ≤ (1 + Mb) ^ 2 := by rw [hexp2]; linarith
  have hBsq : B ^ 2 ≤ (1 + Mb) ^ 2 := by
    have := pow_le_pow_left₀ hB0 hB 2
    rw [hexp2]; linarith
  have hW1 : W ≤ 10 * (W + 1) := by linarith
  have hGi0 : 0 ≤ G⁻¹ := by positivity
  have hGh0 : 0 ≤ G ^ (-(1 / 2) : ℝ) := by positivity
  have hshort (q x : ℝ) (hq0 : 0 ≤ q) (hq : q ^ (1 / 2 : ℝ) ≤ 10 * d⁻¹) (hx : exp (-x) ≤ E) :
      |Cs| * G⁻¹ * (1 + B) * q ^ (1 / 2 : ℝ) * exp (-x) * W ≤ K * d⁻¹ ^ 2 * E := by
    calc |Cs| * G⁻¹ * (1 + B) * q ^ (1 / 2 : ℝ) * exp (-x) * W
        ≤ K0 * ((1 + cG⁻¹) * d⁻¹) * (1 + Mb) ^ 2 * (10 * d⁻¹) * E * (W + 1) := by
          gcongr
          linarith
      _ = K * d⁻¹ ^ 2 * E := by rw [hK]; ring
  have hfin : K * d⁻¹ ^ 2 * E ≤ d ^ 2 / 28 := by
    rw [inv_pow, show K * (d ^ 2)⁻¹ * E = K * E / d ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : d ^ 2 * d ^ 2 = d ^ 4 := by ring
    linarith
  have hS := hshort qS xS hqS0 hsqS hexpS
  refine ⟨(hshort qV xV hqV0 hsqV hexpV).trans hfin, hS.trans hfin, ?_, ?_⟩
  · have hdd2 : d⁻¹ ≤ d⁻¹ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hdinv0 hdinv
    calc e * (|C1| * G ^ (-(1 / 2) : ℝ) * B * W)
        ≤ E * (K0 * ((1 + cG⁻¹) * d⁻¹) * (1 + Mb) ^ 2 * (10 * (W + 1))) := by
          gcongr
      _ = K * d⁻¹ * E := by rw [hK]; ring
      _ ≤ K * d⁻¹ ^ 2 * E := by gcongr
      _ ≤ d ^ 2 / 28 := hfin
  · rw [← Real.sqrt_mul (by positivity)]
    rw [show d ^ 2 / 28 = Real.sqrt ((d ^ 2 / 28) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have ha2 : |C2| * G ^ (-(1 / 2) : ℝ) * B ^ 2 * W ≤ K * d⁻¹ := by
      calc |C2| * G ^ (-(1 / 2) : ℝ) * B ^ 2 * W
          ≤ K0 * ((1 + cG⁻¹) * d⁻¹) * (1 + Mb) ^ 2 * (10 * (W + 1)) := by
            gcongr
        _ = K * d⁻¹ := by rw [hK]; ring
    have hprod := mul_le_mul hS ha2 (by positivity) (by positivity)
    refine hprod.trans ?_
    have : K * d⁻¹ ^ 2 * E * (K * d⁻¹) = K ^ 2 * E / d ^ 3 := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have : (d ^ 2 / 28) ^ 2 * d ^ 3 = d ^ 7 / 784 := by ring
    linarith

end Auxiliary2366

end Z6
