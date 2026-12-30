module

public import Mathlib
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux9
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux2
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux3
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux7
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Bin integral, assembly and per-intensity bounds for the deleted pivotal scaled shell moments
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem bins_count (ζ χ t : ℝ) (hζ : 0 < ζ) (hχ : 0 < χ) (hζχ : ζ ≤ χ ^ 2)
    (ht : t = Real.log χ) (ht0 : 0 ≤ t) :
    ∃ N : ℕ, ζ ≤ 2 ^ N ∧ (N : ℝ) + 1 ≤ 3 * (1 + t) := by
  refine ⟨⌈Real.logb 2 ζ⌉₊, ?_, ?_⟩
  · have hlog : Real.logb 2 ζ ≤ (⌈Real.logb 2 ζ⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (2 : ℝ) ^ Real.logb 2 ζ = ζ := Real.rpow_logb (by norm_num) (by norm_num) hζ
    have h2 : (2 : ℝ) ^ Real.logb 2 ζ ≤ (2 : ℝ) ^ (⌈Real.logb 2 ζ⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_natCast] at h2
    linarith
  · have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogb : Real.logb 2 ζ ≤ 2 * t / Real.log 2 := by
      have hχ2 : Real.logb 2 (χ ^ 2) = 2 * t / Real.log 2 := by
        rw [Real.logb, Real.log_pow, ht]
        push_cast
        ring
      rw [← hχ2]
      exact (Real.logb_le_logb (by norm_num) hζ (by positivity)).2 hζχ
    have hlog2pos : 0 < Real.log 2 := by positivity
    have h3 : 2 * t / Real.log 2 ≤ 3 * t := by
      rw [div_le_iff₀ hlog2pos]
      nlinarith
    rcases le_or_gt (Real.logb 2 ζ) 0 with hneg | hpos
    · have hc : ⌈Real.logb 2 ζ⌉₊ = 0 := Nat.ceil_eq_zero.2 (by
        exact (le_of_lt (lt_of_le_of_lt hneg (by norm_num : (0:ℝ) < 1))) |> fun _ => hneg)
      rw [hc]
      norm_num
      linarith
    · have hc : (⌈Real.logb 2 ζ⌉₊ : ℝ) < Real.logb 2 ζ + 1 := Nat.ceil_lt_add_one hpos.le
      linarith

theorem measurable_pivotal_ofReal (S : Finset (Fin 6 → ℤ)) (u y : Fin 6 → ℤ) (a : ℝ) (n : ℕ) :
    Measurable (fun ω : Bond → Bool =>
      ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u y : ℝ)) ^ n)) := by
  have hd : Measurable (fun ω : Bond → Bool => (pivotalDist (closeAt S ω) u y : ℝ)) :=
    measurable_from_nat.comp ((measurable_pivotalDist_root u y).comp (measurable_closeAt S))
  exact Measurable.ennreal_ofReal ((hd.const_mul a).pow_const n)

theorem measurable_P2 (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (a : ℝ) (n : ℕ) :
    Measurable (fun ω : Bond → Bool =>
      ∑' y : clusterOff S ω u, ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u y : ℝ)) ^ n)) :=
  measurable_tsum_clusterOff S u (fun y ω => ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u y : ℝ)) ^ n))
    (fun y => measurable_pivotal_ofReal S u y a n)

theorem cover_pointwise (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (j N : ℕ) (hj : 1 ≤ j) (ω : Bond → Bool) (P2 : ℝ≥0∞) :
    ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) * P2 ≤
      ∑ k ∈ Finset.range (N + 1),
          (if ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (k + 1)) then
            ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 else 0) +
        (if ENNReal.ofReal (2 ^ (N + 1)) < ((clusterOff S ω u).encard : ℝ≥0∞) then
            ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 else 0) := by
  set m := ((clusterOff S ω u).encard : ℝ≥0∞) with hm
  have hzero : ∀ c : ℝ, (c = 0) → ENNReal.ofReal ((1 / c) ^ j) * P2 = 0 := by
    intro c hc
    rw [hc, div_zero, zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
  have hright : 0 ≤ ∑ k ∈ Finset.range (N + 1),
          (if m ≤ ENNReal.ofReal (2 ^ (k + 1)) then
            ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 else 0) +
        (if ENNReal.ofReal (2 ^ (N + 1)) < m then
            ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 else 0) := zero_le
  rcases eq_or_ne m 0 with h0 | h0
  · have hr : m.toReal = 0 := by rw [h0]; simp
    rw [hzero _ hr]; exact zero_le
  rcases eq_or_ne m ⊤ with htop | htop
  · have hr : m.toReal = 0 := by rw [htop]; simp
    rw [hzero _ hr]; exact zero_le
  have hr1 : (1 : ℝ) ≤ m.toReal := by
    have h1 : ((clusterOff S ω u).encard) ≠ 0 := fun h => h0 (by rw [hm, h]; simp)
    have h2 : (1 : ℕ∞) ≤ (clusterOff S ω u).encard := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h1)
    have hm1 : (1 : ℝ≥0∞) ≤ m := by rw [hm]; exact_mod_cast h2
    have := ENNReal.toReal_mono htop hm1
    simpa using this
  have hreal := inv_pow_le_bins j m.toReal hr1 N
  have hiff : ∀ k : ℕ, (m ≤ ENNReal.ofReal (2 ^ (k + 1))) ↔ m.toReal ≤ 2 ^ (k + 1) := by
    intro k
    exact ENNReal.le_ofReal_iff_toReal_le htop (by positivity)
  have hiffF : ENNReal.ofReal (2 ^ (N + 1)) < m ↔ 2 ^ (N + 1) < m.toReal := by
    constructor
    · intro h
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).1 h
    · intro h
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).2 h
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ENNReal.ofReal (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) * P2 =
        (if m ≤ ENNReal.ofReal (2 ^ (k + 1)) then ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 else 0) := by
    intro k _
    by_cases h : m.toReal ≤ 2 ^ (k + 1)
    · rw [ite_pos' h, ite_pos' ((hiff k).2 h)]
    · rw [ite_neg' h, ite_neg' (fun h' => h ((hiff k).1 h'))]
      simp
  have htermF :
      ENNReal.ofReal (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0) * P2 =
        (if ENNReal.ofReal (2 ^ (N + 1)) < m then ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2
          else 0) := by
    by_cases h : (2 : ℝ) ^ (N + 1) < m.toReal
    · rw [ite_pos' h, ite_pos' (hiffF.2 h)]
    · rw [ite_neg' h, ite_neg' (fun h' => h (hiffF.1 h'))]
      simp
  have hsplit : ENNReal.ofReal ((1 / m.toReal) ^ j) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range (N + 1),
          (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) +
        (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0)) :=
    ENNReal.ofReal_le_ofReal hreal
  have hnn : ∀ k ∈ Finset.range (N + 1),
      (0 : ℝ) ≤ (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) := by
    intro k _
    split_ifs <;> positivity
  have hnnF : (0 : ℝ) ≤ (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0) := by
    split_ifs <;> positivity
  calc ENNReal.ofReal ((1 / m.toReal) ^ j) * P2
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range (N + 1),
          (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) +
        (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0)) * P2 :=
        by gcongr
    _ = (∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) +
        ENNReal.ofReal (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0)) * P2 := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg hnn) hnnF,
          ENNReal.ofReal_sum_of_nonneg hnn]
    _ = ∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (if m.toReal ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) * P2 +
        ENNReal.ofReal (if 2 ^ (N + 1) < m.toReal then (1 / 2 ^ (N + 1)) ^ j else 0) * P2 := by
        rw [add_mul, Finset.sum_mul]
    _ = _ := by
        rw [Finset.sum_congr rfl hterm, htermF]

theorem bin_tail_integral (L : ℕ) (β : ℝ≥0) (hL : 1 ≤ L) (hβ0 : 0 < (β : ℝ))
    (hβh : (1 / 2 : ℝ) ≤ (β : ℝ)) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (j N : ℕ) (hj : 1 ≤ j) (χ ζ KT : ℝ) (hζ : 0 < ζ) (hζN : ζ ≤ 2 ^ N)
    (hKT : 0 ≤ KT)
    (hχE : Z6.offMoment L β S 1 u ≤ ENNReal.ofReal χ)
    (hP1 : ∀ R : ℝ, 2 ≤ R →
      (∫⁻ ω in {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
            pivotalDist (closeAt S ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u)
    (hP2 : (∫⁻ ω, ∑' v : clusterOff S ω u,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * (pivotalDist (closeAt S ω) u v : ℝ)) ^
          (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (KT * ζ ^ j) * ENNReal.ofReal χ) :
    (∫⁻ ω, ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
        (∑' v : clusterOff S ω u,
          ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u v : ℝ)) ^
            (2 * j))) ∂percolationMeasure L β) ≤
      ((N + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
          (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal χ)) +
        ENNReal.ofReal (2 ^ j * KT) * ENNReal.ofReal χ := by
  set a : ℝ := switchingFactor L β with ha
  set P2 : (Bond → Bool) → ℝ≥0∞ := fun ω => ∑' v : clusterOff S ω u,
    ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ (2 * j)) with hP2def
  have hP2m : Measurable P2 := measurable_P2 S u a (2 * j)
  set E : ℕ → Set (Bond → Bool) := fun k =>
    {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (k + 1))}
    with hEdef
  set F : Set (Bond → Bool) := {ω : Bond → Bool | ENNReal.ofReal (2 ^ (N + 1)) <
    ((clusterOff S ω u).encard : ℝ≥0∞)} with hFdef
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    measurableSet_le (measurable_encard_clusterOff' S u) measurable_const
  have hFm : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_encard_clusterOff' S u)
  -- pointwise covering in indicator form
  have hcov : ∀ ω : Bond → Bool,
      ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) * P2 ω ≤
        ∑ k ∈ Finset.range (N + 1), (E k).indicator
            (fun ω => ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 ω) ω +
          F.indicator (fun ω => ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 ω) ω := by
    intro ω
    have := cover_pointwise S u j N hj ω (P2 ω)
    simp only [Set.indicator_apply, hEdef, hFdef, Set.mem_ofPred_eq]
    exact this
  have hind : ∀ (c : ℝ≥0∞) (A : Set (Bond → Bool)) (ω : Bond → Bool),
      A.indicator (fun ω => c * P2 ω) ω = c * A.indicator P2 ω := by
    intro c A ω
    by_cases h : ω ∈ A <;> simp [Set.indicator, h]
  have hbin : ∀ k ∈ Finset.range (N + 1),
      (∫⁻ ω, (E k).indicator (fun ω => ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 ω) ω
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
          (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal χ) := by
    intro k _
    have hR : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hb := bin_integral L β S u a (switchingFactor_pos L β hL hβ0).le (2 ^ (k + 1)) hR j hβ0
      (hP1 _ h2)
    simp only [hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hc : ((1 : ℝ) / 2 ^ k) ^ j * ((2 : ℝ) ^ (k + 1)) ^ j = 2 ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    calc ENNReal.ofReal ((1 / 2 ^ k) ^ j) * ∫⁻ ω, (E k).indicator P2 ω ∂percolationMeasure L β
        ≤ ENNReal.ofReal ((1 / 2 ^ k) ^ j) *
          (ENNReal.ofReal ((2 ^ (k + 1)) ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
            (ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u)) := by
          gcongr
      _ ≤ ENNReal.ofReal ((1 / 2 ^ k) ^ j) *
          (ENNReal.ofReal ((2 ^ (k + 1)) ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
            (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal χ)) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
          (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal χ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← mul_assoc, hc]
  have htail : (∫⁻ ω, F.indicator (fun ω => ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 ω) ω
        ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 ^ j * KT) * ENNReal.ofReal χ := by
    simp only [hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hle : (∫⁻ ω, F.indicator P2 ω ∂percolationMeasure L β) ≤
        ∫⁻ ω, P2 ω ∂percolationMeasure L β :=
      lintegral_mono fun ω => Set.indicator_le_self _ _ ω
    have hpow := lintegral_pow_le_two_pow L β S u a (switchingFactor_pos L β hL hβ0).le (2 * j) hβh
    have h4 : (1 / (2 : ℝ) ^ (N + 1)) ^ j * (2 ^ (2 * j) * (KT * ζ ^ j)) ≤ 2 ^ j * KT := by
      have hz : ζ ≤ 2 ^ N := hζN
      have h5 : ((1 : ℝ) / 2 ^ (N + 1)) ^ j * ζ ^ j ≤ (1 / 2) ^ j := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [pow_succ]
        calc (1 : ℝ) / (2 ^ N * 2) * ζ ≤ 1 / (2 ^ N * 2) * 2 ^ N := by gcongr
          _ = 1 / 2 := by field_simp
      calc (1 / (2 : ℝ) ^ (N + 1)) ^ j * (2 ^ (2 * j) * (KT * ζ ^ j))
          = (2 ^ (2 * j) * KT) * (((1 : ℝ) / 2 ^ (N + 1)) ^ j * ζ ^ j) := by ring
        _ ≤ (2 ^ (2 * j) * KT) * (1 / 2) ^ j := by gcongr
        _ = 2 ^ j * KT := by
          rw [pow_mul, one_div, inv_pow]
          have : ((2:ℝ) ^ 2) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
          rw [this]
          field_simp
    calc ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * ∫⁻ ω, F.indicator P2 ω ∂percolationMeasure L β
        ≤ ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) *
          (ENNReal.ofReal (2 ^ (2 * j)) * (ENNReal.ofReal (KT * ζ ^ j) * ENNReal.ofReal χ)) := by
          gcongr
          exact hle.trans (hpow.trans (by gcongr))
      _ = ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j * (2 ^ (2 * j) * (KT * ζ ^ j))) *
          ENNReal.ofReal χ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (2 ^ j * KT) * ENNReal.ofReal χ := by
          gcongr
  calc (∫⁻ ω, ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
        (∑' v : clusterOff S ω u,
          ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u v : ℝ)) ^
            (2 * j))) ∂percolationMeasure L β)
      ≤ ∫⁻ ω, (∑ k ∈ Finset.range (N + 1), (E k).indicator
            (fun ω => ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 ω) ω +
          F.indicator (fun ω => ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 ω) ω)
          ∂percolationMeasure L β := lintegral_mono hcov
    _ = (∑ k ∈ Finset.range (N + 1), ∫⁻ ω, (E k).indicator
            (fun ω => ENNReal.ofReal ((1 / 2 ^ k) ^ j) * P2 ω) ω ∂percolationMeasure L β) +
          ∫⁻ ω, F.indicator (fun ω => ENNReal.ofReal ((1 / 2 ^ (N + 1)) ^ j) * P2 ω) ω
            ∂percolationMeasure L β := by
        rw [lintegral_add_right _ ((hP2m.const_mul _).indicator hFm),
          lintegral_finsetSum _ (fun k _ => (hP2m.const_mul _).indicator (hEm k))]
    _ ≤ (∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (2 ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
          (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal χ)) +
          ENNReal.ofReal (2 ^ j * KT) * ENNReal.ofReal χ :=
        add_le_add (Finset.sum_le_sum hbin) htail
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem moment_bound (L : ℕ) (β : ℝ≥0) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (p : ℕ) (zt Cm : ℝ) (hzt : 0 < zt) (hCm : 0 ≤ Cm)
    (hO1 : Z6.offMoment L β S 1 u ≤ ENNReal.ofReal Cm)
    (hOp : Z6.offMoment L β S (p + 1) u ≤ ENNReal.ofReal (Cm * zt ^ p)) :
    (∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) *
        ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zt) ^ p)
        ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 ^ p * (2 * Cm)) := by
  refine (moment_mul_le L β S u p zt hzt).trans ?_
  have h1 : ENNReal.ofReal ((zt ^ p)⁻¹) * Z6.offMoment L β S (p + 1) u ≤ ENNReal.ofReal Cm := by
    calc ENNReal.ofReal ((zt ^ p)⁻¹) * Z6.offMoment L β S (p + 1) u
        ≤ ENNReal.ofReal ((zt ^ p)⁻¹) * ENNReal.ofReal (Cm * zt ^ p) := by gcongr
      _ = ENNReal.ofReal Cm := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  calc ENNReal.ofReal (2 ^ p) *
        (Z6.offMoment L β S 1 u + ENNReal.ofReal ((zt ^ p)⁻¹) * Z6.offMoment L β S (p + 1) u)
      ≤ ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal Cm + ENNReal.ofReal Cm) := by gcongr
    _ = ENNReal.ofReal (2 ^ p * (2 * Cm)) := by
        rw [← ENNReal.ofReal_add hCm hCm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

theorem core_bound (L : ℕ) (β : ℝ≥0) (hL : 1 ≤ L) (hβ0 : 0 < (β : ℝ))
    (hβh : (1 / 2 : ℝ) ≤ (β : ℝ)) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∉ S)
    (j j' N : ℕ) (hj : 1 ≤ j) (Cm KT : ℝ) (hCm : 0 ≤ Cm) (hKT : 0 ≤ KT)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hG : 0 < flowG L β)
    (hζN : zetaReal L β ≤ 2 ^ N)
    (hO : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * j' + 1 →
      Z6.offMoment L β S k u ≤ ENNReal.ofReal (Cm * chiReal L β * zetaReal L β ^ (k - 1)))
    (hP1 : ∀ R : ℝ, 2 ≤ R →
      (∫⁻ ω in {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
            pivotalDist (closeAt S ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u)
    (hP2 : (∫⁻ ω, ∑' v : clusterOff S ω u,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * (pivotalDist (closeAt S ω) u v : ℝ)) ^
          (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (KT * zetaReal L β ^ j) * ENNReal.ofReal (Cm * chiReal L β)) :
    (∫⁻ ω, ∑' y : clusterOff S ω u,
        ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ j' *
          (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ j)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 ^ j * (2 ^ j' * (2 * (Cm * chiReal L β))) +
        (2 ^ j * flowB L β ^ j / 2) *
          (2 ^ (2 * j') * (2 * (Cm * chiReal L β)) +
            ((N + 1 : ℕ) : ℝ) * (2 ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j)) *
              (2 * Real.exp 1 * (Cm * chiReal L β))) +
            2 ^ j * KT * (Cm * chiReal L β))) := by
  have hm : Measurable (fun ω : Bond → Bool => ((clusterOff S ω u).encard : ℝ≥0∞)) :=
    measurable_encard_clusterOff' S u
  have hmZ : ∀ p : ℕ, Measurable (fun ω : Bond → Bool => ((clusterOff S ω u).encard : ℝ≥0∞) *
      ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ p)) := by
    intro p
    exact hm.mul (Measurable.ennreal_ofReal
      ((((measurable_const.add ((hm.ennreal_toReal).div_const _))).pow_const p)))
  have hO1 : Z6.offMoment L β S 1 u ≤ ENNReal.ofReal (Cm * chiReal L β) := by
    have := hO 1 le_rfl (by omega)
    simpa using this
  have hT1 := moment_bound L β S u j' (zetaReal L β) (Cm * chiReal L β) hζ (by positivity) hO1
    (by simpa using hO (j' + 1) (by omega) (by omega))
  have hT2 := moment_bound L β S u (2 * j') (zetaReal L β) (Cm * chiReal L β) hζ (by positivity)
    hO1 (by simpa using hO (2 * j' + 1) (by omega) le_rfl)
  have hT3 := bin_tail_integral L β hL hβ0 hβh S u j N hj (Cm * chiReal L β) (zetaReal L β) KT hζ hζN
    hKT hO1 hP1 hP2
  have hB0 : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hpt : ∀ ω : Bond → Bool,
      ((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (2 ^ j * (1 + normalizedVolume L β (clusterOff S ω u)) ^ j') +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j))) =
      ENNReal.ofReal (2 ^ j) * (((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ j')) +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j))) := by
    intro ω
    simp only [normalizedVolume]
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  have hsum : (∫⁻ ω, (ENNReal.ofReal (2 ^ j) * (((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ j')) +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j)))) ∂percolationMeasure L β) =
      ENNReal.ofReal (2 ^ j) * (∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ j')
          ∂percolationMeasure L β) +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          ((∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) ^ (2 * j')) ∂percolationMeasure L β) +
            ∫⁻ ω, ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j)) ∂percolationMeasure L β) := by
    rw [lintegral_add_left ((hmZ j').const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hmZ (2 * j'))]
  have hc2 : (0 : ℝ) ≤ 2 ^ j * flowB L β ^ j / 2 := by positivity
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (2 ^ j) * (((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ j')) +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j)))) ∂percolationMeasure L β :=
        lintegral_mono fun ω => (pt_bound L β hL hβ0 S u hu ω j j' hχ hζ hG).trans (hpt ω).le
    _ = _ := hsum
    _ ≤ ENNReal.ofReal (2 ^ j) * ENNReal.ofReal (2 ^ j' * (2 * (Cm * chiReal L β))) +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (ENNReal.ofReal (2 ^ (2 * j') * (2 * (Cm * chiReal L β))) +
            (((N + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 ^ j * ((2 * j).factorial *
              (4 / (β : ℝ)) ^ (2 * j))) * (ENNReal.ofReal (2 * Real.exp 1) *
              ENNReal.ofReal (Cm * chiReal L β))) +
            ENNReal.ofReal (2 ^ j * KT) * ENNReal.ofReal (Cm * chiReal L β))) := by
        gcongr
    _ = _ := by
        symm
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_natCast]
        rw [add_assoc]

theorem hO_of_mom (L : ℕ) (β : ℝ≥0)
    (n : ℕ) (Cv : ℝ) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ n → volumeMoment L β k < ⊤ ∧
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    volumeMoment L β k ≤ ENNReal.ofReal (Cv * chiReal L β * zetaReal L β ^ (k - 1)) := by
  obtain ⟨hlt, hz⟩ := hmom k hk1 hkn
  have hpos : 0 < chiReal L β * zetaReal L β ^ (k - 1) := by positivity
  rw [div_le_iff₀ hpos] at hz
  calc volumeMoment L β k = ENNReal.ofReal (volumeMoment L β k).toReal :=
        (ENNReal.ofReal_toReal hlt.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem perL_pos (j j' : ℕ) (hj : 1 ≤ j) (Cv Cp : ℝ) (hCv : 0 < Cv) :
    ∃ C0 : ℝ, ∀ (L : ℕ) (β : ℝ≥0), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ) ≤ (β : ℝ) → 1 / 2 ≤ flowB L β → 0 ≤ flowTime L β → 0 < flowG L β →
      flowV L β ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * j + 2 * j' + 2 → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv) →
      (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
      (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
            pivotalDist (closeAt U ω) u v) ^ (2 * j)) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cp * zetaReal L β ^ (((2 * j : ℕ) : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * j + 1))) ^ (1 / 2 : ℝ)) →
      ∀ (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ j' *
            (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ j)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C0 * chiReal L β * (1 + flowTime L β) * flowB L β ^ j) := by
  set s : ℝ := (1 + Cv) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  set KT : ℝ := max Cp 0 * s / Cv with hKT
  have hKT0 : 0 ≤ KT := by positivity
  set F0 : ℝ := ((2 * j).factorial : ℝ) * 8 ^ (2 * j) with hF0
  refine ⟨2 ^ j * 2 ^ j * 2 ^ j' * 2 * Cv + 2 ^ j * 2 ^ (2 * j') * Cv +
        3 * 2 ^ j * 2 ^ j * F0 * (2 * Real.exp 1) * Cv / 2 + 2 ^ j * 2 ^ j * KT * Cv / 2, ?_⟩
  intro L β hL hβc hβh hB ht0 hG hV1 hmom hP1all hP2all S u
  have hβ0 : 0 < (β : ℝ) := by linarith
  have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hβc
  have hχ : 0 < chiReal L β := chiReal_pos hβc'
  have hζ1 : 1 ≤ zetaReal L β := one_le_zetaReal hβc'
  have hζ : 0 < zetaReal L β := by linarith
  by_cases hu : u ∈ S
  · have hemp : ∀ ω : Bond → Bool, IsEmpty (clusterOff S ω u) := by
      intro ω
      rw [clusterOff_of_mem hu ω]
      exact Set.isEmpty_coe_sort.2 rfl
    refine (lintegral_mono (fun ω => ?_ : ∀ ω, _ ≤ (0 : ℝ≥0∞))).trans (by simp)
    have := hemp ω
    rw [tsum_empty]
  have hV : flowV L β = zetaReal L β / chiReal L β ^ 2 := rfl
  have hζχ : zetaReal L β ≤ chiReal L β ^ 2 := by
    rw [hV, div_le_one (by positivity)] at hV1
    exact hV1
  have ht : flowTime L β = Real.log (chiReal L β) := rfl
  obtain ⟨N, hζN, hN⟩ := bins_count (zetaReal L β) (chiReal L β) (flowTime L β) hζ hχ hζχ ht ht0
  have hsw : switchingFactor L β = entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    unfold switchingFactor; rfl
  have hO : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * j' + 1 →
      offMoment L β S k u ≤ ENNReal.ofReal (Cv * chiReal L β * zetaReal L β ^ (k - 1)) := by
    intro k hk1 hk2
    exact (Auxiliary49.offMoment_le_volumeMoment L β S k u hu).trans
      (hO_of_mom L β _ Cv hχ hζ hmom k hk1 (by omega))
  have hP1 : ∀ R : ℝ, 2 ≤ R →
      (∫⁻ ω in {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
            pivotalDist (closeAt S ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β S 1 u := by
    intro R hR
    rw [hsw]
    exact hP1all S u R hR
  have hzB : volumeBiased L β (fun A =>
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * j + 1)) ≤ ENNReal.ofReal Cv :=
    volumeBiased_pow_le L β hβc _ Cv hζ hCv.le (2 * j)
      (by simpa using hO_of_mom L β _ Cv hχ hζ hmom (2 * j + 2) (by omega) (by omega))
  have hS : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    unfold chiReal
    rw [Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβc).ne]
  have hP2 : (∫⁻ ω, ∑' v : clusterOff S ω u,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * (pivotalDist (closeAt S ω) u v : ℝ)) ^
          (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (KT * zetaReal L β ^ j) * ENNReal.ofReal (Cv * chiReal L β) := by
    rw [hsw]
    refine (hP2all S u).trans ?_
    have hexp : zetaReal L β ^ (((2 * j : ℕ) : ℝ) / 2) = zetaReal L β ^ j := by
      have : (((2 * j : ℕ) : ℝ) / 2) = (j : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hexp, hS]
    have h1 : (1 + volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * j + 1))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal s := by
      calc _ ≤ (1 + ENNReal.ofReal Cv) ^ (1 / 2 : ℝ) := by gcongr
        _ = ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hCv.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    calc ENNReal.ofReal (Cp * zetaReal L β ^ j) * ENNReal.ofReal (chiReal L β) *
          (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * j + 1))) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (max Cp 0 * zetaReal L β ^ j) * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal s := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (max Cp 0 * zetaReal L β ^ j * chiReal L β * s) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (KT * zetaReal L β ^ j) * ENNReal.ofReal (Cv * chiReal L β) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hKT]
          field_simp
  have hcore := core_bound L β hL hβ0 hβh S u hu j j' N hj Cv KT hCv.le hKT0 hχ hζ hG hζN hO hP1 hP2
  refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
  have hF : ((2 * j).factorial : ℝ) * (4 / (β : ℝ)) ^ (2 * j) ≤ F0 := by
    rw [hF0]
    gcongr
    rw [div_le_iff₀ hβ0]
    linarith
  have := final_arith j j' N (chiReal L β) (flowTime L β) (flowB L β) Cv KT
    (((2 * j).factorial : ℝ) * (4 / (β : ℝ)) ^ (2 * j)) F0 (2 * Real.exp 1) hχ.le ht0 hB (by push_cast; exact hN)
    hCv.le hKT0 (by positivity) hF (by positivity)
  refine this.trans (le_of_eq ?_)
  ring

theorem perL_zero (j' : ℕ) (Cv : ℝ) (hCv : 0 < Cv) :
    ∃ C0 : ℝ, ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → 0 ≤ flowTime L β →
      (∀ k : ℕ, 1 ≤ k → k ≤ j' + 1 → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv) →
      ∀ (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ j' *
            (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ 0)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C0 * chiReal L β * (1 + flowTime L β) * flowB L β ^ 0) := by
  refine ⟨2 ^ j' * (2 * Cv), ?_⟩
  intro L β hβc ht0 hmom S u
  have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hβc
  have hχ : 0 < chiReal L β := chiReal_pos hβc'
  have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal hβc')
  by_cases hu : u ∈ S
  · have hemp : ∀ ω : Bond → Bool, IsEmpty (clusterOff S ω u) := by
      intro ω
      rw [clusterOff_of_mem hu ω]
      exact Set.isEmpty_coe_sort.2 rfl
    refine (lintegral_mono (fun ω => ?_ : ∀ ω, _ ≤ (0 : ℝ≥0∞))).trans (by simp)
    have := hemp ω
    rw [tsum_empty]
  have hO : ∀ k : ℕ, 1 ≤ k → k ≤ j' + 1 →
      offMoment L β S k u ≤ ENNReal.ofReal (Cv * chiReal L β * zetaReal L β ^ (k - 1)) := by
    intro k hk1 hk2
    exact (Auxiliary49.offMoment_le_volumeMoment L β S k u hu).trans
      (hO_of_mom L β _ Cv hχ hζ hmom k hk1 hk2)
  have hO1 : offMoment L β S 1 u ≤ ENNReal.ofReal (Cv * chiReal L β) := by
    simpa using hO 1 le_rfl (by omega)
  have hmb := moment_bound L β S u j' (zetaReal L β) (Cv * chiReal L β) hζ (by positivity) hO1
    (by simpa using hO (j' + 1) (by omega) le_rfl)
  have hpt : ∀ ω : Bond → Bool, ∑' y : clusterOff S ω u,
      ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ j' *
        (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ 0) =
      ((clusterOff S ω u).encard : ℝ≥0∞) *
        ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zetaReal L β) ^ j') := by
    intro ω
    simp only [pow_zero, mul_one]
    rw [ENNReal.tsum_set_const]
    rfl
  refine (lintegral_mono (fun ω => (hpt ω).le)).trans (hmb.trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : 0 ≤ 2 ^ j' * (2 * Cv) * chiReal L β := by positivity
  rw [pow_zero, mul_one]
  nlinarith

end Z6.Auxiliary529

end
