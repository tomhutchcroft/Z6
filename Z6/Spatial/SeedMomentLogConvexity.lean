module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Foundations.TwoPoint

/-! # Mixed seed moments on the good event -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Realize every normalized moment using the same measure on the extended radii.
Division in the extended nonnegative reals covers the zero correlation length as well. -/
private theorem radial_representation (L : ℕ) (s t : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    ∃ μ : Measure ℝ≥0∞, ∀ p : ℕ, seedRadialMoment L s t p A = ∫⁻ r, r ^ p ∂μ := by
  classical
  let c := susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞) ^ 2)
  let ξ := ENNReal.ofReal (corrLength L t)
  let μ := Measure.sum fun uv : A × (Fin 6 → ℤ) =>
    (c * futureJoinProb L s t A uv.2) • Measure.dirac
      (ENNReal.ofReal ‖latticeEuclid (uv.2 - (uv.1 : Fin 6 → ℤ))‖ / ξ)
  refine ⟨μ, fun p => ?_⟩
  rw [seedRadialMoment, seedSpatialMoment, ENNReal.ofReal_pow (corrLength_nonneg L t)]
  change (c * _) / ξ ^ p = ∫⁻ r, r ^ p ∂μ
  dsimp only [μ]
  rw [lintegral_sum_measure, tsum_prod']
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, div_eq_mul_inv,
    mul_pow, ENNReal.inv_pow, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort, tsum_fintype]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro v
  ac_rfl

private theorem radial_interpolation {L N j : ℕ} {s t : ℝ≥0} {A : Finset (Fin 6 → ℤ)}
    (hN : 2 ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) (hA : seedRadialMoment L s t 2 A ≤ 2) :
    seedRadialMoment L s t (2 * j) A ≤
      2 * seedRadialMoment L s t (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) := by
  obtain ⟨μ, hμ⟩ := radial_representation L s t A
  simp only [hμ] at hA ⊢
  let q := ((j : ℝ) - 1) / ((N : ℝ) - 1)
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hden := sub_pos.mpr hn
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hj') hden.le
  have hq' : q ≤ 1 := (div_le_one hden).2 (by linarith)
  have hp := sub_nonneg.mpr hq'
  have hdeg : (2 : ℝ) * (1 - q) + (2 * N) * q = 2 * j := by
    dsimp [q]
    field_simp
    ring
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun r : ℝ≥0∞ => r ^ (2 : ℕ)) (g := fun r : ℝ≥0∞ => r ^ (2 * N))
    (by fun_prop) (by fun_prop) hp hq (by ring)
  have hfactor (r : ℝ≥0∞) :
      (r ^ (2 : ℕ)) ^ (1 - q) * (r ^ (2 * N)) ^ q = r ^ (2 * j) := by
    rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (by positivity) hp)
        (mul_nonneg (by positivity) hq), ← ENNReal.rpow_natCast r (2 * j)]
    push_cast
    rw [hdeg]
  simp only [hfactor] at hH
  refine hH.trans (mul_le_mul' ?_ le_rfl)
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (1 - q) := ENNReal.rpow_le_rpow hA hp
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 := ENNReal.rpow_one _

/-- A single threshold absorbs the total degree of all the mixed monomials. -/
private theorem absorb_rpow {d ε : ℝ} (hd₀ : 0 ≤ d) (hd : d < 1) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ≥0∞, 4 * x ^ d ≤ ENNReal.ofReal ε * x + ENNReal.ofReal C := by
  have hsmall := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).eventually_lt_const
    (show 0 < ε / 4 by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  let T := max 1 R
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let C := 4 * T ^ d
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.rpow_nonneg hT.le _)
  have hreal (x : ℝ) (hx : 0 ≤ x) : 4 * x ^ d ≤ ε * x + C := by
    by_cases hxT : x ≤ T
    · have hbound : x ^ d ≤ T ^ d := Real.rpow_le_rpow hx hxT hd₀
      dsimp [C]
      linarith [mul_nonneg hε.le hx]
    · have hTx := le_of_not_ge hxT
      have hxpos := hT.trans_le hTx
      have hratio := hR x ((le_max_right 1 R).trans hTx)
      have hid : x ^ d = x ^ (-(1 - d)) * x := by
        conv_lhs => rw [show d = -(1 - d) + 1 by ring, Real.rpow_add hxpos, Real.rpow_one]
      rw [hid]
      nlinarith [mul_le_mul_of_nonneg_right hratio.le hx]
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x = ⊤
  · simp [hx, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne']
  have h := ENNReal.ofReal_le_ofReal (hreal x.toReal ENNReal.toReal_nonneg)
  simpa only [ENNReal.ofReal_add (mul_nonneg hε.le ENNReal.toReal_nonneg) hC,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_mul hε.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd₀, ENNReal.ofReal_toReal hx,
    ENNReal.ofReal_ofNat] using h

set_option linter.unusedVariables false in
/-- The one-ended pair estimate supplies the pair-mean upper bound. -/
theorem seed_moment_log_convexity_of_inputs
    (h_spatial_one_end_pair_bound : ∀ (p : ℕ) (hp : 2 ≤ p) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt p + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ∧
        ENNReal.ofReal (twoPointMoment L βt p - C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ≤
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)))
    (N : ℕ) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    (∃ C : ℝ, ∀ (L : ℕ) (βs βt : ℝ≥0), βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      ∀ A B : Finset (Fin 6 → ℤ), seedRadialMoment L βs βt 2 A ≤ 2 → seedRadialMoment L βs βt 2 B ≤ 2 →
      ∀ j : ℕ, 1 ≤ j → j < N →
        seedRadialMoment L βs βt (2 * j) A * seedRadialMoment L βs βt (2 * N - 2 * j) B ≤
            4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ∧
          4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ≤
            ENNReal.ofReal ε * (seedRadialMoment L βs βt (2 * N) A + seedRadialMoment L βs βt (2 * N) B) +
              ENNReal.ofReal C) ∧
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt (2 * N) + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt (2 * N) +
            twoPointMoment L βs (2 * N) / flowG L βs ^ 2)) := by
  constructor
  · have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : 0 < (N : ℝ) - 1 := by linarith
    let d := ((N : ℝ) - 2) / ((N : ℝ) - 1)
    have hd₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr hn) hden.le
    have hd : d < 1 := (div_lt_one hden).2 (by linarith)
    obtain ⟨C, hC⟩ := absorb_rpow hd₀ hd hε
    refine ⟨C, ?_⟩
    intro L s t _ _ A B hA hB j hj hjN
    have hAi := radial_interpolation hN hj hjN.le hA
    have hBi := radial_interpolation (j := N - j) hN (by omega) (Nat.sub_le ..) hB
    rw [Nat.mul_sub, Nat.cast_sub hjN.le] at hBi
    let x := seedRadialMoment L s t (2 * N) A
    let y := seedRadialMoment L s t (2 * N) B
    let a := ((j : ℝ) - 1) / ((N : ℝ) - 1)
    let b := ((N : ℝ) - j - 1) / ((N : ℝ) - 1)
    constructor
    · refine (mul_le_mul' hAi hBi).trans_eq ?_
      change 2 * x ^ a * (2 * y ^ b) = 4 * x ^ a * y ^ b
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      ac_rfl
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
      have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
      have hab : a + b = d := by dsimp [a, b, d]; ring
      calc
        4 * x ^ a * y ^ b ≤ 4 * (x + y) ^ a * (x + y) ^ b := by
          gcongr
          · exact le_add_right le_rfl
          · exact le_add_left le_rfl
        _ = 4 * (x + y) ^ d := by rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab]
        _ ≤ _ := hC (x + y)
  · obtain ⟨C, L₀, hpair⟩ := h_spatial_one_end_pair_bound (2 * N) (by omega) 2 (Or.inr rfl)
      δ M c₀ K K' hc₀ hc₀1
    refine ⟨C, L₀, ?_⟩
    intro L hL T hhist t ht hentry hT s hs
    exact (hpair L hL T hhist t ht hentry hT s (by simpa using hs)).1

end Z6
