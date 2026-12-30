module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-! # Spatial moment bounds before the stop -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem percolationMeasure_dirac_of_degenerate {L : ℕ} {β : ℝ≥0}
    (h : L = 0 ∨ β = 0) :
    percolationMeasure L β = Measure.dirac (fun _ : Bond => false) := by
  rw [← Measure.infinitePi_dirac (fun _ : Bond => false)]
  unfold percolationMeasure
  congr 1
  funext e
  rw [← ProbabilityTheory.bernoulliMeasure_zero true false]
  congr 1
  apply Subtype.ext
  rcases h with rfl | rfl
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => simp [interaction]
  · simp

private theorem twoPointMoment_zero_of_degenerate {L : ℕ} {β : ℝ≥0} {p : ℕ}
    (h : L = 0 ∨ β = 0) (hp : 0 < p) : twoPointMoment L β p = 0 := by
  have hcluster (z : Fin 6 → ℤ) (hz : z ∈ cluster (fun _ => false) 0) : z = 0 := by
    change Relation.ReflTransGen _ _ _ at hz
    induction hz with
    | refl => rfl
    | tail _ he _ =>
      obtain ⟨_, he⟩ := he
      cases he
  calc
    twoPointMoment L β p = ∑' _ : Fin 6 → ℤ, (0 : ℝ) := by
      unfold twoPointMoment
      refine tsum_congr fun z => ?_
      by_cases hz : z = 0
      · have hzero : latticeEuclid 0 = 0 := by
          rw [latticeEuclid, WithLp.toLp_eq_zero]
          funext i
          simp
        rw [hz, hzero, norm_zero, zero_pow hp.ne', zero_mul]
      · have hτ : twoPoint L β z = 0 := by
          rw [twoPoint, percolationMeasure_dirac_of_degenerate h,
            Measure.dirac_apply' _ (measurableSet_mem_cluster z)]
          have hmem : (fun _ : Bond => false) ∉ {ω | z ∈ cluster ω 0} :=
            fun hm => hz (hcluster z hm)
          exact Set.indicator_of_notMem hmem _
        simp [normalizedTwoPoint, hτ]
    _ = 0 := tsum_zero

/-- Hölder interpolation between the mass and the first moment of a weighted sum. -/
private theorem tsum_weighted_rpow_le {ι : Type*} {f w : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hw : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_mass : ∑' i, w i = 1) (hfw : Summable fun i => f i * w i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∑' i, f i ^ s * w i ≤ (∑' i, f i * w i) ^ s := by
  have ht : 0 < 1 - s := sub_pos.mpr hs1
  have hpq : s⁻¹.HolderConjugate (1 - s)⁻¹ :=
    Real.HolderConjugate.inv_inv hs0 ht (by ring)
  let u : ι → ℝ := fun i => (f i * w i) ^ s
  let v : ι → ℝ := fun i => w i ^ (1 - s)
  have hu (i : ι) : u i ^ s⁻¹ = f i * w i :=
    Real.rpow_rpow_inv (mul_nonneg (hf i) (hw i)) hs0.ne'
  have hv (i : ι) : v i ^ (1 - s)⁻¹ = w i :=
    Real.rpow_rpow_inv (hw i) ht.ne'
  have huv (i : ι) : u i * v i = f i ^ s * w i := by
    change (f i * w i) ^ s * w i ^ (1 - s) = _
    rw [Real.mul_rpow (hf i) (hw i), mul_assoc, ← Real.rpow_add_of_nonneg (hw i) hs0.le ht.le,
      show s + (1 - s) = 1 by ring, Real.rpow_one]
  have h := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (f := u) (g := v) hpq
    (fun i => Real.rpow_nonneg (mul_nonneg (hf i) (hw i)) _)
    (fun i => Real.rpow_nonneg (hw i) _)
    (by simpa only [hu] using hfw)
    (by simpa only [hv] using hw_sum)).2
  simpa only [huv, hu, hv, hw_mass, one_div, inv_inv, Real.one_rpow, mul_one] using h

private theorem pow_even_rpow_ratio {x : ℝ} (hx : 0 ≤ x) {j N : ℕ} (hN : N ≠ 0) :
    (x ^ (2 * N)) ^ ((j : ℝ) / N) = x ^ (2 * j) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have he : ((2 * N : ℕ) : ℝ) * ((j : ℝ) / N) = ((2 * j : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [← Real.rpow_natCast_mul hx, he, Real.rpow_natCast]

set_option linter.unusedVariables false in
/-- **Moments before the stop.** Below `β_c`, for `N ≥ 1` and `H ≥ 1`: if `Y = M_(2N)/ξ^(2N) ≤ H` (a
time before the first time `Y` reaches `H`), then `M_(2j) ≤ H^(j/N) ξ^(2j)` for every `j ≤ N`
(log-convexity), in particular `M_24 ≤ H ξ^24` when `N ≥ 12`. The claim is pointwise in time; the
stopping rule itself (`H` above twice the entry bound) is a choice and carries no assertion. -/
theorem spatial_moments_stopping_setup_of_inputs
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
      DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
      timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
        sigmaMoment L β p ∧
      twoPointMoment L β 2 = xiSqReal L β ∧
      sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
      (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {N : ℕ} (hN : 1 ≤ N) {H : ℝ} (hH : 1 ≤ H)
    (hY : twoPointMoment L β (2 * N) ≤ H * corrLength L β ^ (2 * N)) :
    (∀ j : ℕ, j ≤ N →
      twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j)) ∧
    (12 ≤ N → twoPointMoment L β 24 ≤ H * corrLength L β ^ 24) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hξ := corrLength_nonneg L β
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hmoment (j : ℕ) (hj : j ≤ N) :
      twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j) := by
    rcases eq_or_lt_of_le hj with rfl | hj
    · simpa only [div_self hNpos.ne', Real.rpow_one] using hY
    by_cases hj0 : j = 0
    · subst j
      simpa only [twoPointMoment, Nat.mul_zero, Nat.cast_zero, pow_zero, zero_div,
        Real.rpow_zero, one_mul] using (tsum_normalizedTwoPoint hβ).le
    by_cases hdeg : L = 0 ∨ β = 0
    · rw [twoPointMoment_zero_of_degenerate hdeg (by omega)]
      exact mul_nonneg (Real.rpow_nonneg hH0 _) (pow_nonneg hξ _)
    have hL : 1 ≤ L := Nat.pos_of_ne_zero fun hL => hdeg (Or.inl hL)
    have hβ0 : 0 < β := pos_iff_ne_zero.mpr fun hβ0 => hdeg (Or.inr hβ0)
    have hsum := (h_spatial_moment_flow L hL β hβ0 hβ (2 * N)).1
    have hs0 : 0 < (j : ℝ) / N :=
      div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj0) hNpos
    have hs1 : (j : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hj)
    have hlog : twoPointMoment L β (2 * j) ≤ twoPointMoment L β (2 * N) ^ ((j : ℝ) / N) := by
      simpa only [twoPointMoment, pow_even_rpow_ratio (norm_nonneg _) hN0] using
        tsum_weighted_rpow_le (fun z => pow_nonneg (norm_nonneg (latticeEuclid z)) (2 * N))
          (normalizedTwoPoint_nonneg L β) (summable_normalizedTwoPoint hβ)
          (tsum_normalizedTwoPoint hβ) hsum hs0 hs1
    have hM : 0 ≤ twoPointMoment L β (2 * N) :=
      tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L β z)
    calc
      _ ≤ twoPointMoment L β (2 * N) ^ ((j : ℝ) / N) := hlog
      _ ≤ (H * corrLength L β ^ (2 * N)) ^ ((j : ℝ) / N) :=
        Real.rpow_le_rpow hM hY hs0.le
      _ = _ := by
        rw [Real.mul_rpow hH0 (pow_nonneg hξ _), pow_even_rpow_ratio hξ hN0]
  refine ⟨hmoment, fun hN12 => ?_⟩
  have h12 : (12 : ℝ) ≤ N := by exact_mod_cast hN12
  have hpow : H ^ ((12 : ℝ) / N) ≤ H := by
    calc
      _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH ((div_le_one hNpos).mpr h12)
      _ = H := Real.rpow_one H
  exact (hmoment 12 hN12).trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg hξ 24))

end Z6

end
