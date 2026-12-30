module

public import Z6.Bridge.Critical
import PercLib.Percolation.Bond.Wiring.Collapse
import PercLib.Percolation.Bond.RowSum
import PercLib.Models.Tags.FiniteRangeExit

/-!
# Sharpness below the percolation threshold

For every `L` and every `β` below the percolation threshold `β_perc(L) = inf over β ≥ 0 with
P_β(|K_0| = ∞) > 0` (written with our measure and cluster), there is `c > 0` with `P_β(K_0 reaches
sup-distance n) ≤ exp(-c n)` for all `n`, and `χ(β) < ∞`.

Route: `χ < ∞` is PercLib's sharpness theorem through the bridge (`Z6.Bridge.Critical`). The tail
is PercLib's finite-range exit bound `√2 χ exp(-r/(4Rχ²))` for large `n`, and for small `n ≥ 1`
the bound `1 - P(all bonds at 0 closed) < 1` (PercLib's `law_all_closed_exponential`); an
elementary real lemma (`exists_rate`) merges the two into a pure exponential.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Bridge

open PercLib.Percolation.Bond

/-- Merging a uniform bound `1 - δ < 1` (for `n ≥ 1`) with an exponential bound with
prefactor into a pure exponential bound. -/
theorem exists_rate {B K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, p ≤ 1 - δ →
      p ≤ B * Real.exp (-(((n : ℝ) - 1) / K)) → p ≤ Real.exp (-(c * n)) := by
  set a : ℝ := 1 / K with ha_def
  have ha : 0 < a := by positivity
  set A : ℝ := max 0 (B * Real.exp a) with hA_def
  set N : ℕ := ⌈2 * A / a⌉₊ + 1 with hN_def
  have hN : (0 : ℝ) < N := by positivity
  have hc : 0 < min (a / 2) (δ / N) := lt_min (by positivity) (by positivity)
  refine ⟨min (a / 2) (δ / N), hc, fun n hn p h1 h2 => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  by_cases hnN : n < N
  · have hcn : min (a / 2) (δ / N) * n ≤ δ := by
      calc min (a / 2) (δ / N) * n ≤ δ / N * N :=
            mul_le_mul (min_le_right _ _) (by exact_mod_cast hnN.le) hn0 (by positivity)
        _ = δ := by field_simp
    calc p ≤ 1 - δ := h1
      _ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      _ ≤ Real.exp (-(min (a / 2) (δ / N) * n)) := Real.exp_le_exp.2 (by linarith)
  · rw [not_lt] at hnN
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hnN
    have hceil : 2 * A / a ≤ N := by
      calc 2 * A / a ≤ ⌈2 * A / a⌉₊ := Nat.le_ceil _
        _ ≤ N := by rw [hN_def]; push_cast; linarith
    have hAexp : A ≤ Real.exp (a * n / 2) := by
      have h2A : 2 * A ≤ N * a := (div_le_iff₀ ha).1 hceil
      have := mul_le_mul_of_nonneg_right hnR ha.le
      linarith [Real.add_one_le_exp (a * n / 2)]
    have hsplit : B * Real.exp (-(((n : ℝ) - 1) / K)) =
        B * Real.exp a * Real.exp (-(a * n)) := by
      rw [mul_assoc, ← Real.exp_add, ha_def]
      congr 2
      ring
    have hmin := mul_le_mul_of_nonneg_right (min_le_left (a / 2) (δ / N)) hn0
    calc p ≤ B * Real.exp a * Real.exp (-(a * n)) := by rw [← hsplit]; exact h2
      _ ≤ A * Real.exp (-(a * n)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (a * n / 2) * Real.exp (-(a * n)) :=
          mul_le_mul_of_nonneg_right hAexp (Real.exp_pos _).le
      _ = Real.exp (-(a / 2 * n)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(min (a / 2) (δ / N) * n)) := Real.exp_le_exp.2 (by linarith)

/-- Pairs at sup distance more than `L` are closed. -/
theorem intensityProfile_boxKernel_eq_zero {L : ℕ} {β : ℝ≥0} {x y : Fin 6 → ℤ}
    (h : (L : ℝ) < ‖x - y‖) : intensityProfile (boxKernel L) β s(x, y) = 0 := by
  have hJ : interaction L (y - x) = 0 := by
    unfold interaction
    rw [ite_eq_right_iff]
    rintro ⟨-, hb⟩
    refine absurd ?_ (not_le.2 h)
    rw [norm_sub_rev]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Int.norm_eq_abs]
    exact_mod_cast hb i
  apply Subtype.ext
  simp [intensityProfile, coe_boxKernel_mk, hJ]

/-- The finite-range exit bound, at the origin. -/
theorem law_reach_le_exit (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (hchi : chi (intensityProfile (boxKernel L) β) 0 < ⊤) :
    law (intensityProfile (boxKernel L) β)
        {ω | ∃ y, y ∈ PercLib.Percolation.Bond.cluster ω 0 ∧ (n : ℝ) ≤ ‖y‖} ≤
      ENNReal.ofReal (√2 * (chi (intensityProfile (boxKernel L) β) 0).toReal *
        Real.exp (-(((n : ℝ) - 1) /
          (4 * ((L : ℝ) + 1) * (chi (intensityProfile (boxKernel L) β) 0).toReal ^ 2)))) := by
  have hsup : (⨆ x, chi (intensityProfile (boxKernel L) β) x) =
      chi (intensityProfile (boxKernel L) β) 0 :=
    (iSup_congr fun x => chi_eq_of_transitive _ (boxKernel_transitive L) β x 0).trans iSup_const
  have h := PercLib.Models.law_exit_le_of_finite_range_of_iSup_chi_ne_top
    (intensityProfile (boxKernel L) β) (R := (L : ℝ) + 1) (by positivity)
    (fun _ _ hxy => intensityProfile_boxKernel_eq_zero (by linarith))
    (by rw [hsup]; exact hchi.ne) 0 ((n : ℝ) - 1)
  rw [hsup] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨y, hy, hny⟩
  exact ⟨y, hy, by rw [sub_zero]; linarith⟩

/-- For `n ≥ 1`, reaching sup-distance `n` needs an open bond at the origin. -/
theorem law_reach_le_one_sub (L : ℕ) (β : ℝ≥0) (n : ℕ) (hn : 1 ≤ n) :
    law (intensityProfile (boxKernel L) β)
        {ω | ∃ y, y ∈ PercLib.Percolation.Bond.cluster ω 0 ∧ (n : ℝ) ≤ ‖y‖} ≤
      1 - law (intensityProfile (boxKernel L) β) {ω | ∀ y, s(0, y) ∉ ω} := by
  have hmeas : MeasurableSet {ω : Config (Fin 6 → ℤ) | ∀ y, s(0, y) ∉ ω} :=
    measurableSet_setOfPred.2 (Measurable.forall fun y => measurable_set_notMem _)
  rw [← prob_compl_eq_one_sub hmeas]
  refine measure_mono ?_
  rintro ω ⟨y, hy, hny⟩ hall
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hny
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨w⟩ := hy
  cases w with
  | nil => exact hy0 rfl
  | cons h _ => exact hall _ ((openGraph_adj_iff ω _ _).1 h).1

theorem law_all_closed_pos (L : ℕ) (β : ℝ≥0) :
    0 < law (intensityProfile (boxKernel L) β) {ω | ∀ y, s(0, y) ∉ ω} := by
  have hinj : Function.Injective fun y : Fin 6 → ℤ => s(0, y) :=
    fun a b h => Sym2.congr_right.1 h
  rw [law_all_closed_exponential (fun y : Fin 6 → ℤ => s(0, y)) hinj (boxKernel L) β
    (boxKernel_summable L 0)]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem measurableSet_reach (n : ℕ) :
    MeasurableSet {ω : Bond → Bool | ∃ y ∈ Z6.cluster ω 0, (n : ℝ) ≤ ‖y‖} :=
  measurableSet_setOfPred.2 (Measurable.exists fun _ =>
    ((measurable_cluster 0).mem).and measurable_const)

/-- **Sharpness of the phase transition (Duminil-Copin–Tassion), as the paper uses it.** For every
`L` and every `β` below the percolation threshold `β_perc(L) = inf over β ≥ 0 with P_β(|K_0| = ∞) >
0`, there is `c > 0` such that the probability that the cluster of the origin reaches sup-norm
distance `n` is at most `exp(-c n)` for every `n`, and the susceptibility is finite. (`‖y‖` is the
sup norm of `y : Fin 6 → ℤ`.) -/
theorem sharpness_dct2016 (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) <
      ⨅ (β' : ℝ≥0) (_ : 0 < percolationMeasure L β' {ω | (Z6.cluster ω 0).encard = ⊤}),
        (β' : ℝ≥0∞)) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ Z6.cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (Real.exp (-(c * n)))) ∧
    susceptibility L β < ⊤ := by
  have hchi := susceptibility_lt_top_of_lt_percolationThreshold L β hβ
  refine ⟨?_, hchi⟩
  rw [susceptibility_eq_chi] at hchi
  have hε0 := law_all_closed_pos L β
  have hε1 : law (intensityProfile (boxKernel L) β) {ω | ∀ y, s(0, y) ∉ ω} ≤ 1 :=
    prob_le_one
  have hM : 0 < (chi (intensityProfile (boxKernel L) β) 0).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_chi _ 0)).ne' hchi.ne
  obtain ⟨c, hc, hrate⟩ := exists_rate
    (B := √2 * (chi (intensityProfile (boxKernel L) β) 0).toReal)
    (K := 4 * ((L : ℝ) + 1) * (chi (intensityProfile (boxKernel L) β) 0).toReal ^ 2)
    (δ := (law (intensityProfile (boxKernel L) β) {ω | ∀ y, s(0, y) ∉ ω}).toReal)
    (by positivity) (ENNReal.toReal_pos hε0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hε1))
  refine ⟨c, hc, fun n => ?_⟩
  rw [percolationMeasure_eq_map, Measure.map_apply measurable_toBondConfig (measurableSet_reach n)]
  have hpre : toBondConfig ⁻¹' {ω | ∃ y ∈ Z6.cluster ω 0, (n : ℝ) ≤ ‖y‖} =
      {ω | ∃ y, y ∈ PercLib.Percolation.Bond.cluster ω 0 ∧ (n : ℝ) ≤ ‖y‖} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cluster_toBondConfig]
  rw [hpre]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc _ ≤ 1 := prob_le_one
      _ = _ := by simp
  · have hp1 := law_reach_le_one_sub L β n hn
    have hp2 := law_reach_le_exit L β n hchi
    have hpt : law (intensityProfile (boxKernel L) β)
        {ω | ∃ y, y ∈ PercLib.Percolation.Bond.cluster ω 0 ∧ (n : ℝ) ≤ ‖y‖} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    rw [← ENNReal.ofReal_toReal hpt]
    refine ENNReal.ofReal_le_ofReal (hrate n hn _ ?_ (ENNReal.toReal_le_of_le_ofReal
      (by positivity) hp2))
    rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le hε1 ENNReal.one_ne_top]
    exact ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) hp1

end Z6.Bridge

end
