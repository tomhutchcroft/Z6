module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.EarlierExplorationGeneralTestBoundDSAux
import Z6.Proofs.EarlierExplorationGeneralTestBoundRateOfInputs
import Z6.Proofs.EarlierExplorationGeneralTestBoundTail
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
import Z6.Proofs.TripleContactPairMoments

/-!
# The general exploration estimate

`Z6.earlier_exploration_general_test_bound`, assembled as in the paper:

* `(p D_L)⁻¹ ≤ 8 G y` from `ana:beta-window` and `base:window`;
* `λ ≤ 1` on the history;
* the `L^m` assembly: off the event `E_u > 1` the truncated rate is at most `2 (p D_L)⁻¹ (H_g +
  a(u + 1))`; Hölder against `‖Υ_y‖_(2m)` on the event `E_u > 1` (Markov with the mean of `E_u`,
  the fourth test hypothesis) and on the large values of the omitted part; the omitted part has
  mean at most `Λ χ M_g λ^((n-1)ρ)` (second test hypothesis) and is interpolated between `L^1` and
  `L^(2m)`. The exponential `e^(-λ^(-ρ)/(4m))` is bounded by `C_ρ λ^((n-1)ρ/(2m))` with `C_ρ`
  depending on `n` (allowed by the order of the quantifiers).
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2561

/-- `exp(-(s t)) ≤ ((k / (e s))^k + 1) t^(-k)` for `s, t > 0` and `k ≥ 0`. -/
theorem exp_neg_le_const_rpow {k s t : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-(s * t)) ≤ ((k / (Real.exp 1 * s)) ^ k + 1) * t ^ (-k) := by
  rcases hk.eq_or_lt with h | h
  · subst h
    simp only [neg_zero, Real.rpow_zero, mul_one]
    have : Real.exp (-(s * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos hs ht])
    linarith
  · have h1 := exp_neg_le_rpow h hs ht
    have h2 : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht.le _
    nlinarith

/-- `(3 e^(-t/2) Λ)^(1/(2m)) ≤ 3 Λ e^(-t/(4m))` for `Λ ≥ 1`, `m ≥ 1`. -/
theorem rpow_tail_le {Λ t m : ℝ} (hΛ : 1 ≤ Λ) (hm : 1 ≤ m) :
    (3 * Real.exp (-t / 2) * Λ) ^ (1 / (2 * m)) ≤ 3 * Λ * Real.exp (-(1 / (4 * m) * t)) := by
  have hm0 : 0 < m := by linarith
  have hr1 : 1 / (2 * m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [show 3 * Real.exp (-t / 2) * Λ = (3 * Λ) * Real.exp (-t / 2) by ring,
    Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
  have h1 : (3 * Λ) ^ (1 / (2 * m)) ≤ 3 * Λ := by
    calc (3 * Λ) ^ (1 / (2 * m)) ≤ (3 * Λ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hr1
      _ = 3 * Λ := Real.rpow_one _
  have h2 : -t / 2 * (1 / (2 * m)) = -(1 / (4 * m) * t) := by field_simp; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end Auxiliary2561

/-- The nth moment in the second hypothesis uses the earlier deleted law. The rate is evaluated on the
terminal rooted cluster. -/
theorem earlier_exploration_general_test_bound (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (ρ : ℝ) (hρ : 0 < ρ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ Cρ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
    ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) →
      eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
        (C * flowG L β * chiReal L βy * Mg * flowLambda L β ^ (-2 * ρ) +
          Cρ * Λ ^ 2 * chiReal L β * Mg *
            flowLambda L β ^ (((n : ℝ) - 1) * ρ / (2 * m))) := by
  obtain ⟨L₁, hL₁⟩ := Auxiliary2561.pD_inv_le_of_inputs beta_difference_on_common_boundary_window
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => by
      obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, h⟩ :=
        stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1
      refine ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, fun L hL T hT β hβ h1 h2 => ?_⟩
      obtain ⟨a1, a2, -, a4, -⟩ := (h L hL T hT).2.2 β hβ h1 h2
      exact ⟨a1, a2, a4⟩)
    W hW δ M c₀ K K' hδ hc₀ hc₀1
  have hm0 : 0 < m := by linarith
  refine ⟨48, by norm_num, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  set k : ℝ := ((n : ℝ) - 1) / (2 * m) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  set Ck : ℝ := (k / (Real.exp 1 * (1 / (4 * m)))) ^ k + 1 with hCk
  have hCk0 : 0 ≤ Ck := by
    have : 0 ≤ (k / (Real.exp 1 * (1 / (4 * m)))) ^ k :=
      Real.rpow_nonneg (div_nonneg hk0 (mul_nonneg (Real.exp_pos 1).le
        (one_div_nonneg.2 (by linarith)))) _
    linarith
  refine ⟨3 * Ck + 2, by linarith, max L₁ (max ⌈c₀⁻¹⌉₊ 1), ?_⟩
  intro L hL T hT β hβ hs0 hβT βy hβy hs0y hlow hhalf g Mg Λ hMg hΛ Hg U hyp
  obtain ⟨h1, h2, h3, h4⟩ := hyp
  have hLL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hpD := hL₁ L hLL1 T hT β hβ hs0 hβT βy hβy hs0y hlow hhalf
  obtain ⟨hlam0, hlam1⟩ := Auxiliary242.lambda_le_one hL1 hLc hT hβ hs0 hβT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hΛ0 : 0 < Λ := by linarith
  have hlt : βy < β := by
    refine lt_of_le_of_ne hβy fun h => ?_
    rw [h] at hhalf
    linarith
  have hJ0 : 0 < entryJ L := by
    have h := two_mul_le_rangeCount L
    have hpos : (0 : ℝ) < (rangeCount L : ℕ) := by
      have : 0 < rangeCount L := by omega
      exact_mod_cast this
    unfold entryJ
    positivity
  have hd : 0 < ((β : ℝ) - (βy : ℝ)) * entryJ L :=
    mul_pos (sub_pos.2 (by exact_mod_cast hlt)) hJ0
  set p : ℝ := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L)) with hp
  have hp0 : 0 < p := by
    rw [hp]
    linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hd)]
  set c : ℝ := p / entryJ L / 2 with hc
  have hc0 : 0 < c := div_pos (div_pos hp0 hJ0) two_pos
  set ci : ℝ := c⁻¹ with hci
  have hci0 : 0 < ci := inv_pos.2 hc0
  have hciG : ci ≤ 16 * flowG L β * chiReal L βy := by
    have : ci = 2 * (p / entryJ L)⁻¹ := by rw [hci, hc, inv_div, div_eq_mul_inv]
    rw [this]
    linarith [hpD]
  set lam := flowLambda L β with hlam
  set w : ℝ := lam ^ ρ with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hlam0 ρ
  have hw1 : w ≤ 1 := Real.rpow_le_one hlam0.le hlam1 hρ.le
  set t : ℝ := w⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hw0
  have ht1 : 1 ≤ t := (one_le_inv₀ hw0).2 hw1
  have htlam : lam ^ (-ρ) = t := by rw [Real.rpow_neg hlam0.le]
  have ht2 : lam ^ (-2 * ρ) = t * t := by
    rw [show -2 * ρ = -ρ + -ρ by ring, Real.rpow_add hlam0, htlam]
  set e : ℝ := ((n : ℝ) - 1) * ρ / (2 * m) with he
  set V : ℝ := lam ^ e with hV
  have hV0 : 0 ≤ V := Real.rpow_nonneg hlam0.le _
  have htk : t ^ (-k) = V := by
    rw [← htlam, ← Real.rpow_mul hlam0.le, hV, he, hk]
    congr 1
    ring
  have hwV : (w ^ (n - 1)) ^ (1 / (2 * m)) = V := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, ← Real.rpow_mul hlam0.le, hV, he]
    congr 1
    rw [Nat.cast_sub hn1]
    push_cast
    ring
  have hW0 : 0 < w ^ (n - 1) := pow_pos hw0 _
  have hW1 : w ^ (n - 1) ≤ 1 := pow_le_one₀ hw0.le hw1
  set a : ℝ := t * Mg with ha
  have ha0 : 0 < a := mul_pos ht0 hMg
  obtain ⟨E, hEpt, hEint⟩ := earlier_exploration_general_test_bound_rate_of_inputs
    earlier_exploration_general_test_bound_tail L hL1 β hβ βy hβy g a ha0 t ht1
  have : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  have hAE := Auxiliary2561.aemeasurable_rootedLaw L β
  set E' := (hAE E).mk E with hE'
  have hE'm : Measurable E' := (hAE E).measurable_mk
  have hEE' : E =ᵐ[rootedLaw L β] E' := (hAE E).ae_eq_mk
  set S : Set (Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) := {q | 1 < E' q} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const hE'm
  set Ua : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun q => Auxiliary2561.truncRate L βy g (ENNReal.ofReal a) q.1 q.2 with hUa
  have hUaU : ∀ q, Ua q ≤ U q := fun q => Auxiliary2561.truncRate_le L βy g _ q.1 q.2
  have hgood : ∀ᵐ q ∂rootedLaw L β, q ∉ S →
      Ua q ≤ ENNReal.ofReal ci * Hg q + ENNReal.ofReal (ci * (a * (t + 1))) := by
    filter_upwards [hEE'] with q hq hqS
    have hEq : E q ≤ 1 := by rw [hq]; exact not_lt.1 hqS
    have hpt : ENNReal.ofReal c * Ua q ≤
        Hg q + ENNReal.ofReal a * (ENNReal.ofReal t + E q) := hEpt q
    calc Ua q = ENNReal.ofReal ci * (ENNReal.ofReal c * Ua q) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hci0.le, hci, inv_mul_cancel₀ hc0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ci * (Hg q + ENNReal.ofReal a * (ENNReal.ofReal t + 1)) := by
          gcongr
          exact hpt.trans (by gcongr)
      _ = _ := by
          rw [mul_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add ht0.le zero_le_one,
            ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul hci0.le]
  have hsplit := Auxiliary2561.eLpNorm_le_of_split (μ := rootedLaw L β) hm (hAE U) (hAE Ua) hS
    (H := fun q => ENNReal.ofReal ci * Hg q) (B := ENNReal.ofReal (ci * (a * (t + 1))))
    (s := ENNReal.ofReal (Λ * chiReal L β * Mg)) ENNReal.ofReal_ne_top (ae_of_all _ hUaU) hgood
  -- the bounded part
  have hT1 : eLpNorm (fun q => ENNReal.ofReal ci * Hg q) (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (ci * Mg) := by
    rw [Auxiliary2561.eLpNorm_const_mul_eq (hAE Hg) ENNReal.ofReal_ne_top hm0,
      ENNReal.ofReal_mul hci0.le]
    gcongr
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hn)).trans h1
  -- the event `E_u > 1`
  have hX : ENNReal.ofReal (zetaReal L β) * (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) /
      ENNReal.ofReal (chiReal L β * a) ≤ ENNReal.ofReal Λ := by
    have hχa : 0 < chiReal L β * a := mul_pos hχ ha0
    calc _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) / ENNReal.ofReal (chiReal L β * a) := by
          gcongr
      _ = ENNReal.ofReal (Λ * chiReal L β * Mg / (chiReal L β * a)) :=
          (ENNReal.ofReal_div_of_pos hχa).symm
      _ ≤ ENNReal.ofReal Λ := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hχa]
          have h0 : 0 ≤ Λ * chiReal L β * Mg := (mul_pos (mul_pos hΛ0 hχ) hMg).le
          have := mul_le_mul_of_nonneg_left ht1 h0
          have hr : Λ * (chiReal L β * a) = Λ * chiReal L β * Mg * t := by rw [ha]; ring
          rw [hr]
          linarith
  have hint : ∫⁻ q, E q ∂rootedLaw L β ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) := by
    refine hEint.trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.exp (-t / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (ENNReal.ofReal Λ) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hX (by norm_num)
      _ ≤ (ENNReal.ofReal Λ) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hΛ) (by norm_num)
      _ = ENNReal.ofReal Λ := ENNReal.rpow_one _
  have hμS : (rootedLaw L β) S ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) := by
    calc (rootedLaw L β) S ≤ (rootedLaw L β) {q | 1 ≤ E' q} :=
          measure_mono fun q hq => show 1 ≤ E' q from le_of_lt hq
      _ ≤ (∫⁻ q, E' q ∂rootedLaw L β) / 1 :=
          meas_ge_le_lintegral_div hE'm.aemeasurable one_ne_zero ENNReal.one_ne_top
      _ = ∫⁻ q, E q ∂rootedLaw L β := by
          rw [div_one]
          exact lintegral_congr_ae hEE'.symm
      _ ≤ _ := hint
  have hr2m : 0 ≤ 1 / (2 * m) := one_div_nonneg.2 (by linarith)
  have hT2 : (rootedLaw L β) S ^ (1 / (2 * m)) ≤ ENNReal.ofReal (3 * Λ * (Ck * V)) := by
    calc _ ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) ^ (1 / (2 * m)) :=
          ENNReal.rpow_le_rpow hμS hr2m
      _ = ENNReal.ofReal ((3 * Real.exp (-t / 2) * Λ) ^ (1 / (2 * m))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr2m
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine (Auxiliary2561.rpow_tail_le hΛ hm).trans ?_
          have h := Auxiliary2561.exp_neg_le_const_rpow hk0 (one_div_pos.2 (by linarith : 0 < 4 * m)) ht0
          rw [htk] at h
          exact mul_le_mul_of_nonneg_left h (by linarith)
  -- the omitted part
  have hn1' : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hR : ∫⁻ q, (U q - Ua q) ∂rootedLaw L β ≤
      ENNReal.ofReal (Λ * chiReal L β * Mg * w ^ (n - 1)) := by
    have hpt : ∀ q, U q - Ua q ≤ Auxiliary2561.omitRate L βy g (ENNReal.ofReal a) q.1 q.2 := fun q =>
      tsub_le_iff_left.2 (Auxiliary2561.explorationRate_le_trunc_add_omit L βy g _ q.1 q.2)
    have hom := Auxiliary2561.lintegral_omitRate_le (rootedLaw L β) (fun q => q) L βy g
      (a := ENNReal.ofReal a) (by simpa using ha0) ENNReal.ofReal_ne_top (n - 1)
    rw [hn1'] at hom
    have hMgn : Mg ^ n = Mg ^ (n - 1) * Mg := by rw [← pow_succ, hn1']
    calc _ ≤ ∫⁻ q, Auxiliary2561.omitRate L βy g (ENNReal.ofReal a) q.1 q.2 ∂rootedLaw L β :=
          lintegral_mono hpt
      _ ≤ _ := hom
      _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) / ENNReal.ofReal a ^ (n - 1) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_pow ha0.le, ← ENNReal.ofReal_div_of_pos (pow_pos ha0 _)]
          congr 1
          rw [ha, ht, mul_pow, inv_pow, hMgn]
          field_simp
  set s : ℝ := Λ * chiReal L β * Mg with hs
  have hs0 : 0 < s := mul_pos (mul_pos hΛ0 hχ) hMg
  have hT4 : ENNReal.ofReal s ^ (1 - 1 / m) * (∫⁻ q, (U q - Ua q) ∂rootedLaw L β) ^ (1 / m) ≤
      ENNReal.ofReal (s * V) := by
    have h1m : 0 ≤ 1 - 1 / m := by
      rw [sub_nonneg, div_le_one hm0]
      exact hm
    have hrm : 0 ≤ 1 / m := one_div_nonneg.2 hm0.le
    calc _ ≤ ENNReal.ofReal s ^ (1 - 1 / m) * ENNReal.ofReal (s * w ^ (n - 1)) ^ (1 / m) :=
          by gcongr
      _ = ENNReal.ofReal (s ^ (1 - 1 / m) * (s * w ^ (n - 1)) ^ (1 / m)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hs0.le h1m,
            ENNReal.ofReal_rpow_of_nonneg (mul_pos hs0 hW0).le hrm,
            ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
      _ ≤ ENNReal.ofReal (s * V) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow hs0.le hW0.le, ← mul_assoc, ← Real.rpow_add hs0,
            show 1 - 1 / m + 1 / m = (1 : ℝ) by ring, Real.rpow_one, ← hwV]
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          exact Real.rpow_le_rpow_of_exponent_ge hW0 hW1
            (one_div_le_one_div_of_le hm0 (by linarith))
  have hT5 : (rootedLaw L β) {q | ENNReal.ofReal s < U q - Ua q} ^ (1 / (2 * m)) ≤
      ENNReal.ofReal V := by
    have hmu : (rootedLaw L β) {q | ENNReal.ofReal s < U q - Ua q} ≤
        ENNReal.ofReal (w ^ (n - 1)) := by
      calc _ ≤ (rootedLaw L β) {q | ENNReal.ofReal s ≤ U q - Ua q} :=
            measure_mono fun q hq => show ENNReal.ofReal s ≤ U q - Ua q from le_of_lt hq
        _ ≤ (∫⁻ q, (U q - Ua q) ∂rootedLaw L β) / ENNReal.ofReal s :=
            meas_ge_le_lintegral_div (hAE _) (by simpa using hs0) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (s * w ^ (n - 1)) / ENNReal.ofReal s := by gcongr
        _ = ENNReal.ofReal (w ^ (n - 1)) := by
            rw [← ENNReal.ofReal_div_of_pos hs0]
            congr 1
            field_simp
    calc _ ≤ ENNReal.ofReal (w ^ (n - 1)) ^ (1 / (2 * m)) := ENNReal.rpow_le_rpow hmu hr2m
      _ = ENNReal.ofReal V := by rw [ENNReal.ofReal_rpow_of_nonneg hW0.le hr2m, hwV]
  -- assembly
  have hP1 : ci * Mg + ci * (a * (t + 1)) ≤ 48 * flowG L β * chiReal L βy * Mg * (t * t) := by
    have key : 48 * flowG L β * chiReal L βy * Mg * (t * t) - (ci * Mg + ci * (a * (t + 1))) =
        3 * Mg * (t * t) * (16 * flowG L β * chiReal L βy - ci) +
          ci * Mg * ((2 * t + 1) * (t - 1)) := by rw [ha]; ring
    have hA : 0 ≤ 3 * Mg * (t * t) * (16 * flowG L β * chiReal L βy - ci) :=
      mul_nonneg (by positivity) (by linarith)
    have hB : 0 ≤ ci * Mg * ((2 * t + 1) * (t - 1)) :=
      mul_nonneg (mul_pos hci0 hMg).le (mul_nonneg (by linarith) (by linarith))
    linarith
  have hP2 : s * (3 * Λ * (Ck * V)) + (s * V + s * V) ≤
      (3 * Ck + 2) * Λ ^ 2 * chiReal L β * Mg * V := by
    have key : (3 * Ck + 2) * Λ ^ 2 * chiReal L β * Mg * V -
        (s * (3 * Λ * (Ck * V)) + (s * V + s * V)) =
          2 * (Λ * (chiReal L β * Mg * V) * (Λ - 1)) := by rw [hs]; ring
    have hZ : 0 ≤ 2 * (Λ * (chiReal L β * Mg * V) * (Λ - 1)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hΛ0.le
        (mul_nonneg (mul_pos hχ hMg).le hV0)) (by linarith))
    linarith
  calc eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ _ := hsplit
    _ ≤ (ENNReal.ofReal (ci * Mg) + ENNReal.ofReal (ci * (a * (t + 1))) +
          ENNReal.ofReal s * ENNReal.ofReal (3 * Λ * (Ck * V))) +
        (ENNReal.ofReal (s * V) + ENNReal.ofReal s * ENNReal.ofReal V) :=
        add_le_add (add_le_add (add_le_add hT1 le_rfl) (mul_le_mul' h3 hT2))
          (add_le_add hT4 (mul_le_mul' h3 hT5))
    _ = ENNReal.ofReal ((ci * Mg + ci * (a * (t + 1)) + s * (3 * Λ * (Ck * V))) +
          (s * V + s * V)) := by
        have h0 : 0 ≤ 3 * Λ * (Ck * V) := by positivity
        rw [← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_mul hs0.le,
          ← ENNReal.ofReal_add (mul_pos hci0 hMg).le (mul_pos hci0 (mul_pos ha0 (by linarith))).le,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hs0.le h0),
          ← ENNReal.ofReal_add (mul_nonneg hs0.le hV0) (mul_nonneg hs0.le hV0),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [ht2]
        linarith

end Z6
