module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Model.Monotonicity
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.UniformVolumeTail

/-!
# Uniform tails and integrability on subcritical intervals

Sharpness and the tree-graph volume tail give exponential bounds at the right endpoint.
Expectations of increasing measurable cluster functionals are monotone in the intensity.
Applying this to each truncated moment reduces uniform integrability to integrability
at the endpoint.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary31

open PercLib.Percolation.Bond in
private theorem volumeTail {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      percolationMeasure L β {ω | (n : ℕ∞) ≤ (Z6.cluster ω 0).encard} ≤
        ENNReal.ofReal (B * Real.exp (-(c * n))) := by
  let q := intensityProfile (Bridge.boxKernel L) β
  have hM : (⨆ x, chi q x) = chi q 0 :=
    (iSup_congr fun x => chi_eq_of_transitive _ (Bridge.boxKernel_transitive L) β x 0).trans
      iSup_const
  have hχ : chi q 0 ≠ ⊤ := by
    rw [← Bridge.susceptibility_eq_chi]
    exact (susceptibility_lt_top hβ).ne
  let a := (chi q 0).toReal
  have ha : 0 < a := ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_chi q 0)).ne' hχ
  let B := 1 + a / a ^ 2
  have hB : 1 ≤ B := by dsimp [B]; linarith [div_nonneg ha.le (sq_nonneg a)]
  refine ⟨(2 * a ^ 2)⁻¹, by positivity, B, hB, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc _ ≤ 1 := prob_le_one
         _ ≤ _ := by simpa using (ENNReal.ofReal_le_ofReal hB)
  have htail := law_encard_cluster_ge_le_min q 0 (by rw [hM]; exact hχ)
    (n := (n : ℝ)) (by exact_mod_cast hn)
  rw [hM] at htail
  have hmeas : MeasurableSet {K : Set (Fin 6 → ℤ) | (n : ℕ∞) ≤ K.encard} :=
    measurable_encard (MeasurableSet.of_discrete : MeasurableSet (Ici (n : ℕ∞)))
  have hevent : MeasurableSet {ω | (n : ℕ∞) ≤ (Z6.cluster ω 0).encard} :=
    Bridge.measurable_cluster 0 hmeas
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
    hevent]
  refine (measure_mono ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal
    ((min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_))))
  · intro ω hω
    change (n : ℕ∞) ≤ (Z6.cluster (Bridge.toBondConfig ω) 0).encard at hω
    rw [Bridge.cluster_toBondConfig] at hω
    change ENNReal.ofReal (n : ℝ) ≤ _
    simpa using ENat.toENNReal_le.2 hω
  · dsimp [B, a]
    rw [div_eq_inv_mul (n : ℝ)]

private theorem reach_mono (L : ℕ) {β β' : ℝ≥0} (h : β ≤ β') (n : ℕ) :
    percolationMeasure L β (Foundations.reachEvent n) ≤
      percolationMeasure L β' (Foundations.reachEvent n) := by
  classical
  let S := {K : Set (Fin 6 → ℤ) | ∃ y ∈ K, (n : ℝ) ≤ ‖y‖}
  have hS : MeasurableSet S := measurableSet_setOfPred.2 (Measurable.exists fun y =>
    (measurable_set_mem y).and measurable_const)
  have hev (μ : Measure (Bond → Bool)) : μ (Foundations.reachEvent n) =
      ∫⁻ ω, (S.indicator 1 : _ → ℝ≥0∞) (cluster ω 0) ∂μ :=
    (lintegral_indicator_one (μ := μ) (Bridge.measurable_cluster 0 hS)).symm
  rw [hev, hev]
  refine lintegral_cluster_mono L h (measurable_one.indicator hS) fun K K' hKK' => ?_
  by_cases hK : K ∈ S
  · obtain ⟨y, hy, hny⟩ := hK
    have hK' : K' ∈ S := ⟨y, hKK' hy, hny⟩
    rw [indicator_of_mem (show K ∈ S from ⟨y, hy, hny⟩), indicator_of_mem hK']
    exact le_rfl
  · simp [Set.indicator_of_notMem hK]

/-- Truncating an increasing cluster observable on an upper level set preserves monotonicity.
At the right endpoint the truncated observables vanish almost surely. -/
private theorem uniformTailIntegral {L : ℕ} {b : ℝ≥0}
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) (hm : Measurable F) (hmono : Monotone F)
    (hfin : ∫⁻ ω, F (cluster ω 0) ∂percolationMeasure L b < ⊤) :
    Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ F (cluster ω 0)}, F (cluster ω 0) ∂percolationMeasure L β)
      atTop (𝓝 0) := by
  classical
  let T (M : ℕ) := {K | (M : ℝ≥0∞) ≤ F K}
  let G (M : ℕ) := (T M).indicator F
  have hT (M : ℕ) : MeasurableSet (T M) := measurableSet_le measurable_const hm
  have hG (M : ℕ) : Measurable (G M) := hm.indicator (hT M)
  have hGmono (M : ℕ) : Monotone (G M) := by
    intro A B hAB
    by_cases hA : A ∈ T M
    · have hB : B ∈ T M := le_trans hA (hmono hAB)
      simpa [G, indicator_of_mem hA, indicator_of_mem hB] using hmono hAB
    · simp [G, indicator_of_notMem hA]
  have hid (M : ℕ) (β : ℝ≥0) :
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ F (cluster ω 0)}, F (cluster ω 0) ∂percolationMeasure L β =
      ∫⁻ ω, G M (cluster ω 0) ∂percolationMeasure L β :=
    (lintegral_indicator (Bridge.measurable_cluster 0 (hT M)) _).symm
  have heq (M : ℕ) :
      (⨆ (β : ℝ≥0) (_ : β ≤ b), ∫⁻ ω, G M (cluster ω 0) ∂percolationMeasure L β) =
      ∫⁻ ω, G M (cluster ω 0) ∂percolationMeasure L b :=
    le_antisymm (iSup₂_le fun _ h => lintegral_cluster_mono L h (hG M) (hGmono M))
      (le_iSup₂_of_le b le_rfl le_rfl)
  simp_rw [hid, heq]
  have hlim : ∀ᵐ ω ∂percolationMeasure L b,
      Tendsto (fun M : ℕ => G M (cluster ω 0)) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top (hm.comp (Bridge.measurable_cluster 0)) hfin.ne] with ω hω
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω.ne
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with M hM
    have hnot : cluster ω 0 ∉ T M := not_le.2 (hN.trans_le (Nat.cast_le.mpr hM))
    simp [G, indicator_of_notMem hnot]
  simpa only [Function.comp_apply, lintegral_zero] using tendsto_lintegral_of_dominated_convergence
    (μ := percolationMeasure L b) (f := fun _ => 0) (fun ω => F (cluster ω 0))
    (fun M => (hG M).comp (Bridge.measurable_cluster 0))
    (fun M => Eventually.of_forall fun ω => Set.indicator_le_self (T M) F (cluster ω 0))
    hfin.ne hlim

private theorem spatialMoment_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    ∫⁻ ω, ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
      ∂percolationMeasure L β < ⊤ := by
  refine Foundations.lintegral_lt_top_of_ball_bound hβ _
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k)) (6 + k) fun ω m hm => ?_
  have hpt (x : cluster ω 0) : ‖latticeEuclid x‖ ≤ 3 * (2 * m + 1 : ℝ) := by
    have hs : ‖latticeEuclid x‖ ^ 2 ≤ 6 * (m : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (latticeEuclid x i) ^ 2 ≤ ∑ _i : Fin 6, (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := Foundations.abs_le_of_norm_lt (hm x x.2) i
            change (((x : Fin 6 → ℤ) i : ℝ) ^ 2) ≤ _
            have hi' : |((x : Fin 6 → ℤ) i : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hi
            exact sq_le_sq' (abs_le.1 hi').1 (abs_le.1 hi').2
        _ = _ := by simp
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hs.trans (by nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m])
  have henc := ENat.toENNReal_le.2 (Foundations.encard_le_of_forall_norm_lt hm)
  calc ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
      ≤ ∑' _x : cluster ω 0, ENNReal.ofReal ((3 * (2 * m + 1 : ℝ)) ^ k) :=
        tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt x) _)
    _ = ((cluster ω 0).encard : ℝ≥0∞) * _ := ENNReal.tsum_set_const _ _
    _ ≤ _ := mul_le_mul_left henc _
    _ = _ := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      rw [mul_pow, pow_add]
      congr 1
      ring

end Auxiliary31

/-- **Uniform exponential tails below `β_c`.** For every compact subcritical interval (contained in
some `[0, β₂]`, `β₂ < β_c`) there are `c > 0`, `C` with, uniformly in `β ∈ [0, β₂]`: `χ ≤ C`,
`P(|K| ≥ n) ≤ C e^(-cn)` and `P(radius(K) ≥ n) ≤ C e^(-cn)` (sup-norm radius about the root).
Consequently the volume powers `|K|^k` and the spatial moments `∑_(x ∈ K) |x|^k` are uniformly
integrable on `[0, β₂]`.
"every fixed marked sum and every fixed spatial moment" is recorded through the uniform
exponential tails (which dominate every fixed polynomial in `|K|` and the radius) and the uniform
integrability of `|K|^k` and `∑_(x ∈ K)|x|^k`. -/
theorem subcritical_uniform_integrability {L : ℕ} (hL : 1 ≤ L) {β₂ : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)) := by
  classical
  -- Both endpoint estimates hold for every range.
  have _hL := hL
  obtain ⟨v, hv, B, hB, hvol⟩ := Auxiliary31.volumeTail hβ₂
  have hcrit : (β₂ : ℝ≥0∞) < ⨅ (b : ℝ≥0)
      (_ : 0 < percolationMeasure L b {ω | (cluster ω 0).encard = ⊤}), (b : ℝ≥0∞) := by
    rwa [Bridge.iInf_percolation_eq_rootCriticalIntensity,
      ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  obtain ⟨⟨r, hr, hrad⟩, hχ⟩ := Bridge.sharpness_dct2016 L β₂ hcrit
  let C := max B (susceptibility L β₂).toReal
  have hBC : B ≤ C := le_max_left _ _
  have h1C : 1 ≤ C := hB.trans hBC
  have hexp {t : ℝ} (ht : min v r ≤ t) (n : ℕ) :
      Real.exp (-(t * n)) ≤ Real.exp (-(min v r * n)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht n.cast_nonneg))
  refine ⟨⟨min v r, lt_min hv hr, C, fun β hb => ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · calc susceptibility L β ≤ susceptibility L β₂ := susceptibility_mono L hb
         _ = ENNReal.ofReal (susceptibility L β₂).toReal := (ENNReal.ofReal_toReal hχ.ne).symm
         _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · intro n
    exact ((percolationMeasure_tail_mono L hb n).trans (hvol n)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul hBC (hexp (min_le_left _ _) n)
        (Real.exp_pos _).le (zero_le_one.trans h1C)))
  · intro n
    refine ((Auxiliary31.reach_mono L hb n).trans (hrad n)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Real.exp (-(r * n)) ≤ Real.exp (-(min v r * n)) := hexp (min_le_right _ _) n
         _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le h1C
  · intro k
    exact Auxiliary31.uniformTailIntegral (fun K => (K.encard : ℝ≥0∞) ^ k)
      (Bridge.measurable_coe_encard.pow_const k)
      (fun _ _ h => pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (encard_le_encard h)) _)
      (lintegral_encard_pow_lt_top hβ₂ k)
  · intro k
    let w (x : Fin 6 → ℤ) := ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
    let F (K : Set (Fin 6 → ℤ)) := ∑' x : K, w x
    have hF (K : Set (Fin 6 → ℤ)) : F K = ∑' x, K.indicator w x := tsum_subtype K w
    apply Auxiliary31.uniformTailIntegral F _ _ (Auxiliary31.spatialMoment_finite hβ₂ k)
    · rw [funext hF]
      refine Measurable.tsum fun x => ?_
      simp only [Set.indicator_apply]
      exact Measurable.ite (measurableSet_mem x) measurable_const measurable_const
    · intro A B hAB
      rw [hF, hF]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ A
      · simp [hx, hAB hx]
      · simp [hx]

end Z6
