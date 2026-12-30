module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Model.Monotonicity

/-! # Uniform spatial moments -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The normalized joining-pair law has nonnegative spatial moments. -/
private theorem sigmaMoment_nonneg_of_flowG (L : ℕ) (β : ℝ) (p : ℕ)
    (hG : 0 ≤ flowG L β) : 0 ≤ sigmaMoment L β p := by
  classical
  unfold sigmaMoment
  refine tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) ?_
  have hmono : Monotone (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) := by
    intro b c hbc
    apply ENNReal.toReal_mono (twoPoint_ne_top L _ z)
    rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
    refine lintegral_cluster_mono L (Real.toNNReal_le_toNNReal hbc)
      (measurable_one.indicator (measurableSet_mem z)) ?_
    intro A B hAB
    by_cases hz : z ∈ A
    · simp [hz, hAB hz]
    · simp [hz]
  exact div_nonneg (hmono.monotoneOn (Set.Ici 0)).derivWithin_nonneg
    (mul_nonneg hG (sq_nonneg _))

/-- Jensen's inequality on the ordered pairs of sites of a finite cluster. -/
private theorem pair_distance_jensen (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ)
    (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal ((((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) ≤
      ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n) *
        (((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))) := by
  classical
  by_cases hA : A = ∅
  · subst A
    simp [Nat.ne_of_gt hn]
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let w : ℝ := ((A.card : ℝ) ^ 2)⁻¹
  have hw : 0 ≤ w := by positivity
  have hweight : ∑ _ ∈ A ×ˢ A, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ hcard.ne')
  have hJ : (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n ≤
      w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n) := by
    have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (t := A ×ˢ A) (w := fun _ => w)
      (p := fun uv => ‖latticeEuclid (uv.1 - uv.2)‖ ^ 2)
      (fun _ _ => hw) hweight (fun uv _ => sq_nonneg ‖latticeEuclid (uv.1 - uv.2)‖)
    simpa only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_product, ← pow_mul] using h
  have hsum : ENNReal.ofReal (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n)) =
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun u _ => ENNReal.ofReal_sum_of_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _
  calc
    _ = ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) := by
        rw [mul_inv_rev, mul_assoc, mul_pow]
    _ ≤ ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((ξ ^ 2)⁻¹) ^ n),
          ENNReal.ofReal_mul hw, hsum]
        simp only [w, ENNReal.ofReal_inv_of_pos (pow_pos hcard _),
          ENNReal.ofReal_pow hcard.le, ENNReal.ofReal_natCast]

/-- The geometric moment estimate from Jensen and the finite-cluster rerooting identity. -/
private theorem geometric_moment_le (n : ℕ) (hn : 1 ≤ n) {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {C : ℝ} (hC : 0 ≤ C)
    (hMoment : twoPointMoment L β (2 * n) ≤ C * corrLength L β ^ (2 * n))
    (hReroot : volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))) =
        ENNReal.ofReal (twoPointMoment L β (2 * n))) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal
      ((((A.card : ℝ) ^ 2 * corrLength L β ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C := by
  classical
  let P : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))
  let c : ℝ := ((corrLength L β ^ 2)⁻¹) ^ n
  have hc : 0 ≤ c := by positivity
  have hpoint (B : Set (Fin 6 → ℤ)) :
      finLift (fun A => ENNReal.ofReal ((((A.card : ℝ) ^ 2 * corrLength L β ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) B ≤
        ENNReal.ofReal c * finLift P B := by
    by_cases hB : B.Finite
    · rw [← hB.coe_toFinset, finLift_coe, finLift_coe]
      exact pair_distance_jensen n hn (corrLength L β) _
    · simp [finLift, hB]
  calc
    _ ≤ volumeBiased L β (fun B => ENNReal.ofReal c * finLift P B) := by
      unfold volumeBiased
      exact ENNReal.div_le_div_right (lintegral_mono fun ω => by
        gcongr
        exact hpoint (cluster ω 0)) _
    _ = ENNReal.ofReal (c * twoPointMoment L β (2 * n)) := by
      rw [volumeBiased_const_mul hβ, show volumeBiased L β (finLift P) = _ from hReroot,
        ENNReal.ofReal_mul hc]
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      have hc_eq : c = (corrLength L β ^ (2 * n))⁻¹ := by simp only [c, inv_pow, pow_mul]
      calc
        c * twoPointMoment L β (2 * n) ≤ c * (C * corrLength L β ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hMoment hc
        _ = C * ((corrLength L β ^ (2 * n))⁻¹ * corrLength L β ^ (2 * n)) := by
          rw [hc_eq]
          ring
        _ ≤ C := by
          by_cases hξ : corrLength L β ^ (2 * n) = 0
          · simpa [hξ] using hC
          · rw [inv_mul_cancel₀ hξ, mul_one]

set_option linter.unusedVariables false in
/-- Uniform spatial moments, the geometric moment bound, and uniform mark profile derivatives on the
stopped history, given the exit closure, spatial rerooting, and derivative estimates. -/
theorem uniform_spatial_moments_of_inputs
    (h_spatial_moments_exit_closure : ∀ (N : ℕ) (hN : 12 ≤ N)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ CN : ℝ, ∀ H : ℝ, 4 * CN < H → 2 * K N < H → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
          twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
            sigmaMoment L βt (2 * N) ≤
              19 / 8 * twoPointMoment L βt (2 * N) + CN * corrLength L βt ^ (2 * N)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
          twoPointMoment L βt (2 * N) < H * corrLength L βt ^ (2 * N)) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n))
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
      (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt 0 A =
          susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
              ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
      volumeBiased L βs (finLift fun A =>
          ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
            ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
        ENNReal.ofReal (twoPointMoment L βs p) ∧
      volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
        ENNReal.ofReal (twoPointMoment L βt p))
    (h_mark_profile_derivative_bounds : ∀ (n : ℕ) (hn : 1 ≤ n)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          (∀ w : ℝ, markProfileF L βt w =
              phi L βt (axisFrequency L βt w) * (volumeBiased L βt fun K =>
              (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
                ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re ^ 2) ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞)
            (fun w : ℝ => (volumeBiased L βt fun K =>
              (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => phi L βt (axisFrequency L βt w)) ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j
                (fun w : ℝ => (volumeBiased L βt fun K =>
              (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) w| ≤
              2 ^ j * sigmaMoment L βt j / (flowG L βt * corrLength L βt ^ j) ∧
            |iteratedDeriv j (fun w : ℝ => phi L βt (axisFrequency L βt w)) w| ≤
              twoPointMoment L βt j / corrLength L βt ^ j ∧
            |iteratedDeriv j (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) w| ≤
              sigmaMoment L βt j / corrLength L βt ^ j ∧
            (volumeBiased L βt fun K =>
              (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal ≤ (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ∧
            (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ≤ (flowG L βt)⁻¹ ∧
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt := by
  let N : ℕ := max n 12
  obtain ⟨CN, hExit⟩ := h_spatial_moments_exit_closure N (le_max_right n 12) δ M c₀ K K' hc₀ hc₀1
  let H : ℝ := max (4 * CN) (2 * K N) + 1
  have hCN : 4 * CN < H := by dsimp [H]; linarith [le_max_left (4 * CN) (2 * K N)]
  have hK : 2 * K N < H := by dsimp [H]; linarith [le_max_right (4 * CN) (2 * K N)]
  obtain ⟨Cm, Lm, hMoments⟩ := hExit H hCN hK
  obtain ⟨Cd, Ld, hDerivatives⟩ := h_mark_profile_derivative_bounds n hn δ M c₀ K K' hc₀ hc₀1
  let C : ℝ := max 0 (max Cm Cd)
  have hC : 0 ≤ C := le_max_left _ _
  have hCm : Cm ≤ C := (le_max_left Cm Cd).trans (le_max_right _ _)
  have hCd : Cd ≤ C := (le_max_right Cm Cd).trans (le_max_right _ _)
  refine ⟨C, max Lm Ld, ?_⟩
  intro L hL T hHistory βt hβt hStart hStop
  have hm : Lm ≤ L := (le_max_left Lm Ld).trans hL
  have hd : Ld ≤ L := (le_max_right Lm Ld).trans hL
  have hMoment := (hMoments L hm T hHistory).2.2 n hn (le_max_left n 12) βt hβt hStart hStop
  have hBound : twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
      C * corrLength L βt ^ (2 * n) :=
    hMoment.trans (mul_le_mul_of_nonneg_right hCm (pow_nonneg (corrLength_nonneg L βt) _))
  have hG : 0 ≤ flowG L βt := flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβt)
  have hTwoPoint : twoPointMoment L βt (2 * n) ≤ C * corrLength L βt ^ (2 * n) :=
    (le_add_of_nonneg_right (sigmaMoment_nonneg_of_flowG L βt (2 * n) hG)).trans hBound
  -- The rerooted pair identity at the earlier intensity applies with any later subcritical one.
  obtain ⟨b, htb, hb⟩ := exists_between hβt
  lift b to ℝ≥0 using (ne_top_of_lt hb)
  have hReroot := (h_spatial_reroot L βt b (ENNReal.coe_lt_coe.mp htb) hb (2 * n)).2.1
  obtain ⟨_, hSmooth, _, _, _, hDeriv⟩ := hDerivatives L hd T hHistory βt hβt hStart hStop
  refine ⟨hBound, geometric_moment_le n hn hβt hC hTwoPoint hReroot, hSmooth, ?_⟩
  intro j hj w
  obtain ⟨_, _, _, _, _, hF⟩ := hDeriv j hj w
  exact hF.trans (div_le_div_of_nonneg_right hCd hG)

end Z6
