module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.CovarianceSign

/-!
# Clock seed measure is dominated by the positive closure

Harris's inequality for the cluster sizes of two roots off a deleted set gives `q_11^U(x,y) ≤
E^U[|K_x|^2; y ∈ K_x]`; summing against the contact weights and the seed mixing masses gives the
domination of `clockSeedH` by `clockClosureMeasure`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary716

private theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

private theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

/-- Harris plus the same-cluster decomposition. -/
theorem offDeficit_le_sameCluster {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x y : Site) (hx : x ∉ U) :
    offDeficit L β U 1 1 x y ≤
      (∫⁻ ω in {ω | y ∈ clusterOff U ω x}, ((clusterOff U ω x).encard : ℝ≥0∞) ^ 2
        ∂percolationMeasure L β).toReal := by
  by_cases hy : y ∈ U
  · unfold offDeficit
    rw [offMoment_of_mem L β hy one_ne_zero]
    simp only [ENNReal.toReal_zero, mul_zero, zero_sub]
    exact (neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  set Ex : (Bond → Bool) → ℝ≥0∞ := fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) with hExd
  set Ey : (Bond → Bool) → ℝ≥0∞ := fun ω => ((clusterOff U ω y).encard : ℝ≥0∞) with hEyd
  have hEx : Measurable Ex :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)
  have hEy : Measurable Ey :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U y)
  have hMx : ∫⁻ ω, Ex ω ∂μ ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ U 1 x
    unfold offMoment at this
    simpa using this.ne
  have hMy : ∫⁻ ω, Ey ω ∂μ ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ U 1 y
    unfold offMoment at this
    simpa using this.ne
  have hM2x : ∫⁻ ω, Ex ω ^ 2 ∂μ ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ U 2 x).ne
  have hM2y : ∫⁻ ω, Ey ω ^ 2 ∂μ ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ U 2 y).ne
  have hXY : ∫⁻ ω, Ex ω * Ey ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => mul_le_sq_add_sq (Ex ω) (Ey ω))
    rw [lintegral_add_left (hEx.pow_const 2)]
    exact ENNReal.add_ne_top.2 ⟨hM2x, hM2y⟩
  -- Harris
  have hcx (ω : Bond → Bool) : clusterOff U ω x = cluster (closeAt U ω) x :=
    clusterOff_of_notMem hx ω
  have hcy (ω : Bond → Bool) : clusterOff U ω y = cluster (closeAt U ω) y :=
    clusterOff_of_notMem hy ω
  have hcov := covOff_nonneg L β U 1
    (f := fun K : Set Site => (K.encard : ℝ≥0∞))
    (fun K K' h => ENat.toENNReal_le.2 (Set.encard_le_encard h))
    Bridge.measurable_coe_encard x y
    (by simpa only [← hcx] using hMx) (by simpa only [pow_one, ← hcy] using hMy)
    (by simpa only [pow_one, ← hcx, ← hcy] using hXY)
  unfold covOff at hcov
  simp only [← hcx, ← hcy, pow_one] at hcov
  rw [← hμ] at hcov
  have hfx : ∀ᵐ ω ∂μ, Ex ω < ⊤ := ae_lt_top hEx hMx
  have hfy : ∀ᵐ ω ∂μ, Ey ω < ⊤ := ae_lt_top hEy hMy
  have hfxy : ∀ᵐ ω ∂μ, Ex ω * Ey ω < ⊤ := ae_lt_top (hEx.mul hEy) hXY
  have i1 : ∫ ω, (Ex ω).toReal ∂μ = (∫⁻ ω, Ex ω ∂μ).toReal :=
    integral_toReal hEx.aemeasurable hfx
  have i2 : ∫ ω, (Ey ω).toReal ∂μ = (∫⁻ ω, Ey ω ∂μ).toReal :=
    integral_toReal hEy.aemeasurable hfy
  have i3 : ∫ ω, (Ex ω).toReal * (Ey ω).toReal ∂μ = (∫⁻ ω, Ex ω * Ey ω ∂μ).toReal := by
    have h := integral_toReal (hEx.mul hEy).aemeasurable hfxy
    simp only [Pi.mul_apply, ENNReal.toReal_mul] at h
    exact h
  have hH : (∫⁻ ω, Ex ω ∂μ).toReal * (∫⁻ ω, Ey ω ∂μ).toReal ≤
      (∫⁻ ω, Ex ω * Ey ω ∂μ).toReal := by
    have h := hcov
    simp only [hExd, hEyd] at i1 i2 i3 ⊢
    rw [i1, i2, i3] at h
    linarith
  -- decomposition
  set S : Set (Bond → Bool) := {ω | y ∈ clusterOff U ω x} with hS
  have hSm : MeasurableSet S := (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
  have hpt : ∀ ω, Ex ω * Ey ω ≤
      (if clusterOff U ω x ≠ clusterOff U ω y then Ex ω * Ey ω else 0) +
        S.indicator (fun ω => Ex ω ^ 2) ω := by
    intro ω
    by_cases h : clusterOff U ω x = clusterOff U ω y
    · have hyS : ω ∈ S := by
        show y ∈ clusterOff U ω x
        rw [h, hcy]
        exact mem_cluster_self _ y
      simp [h, Set.indicator_of_mem hyS, hExd, hEyd, sq]
    · simp [h]
  set D1 : ℝ≥0∞ := ∫⁻ ω, (if clusterOff U ω x ≠ clusterOff U ω y then Ex ω * Ey ω else 0) ∂μ
    with hD1
  have hDeq : (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) ^ 1 * ((clusterOff U ω y).encard : ℝ≥0∞) ^ 1 ∂μ) = D1 := by
    rw [hD1, ← lintegral_indicator (Auxiliary47.measurable_off_distinct U x y)]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, pow_one, hExd, hEyd]
  have hWeq : (∫⁻ ω in S, ((clusterOff U ω x).encard : ℝ≥0∞) ^ 2 ∂μ) =
      ∫⁻ ω, S.indicator (fun ω => Ex ω ^ 2) ω ∂μ := by
    rw [← lintegral_indicator hSm]
  have hD1le : D1 ≤ ∫⁻ ω, Ex ω * Ey ω ∂μ :=
    lintegral_mono fun ω => by split_ifs <;> simp
  have hWle : ∫⁻ ω, S.indicator (fun ω => Ex ω ^ 2) ω ∂μ ≤ ∫⁻ ω, Ex ω ^ 2 ∂μ :=
    lintegral_mono fun ω => Set.indicator_le_self' (fun _ _ => bot_le) ω
  have hD1ne : D1 ≠ ⊤ := ne_top_of_le_ne_top hXY hD1le
  have hWne : ∫⁻ ω, S.indicator (fun ω => Ex ω ^ 2) ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top hM2x hWle
  have hsum : ∫⁻ ω, Ex ω * Ey ω ∂μ ≤ D1 + ∫⁻ ω, S.indicator (fun ω => Ex ω ^ 2) ω ∂μ := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left]
    exact (Measurable.ite (Auxiliary47.measurable_off_distinct U x y) (hEx.mul hEy) measurable_const)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD1ne, hWne⟩) hsum
  rw [ENNReal.toReal_add hD1ne hWne] at hr
  unfold offDeficit
  rw [hDeq, hWeq]
  have hMxe : offMoment L β U 1 x = ∫⁻ ω, Ex ω ∂μ := by simp [offMoment, hExd, hμ]
  have hMye : offMoment L β U 1 y = ∫⁻ ω, Ey ω ∂μ := by simp [offMoment, hEyd, hμ]
  rw [hMxe, hMye]
  linarith

/-- Pointwise comparison of the deficit with the closure weight. -/
theorem ofReal_clockDeficit_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) ≤
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
            ∂percolationMeasure L β := by
  unfold clockDeficit F18.contactSum
  have hnn : ∀ (x y : {x : Site // x ∉ F}),
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) *
        offDeficit L β F ((1 : ℕ+) : ℕ) ((1 : ℕ+) : ℕ) x.val y.val := fun x y =>
    mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.offDeficit_nonneg hβ F _ _ (by simp) (by simp) _ _)
  refine (ofReal_tsum_le_tsum_ofReal _ fun x => tsum_nonneg fun y => hnn x y).trans ?_
  refine tsum_le_tsum fun x => ?_
  refine (ofReal_tsum_le_tsum_ofReal _ fun y => hnn x y).trans ?_
  refine tsum_le_tsum fun y => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _))]
  gcongr
  exact ENNReal.ofReal_le_of_le_toReal
    (by simpa using offDeficit_le_sameCluster hβ F x.val y.val x.2)

end Auxiliary716

/-- Prove domination as an inequality for all nonnegative extended-real tests of the seed volume and
clock. This also handles tests of infinite integral. -/
theorem clock_seed_H_le_positive_closure {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℝ → ℕ → ℝ≥0∞) :
    let f := fun p : Finset Site × ℕ => φ (normalizedVolume L β p.1) p.2
    (∫⁻ p, f p ∂(ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β)) ≤
      ∫⁻ p, f p ∂clockClosureMeasure L β := by
  have _ := hL
  have _ := hβ₀
  intro f
  rw [lintegral_smul_measure]
  unfold clockSeedH clockClosureMeasure F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun N => ?_
  have h := Auxiliary716.ofReal_clockDeficit_le hβ F b c
  calc ENNReal.ofReal (cycleUnitU L β 2)⁻¹ *
        (F18.seedClockMass L β F E b c N *
          (ENNReal.ofReal (clockDeficit L β F 1 1 b c) * f (F, N)))
      = F18.seedClockMass L β F E b c N *
          (ENNReal.ofReal (clockDeficit L β F 1 1 b c) *
            ENNReal.ofReal (cycleUnitU L β 2)⁻¹ * f (F, N)) := by ring
    _ ≤ _ := by gcongr

end Z6
