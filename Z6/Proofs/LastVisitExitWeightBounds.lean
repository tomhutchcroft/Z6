module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Foundations.CovarianceSign
import Z6.Bridge.Sharpness
import Z6.Foundations.TreeGraphBounds
import PercLib.Models.NormalizedSmallIntensity
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Bounds on the last-visit exit weight

The bounds use only `1 - exp(-t) ≤ t`, the row sum of the interaction, and `𝔼^C |K_x| ≤ χ`; the
cluster conditioning input is not needed.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary226

theorem offMoment_le_volumeMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A k x ≤ volumeMoment L β k := by
  simp only [offMoment, clusterOff_of_notMem hx]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply pow_le_pow_left'
      apply ENat.toENNReal_le.mpr
      apply encard_le_encard
      intro y hy
      apply (isUpperSet_connection x y) (a := closeAt A ω) (b := ω) _ hy
      intro e
      classical
      simp only [closeAt]
      split_ifs <;> simp
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x (fun s => (s.encard : ℝ≥0∞) ^ k)
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

theorem flow_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < flowG L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [flowG]
  apply div_pos _ (sq_pos_of_pos hχ)
  by_cases hp : 0 < β
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds (show 0 < (β : ℝ) from hp))]
    open PercLib.Percolation.Bond in
    have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
      intro x
      simp [Bridge.boxKernel_mk, interaction]
    open PercLib.Percolation.Bond in
    have hnonzero : Bridge.boxKernel L ≠ 0 := by
      intro hz
      have he := congrArg (fun k => k s((0 : Fin 6 → ℤ), Pi.single 0 1)) hz
      rw [Bridge.boxKernel_mk, sub_zero] at he
      exact (Real.toNNReal_pos.mpr (Foundations.interaction_single_pos hL)).ne' he
    have hder := (PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
        (Bridge.boxKernel L) hdiag hnonzero (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)).2
    have hd := hder (β : ℝ) (by
      refine ⟨hp, ?_⟩
      simpa only [Real.toNNReal_coe, ← Bridge.criticalIntensity_eq_rootCriticalIntensity] using hβ)
    have heq : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
        (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
      funext b
      rw [chiReal, Bridge.susceptibility_eq_chi]
    rwa [heq]
  have hz : β = 0 := le_antisymm (not_lt.mp hp) bot_le
  subst β
  change 0 < derivWithin (chiReal L) (Ici 0) 0
  open PercLib.Percolation.Bond in
  have hrow : ∀ v : Fin 6 → ℤ,
      rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v = 1 := by
    intro v
    classical
    rw [rowSum_def]
    have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
      (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
    calc
      (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
          = ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
            tsum_congr fun w => by
              split_ifs with h
              · subst w
                simp [interaction]
              · simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
      _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
      _ = 1 := by
        have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
            ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
        rw [ht, Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  have hzero : chiReal L 0 = 1 := by
    simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hd : HasDerivWithinAt (chiReal L) 1 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp
    rw [hset]
    have hlo : Tendsto (fun x : ℝ => 1 - x / 2) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => 1 - x / 2) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 := by fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - x / 2 ≤ slope (chiReal L) 0 x ∧
        slope (chiReal L) 0 x ≤ (1 - x)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with x hx hx1
      have hx0 : 0 < x := hx
      obtain ⟨_, h1, h2⟩ := PercLib.Models.NormalizedSmallIntensity.toReal_chi_bounds
        (Bridge.boxKernel L) hrow hx0.le hx1 0
      rw [← Bridge.susceptibility_eq_chi] at h1 h2
      change _ ≤ chiReal L x at h1
      change chiReal L x ≤ _ at h2
      rw [slope_def_field, hzero, sub_zero, le_div_iff₀ hx0, div_le_iff₀ hx0]
      constructor
      · nlinarith
      · have hmul := inv_mul_cancel₀ (sub_ne_zero.mpr hx1.ne')
        nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ => And.left)
      (hb.mono fun _ => And.right)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  norm_num

theorem row_sum {L : ℕ} (hL : 1 ≤ L) (a : Fin 6 → ℤ) :
    ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
  calc
    _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
      (Equiv.subRight a).tsum_eq _
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) hL]
      simp

/-- The exterior sum in the exit weight. -/
noncomputable def exitT (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ C},
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
      offMoment L β C 1 x

/-- The rate-weighted exterior moment seen from `w`. -/
noncomputable def exitR (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (interaction L (x.1 - w)) *
      offMoment L β C 1 x

theorem one_sub_exp_le (L : ℕ) (β : ℝ≥0) (y : Fin 6 → ℤ) :
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L y))) ≤
      (β : ℝ≥0∞) * ENNReal.ofReal (interaction L y) := by
  have h : 1 - Real.exp (-((β : ℝ) * interaction L y)) ≤ (β : ℝ) * interaction L y := by
    have := Real.add_one_le_exp (-((β : ℝ) * interaction L y))
    linarith
  calc _ ≤ ENNReal.ofReal ((β : ℝ) * interaction L y) := ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

theorem exitT_le (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    exitT L β C w ≤ (β : ℝ≥0∞) * exitR L β C w := by
  unfold exitT exitR
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (one_sub_exp_le L β _) _

theorem exitR_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    exitR L β C w ≤ susceptibility L β := by
  unfold exitR
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ C},
        ENNReal.ofReal (interaction L (x.1 - w)) * susceptibility L β :=
      tsum_le_tsum fun x => mul_le_mul_right
        (by simpa only [volumeMoment_one] using
          offMoment_le_volumeMoment L β C 1 x.1 x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - w)) * susceptibility L β :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ C))
        (fun x => ENNReal.ofReal (interaction L (x - w)) * susceptibility L β)
    _ = _ := by rw [ENNReal.tsum_mul_right, row_sum hL, one_mul]

theorem sum_exitR (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :
    ∑ w ∈ C, exitR L β C w = attachMoment L β C 1 := by
  unfold exitR attachMoment
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun x => ?_
  rw [← Finset.sum_mul, attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]

/-- The exit weight, in terms of `exitT`. -/
noncomputable def exitW (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  (1 + exitT L β C w) / susceptibility L β

theorem exitW_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    exitW L β C w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ)) := by
  have hχt := susceptibility_lt_top hβ
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hχt.ne]
  have h1 : exitT L β C w ≤ ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (chiReal L β) := by
    rw [ENNReal.ofReal_coe_nnreal, ← hχe]
    exact (exitT_le L β C w).trans (mul_le_mul_right (exitR_le hL β C w) _)
  unfold exitW
  calc (1 + exitT L β C w) / susceptibility L β
      ≤ (1 + ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (chiReal L β)) /
          ENNReal.ofReal (chiReal L β) := by
        rw [hχe]
        exact ENNReal.div_le_div_right (add_le_add_right (hχe ▸ h1) _) _
    _ = ENNReal.ofReal ((1 + (β : ℝ) * chiReal L β) / chiReal L β) := by
        rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_add zero_le_one
          (mul_nonneg (NNReal.coe_nonneg _) hc.le), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ENNReal.ofReal_one]
    _ = _ := by
        congr 1
        field_simp

theorem avg_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (C : Finset (Fin 6 → ℤ)) (hC : C.Nonempty) :
    (∑ w ∈ C, exitW L β C w) / C.card ≤
      ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 C) := by
  have hχt := susceptibility_lt_top hβ
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 < flowG L β := flow_pos hL hβ
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hχt.ne]
  have hn : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hSle : attachMoment L β C 1 ≤ (C.card : ℝ≥0∞) * susceptibility L β := by
    rw [← sum_exitR]
    calc ∑ w ∈ C, exitR L β C w ≤ ∑ w ∈ C, susceptibility L β :=
          Finset.sum_le_sum fun w _ => exitR_le hL β C w
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hStop : attachMoment L β C 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hχt.ne) hSle
  set s : ℝ := (attachMoment L β C 1).toReal with hs
  have hse : attachMoment L β C 1 = ENNReal.ofReal s := by
    rw [hs, ENNReal.ofReal_toReal hStop]
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsum : ∑ w ∈ C, exitW L β C w ≤
      ((C.card : ℝ≥0∞) + (β : ℝ≥0∞) * attachMoment L β C 1) / susceptibility L β := by
    unfold exitW
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine add_le_add_right ?_ _
    calc ∑ w ∈ C, exitT L β C w ≤ ∑ w ∈ C, (β : ℝ≥0∞) * exitR L β C w :=
          Finset.sum_le_sum fun w _ => exitT_le L β C w
      _ = _ := by rw [← Finset.mul_sum, sum_exitR]
  have hatt : attachRate L β 1 C = s / (flowG L β * C.card * chiReal L β) := by
    rw [attachRate, volumeMoment_one, chiReal_coe]
  calc (∑ w ∈ C, exitW L β C w) / C.card
      ≤ (((C.card : ℝ≥0∞) + (β : ℝ≥0∞) * attachMoment L β C 1) / susceptibility L β) /
          C.card := ENNReal.div_le_div_right hsum _
    _ = ENNReal.ofReal (((C.card + (β : ℝ) * s) / chiReal L β) / C.card) := by
        rw [hχe, hse, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_div_of_pos hc,
          ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) hs0),
          ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_natCast]
    _ = _ := by
        congr 1
        rw [hatt]
        have hGne := hG.ne'
        have hne := hn.ne'
        have hcne := hc.ne'
        generalize (C.card : ℝ) = n at *
        generalize chiReal L β = c at *
        generalize flowG L β = g at *
        field_simp

end Auxiliary226

theorem last_visit_exit_weight_bounds_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ C : Finset (Fin 6 → ℤ), C.Nonempty →
          (∀ w ∈ C, exitWeight C w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ))) ∧
          (∑ w ∈ C, exitWeight C w) / C.card ≤
            ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 C) := by
  have _ := h_cluster_conditioning_indep
  intro exitWeight C hC
  exact ⟨fun w _ => Auxiliary226.exitW_le hL hβ C w, Auxiliary226.avg_le hL hβ C hC⟩

end Z6

end
