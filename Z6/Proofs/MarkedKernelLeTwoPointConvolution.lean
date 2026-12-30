module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
public import Z6.Foundations.TreeGraphBounds
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting

/-! # The volume-marked kernel is bounded by the two-step kernel -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary217

theorem encard_eq_tsum (ω : Bond → Bool) :
    ((cluster ω 0).encard : ℝ≥0∞) =
      ∑' z, {ω' : Bond → Bool | z ∈ cluster ω' 0}.indicator 1 ω := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun x => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

theorem marked_le (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    volumeMarkedTwoPoint L β x ≤
      susceptibility L β * ∑' w, twoPoint L β w * twoPoint L β (w - x) := by
  classical
  have hS : MeasurableSet {ω : Bond → Bool | x ∈ cluster ω 0} := measurableSet_mem_cluster x
  have h1 : volumeMarkedTwoPoint L β x =
      ∑' z, percolationMeasure L β
        {ω | x ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := by
    unfold volumeMarkedTwoPoint
    rw [← lintegral_indicator hS]
    have : ∀ ω, {ω : Bond → Bool | x ∈ cluster ω 0}.indicator
        (fun ω => ((cluster ω 0).encard : ℝ≥0∞)) ω =
        ∑' z, {ω | x ∈ cluster ω 0 ∧ z ∈ cluster ω 0}.indicator 1 ω := by
      intro ω
      by_cases h : x ∈ cluster ω 0
      · simp only [Set.indicator_of_mem (show ω ∈ {ω : Bond → Bool | x ∈ cluster ω 0} from h),
          encard_eq_tsum]
        refine tsum_congr fun z => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, true_and]
      · simp [h]
    simp_rw [this]
    rw [lintegral_tsum]
    · refine tsum_congr fun z => ?_
      rw [lintegral_indicator_one]
      exact (measurableSet_mem_cluster x).inter (measurableSet_mem_cluster z)
    · intro z
      exact (Measurable.indicator measurable_const
        ((measurableSet_mem_cluster x).inter (measurableSet_mem_cluster z))).aemeasurable
  have h3 := (tree_graph_bounds L β ∅).2.1
  have hcl : ∀ ω : Bond → Bool, closeAt ∅ ω = ω := by
    intro ω; funext e; simp [closeAt]
  simp only [hcl] at h3
  calc volumeMarkedTwoPoint L β x
      ≤ ∑' z, ∑' w, twoPoint L β (w - 0) * twoPoint L β (w - x) * twoPoint L β (w - z) := by
        rw [h1]; exact tsum_le_tsum fun z => h3 0 x z
    _ = ∑' w, ∑' z, twoPoint L β w * twoPoint L β (w - x) * twoPoint L β (w - z) := by
        simp only [sub_zero]; exact tsum_comm
    _ = ∑' w, twoPoint L β w * twoPoint L β (w - x) * susceptibility L β := by
        refine tsum_congr fun w => ?_
        rw [ENNReal.tsum_mul_left, ← tsum_twoPoint]
        exact congrArg _ ((Equiv.subLeft w).tsum_eq (fun z => twoPoint L β z))
    _ = _ := by
        rw [ENNReal.tsum_mul_right, mul_comm]

end Auxiliary217

theorem marked_kernel_le_two_point_convolution (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : (Fin 6 → ℤ)) :
    Summable (fun y : (Fin 6 → ℤ) => normalizedTwoPoint L β y * normalizedTwoPoint L β (x - y)) ∧
    markedKernel L β x ≤ (flowV L β)⁻¹ * (∑' y : Fin 6 → ℤ, normalizedTwoPoint L β y * normalizedTwoPoint L β (x - y)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ1 : 1 ≤ chiReal L β := one_le_chiReal hβ'
  have hχpos : 0 < chiReal L β := zero_lt_one.trans_le hχ1
  have hle1 : ∀ y, normalizedTwoPoint L β y ≤ 1 := by
    intro y
    unfold normalizedTwoPoint
    rw [div_le_one hχpos]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β y)).trans
      (by simpa using hχ1)
  constructor
  · refine Summable.of_nonneg_of_le (fun y => mul_nonneg (normalizedTwoPoint_nonneg _ _ _)
      (normalizedTwoPoint_nonneg _ _ _)) (fun y => ?_) (summable_normalizedTwoPoint hβ)
    calc _ ≤ normalizedTwoPoint L β y * 1 :=
          mul_le_mul_of_nonneg_left (hle1 _) (normalizedTwoPoint_nonneg _ _ _)
      _ = _ := mul_one _
  · -- real-valued bookkeeping
    have hT : Summable fun w => (twoPoint L β w).toReal := summable_twoPoint_toReal hβ
    have hχeq : chiReal L β = (susceptibility L β).toReal := chiReal_coe L β
    have hχtop : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
    have hAtop : ∑' w, twoPoint L β w * twoPoint L β (w - x) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hχtop ?_
      rw [← tsum_twoPoint]
      exact tsum_le_tsum fun w => mul_le_of_le_one_right' (twoPoint_le_one L β _)
    have hRtop : susceptibility L β * ∑' w, twoPoint L β w * twoPoint L β (w - x) ≠ ⊤ :=
      ENNReal.mul_ne_top hχtop hAtop
    have hh := ENNReal.toReal_mono hRtop (Auxiliary217.marked_le L β x)
    rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq (fun w =>
      ENNReal.mul_ne_top (twoPoint_ne_top _ _ _) (twoPoint_ne_top _ _ _))] at hh
    simp only [ENNReal.toReal_mul] at hh
    rw [← hχeq] at hh
    set A := ∑' w, (twoPoint L β w).toReal * (twoPoint L β (w - x)).toReal with hA
    have hconv : ∑' y : Fin 6 → ℤ, normalizedTwoPoint L β y * normalizedTwoPoint L β (x - y)
        = A / chiReal L β ^ 2 := by
      rw [hA, ← tsum_div_const]
      refine tsum_congr fun y => ?_
      simp only [normalizedTwoPoint]
      rw [Auxiliary13.twoPoint_sub_comm L β x y]
      field_simp
    have hm2 : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β := by
      rw [volumeMoment_two]; exact volumeSecondMoment_toReal_eq hβ
    have hV := flowV_pos hβ'
    have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
    unfold markedKernel
    rw [hconv, hm2]
    unfold flowV
    have hmul : chiReal L β * zetaReal L β > 0 := mul_pos hχpos hζ
    rw [div_le_iff₀ hmul]
    calc (volumeMarkedTwoPoint L β x).toReal ≤ chiReal L β * A := hh
      _ = _ := by
        field_simp
end Z6
