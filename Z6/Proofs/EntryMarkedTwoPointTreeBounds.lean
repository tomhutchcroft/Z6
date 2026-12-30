module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Foundations.TwoPoint
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.MarkedKernelLeTwoPointConvolution

/-! # Tree bounds for the marked two-point functions -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary473

/-- Additive convolution in `ℝ≥0∞` as an unrestricted sum. -/
theorem conv_eq (f g : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem tsum_sub_left (L : ℕ) (β : ℝ≥0) (c : Fin 6 → ℤ) :
    ∑' y, twoPoint L β (c - y) = susceptibility L β := by
  rw [← tsum_twoPoint]
  exact (Equiv.subLeft c).tsum_eq (fun z => twoPoint L β z)

theorem tsum_sub_right (L : ℕ) (β : ℝ≥0) (c : Fin 6 → ℤ) :
    ∑' y, twoPoint L β (y - c) = susceptibility L β := by
  rw [← tsum_twoPoint]
  exact (Equiv.subRight c).tsum_eq (fun z => twoPoint L β z)

theorem tau2_eq (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) :
    (twoPoint L β ⋆ᵣ₊ twoPoint L β) z = ∑' a, twoPoint L β a * twoPoint L β (a - z) := by
  rw [conv_eq]
  exact tsum_congr fun a => by rw [Auxiliary13.twoPoint_sub_comm L β z a]

theorem tsum_four {X : Type*} (F : X → X → X → X → ℝ≥0∞) :
    ∑' y1, ∑' y2, ∑' a, ∑' b, F y1 y2 a b = ∑' a, ∑' b, ∑' y1, ∑' y2, F y1 y2 a b := by
  calc ∑' y1, ∑' y2, ∑' a, ∑' b, F y1 y2 a b
      = ∑' y1, ∑' a, ∑' y2, ∑' b, F y1 y2 a b :=
        tsum_congr fun y1 => tsum_comm
    _ = ∑' a, ∑' y1, ∑' y2, ∑' b, F y1 y2 a b := tsum_comm
    _ = ∑' a, ∑' y1, ∑' b, ∑' y2, F y1 y2 a b :=
        tsum_congr fun a => tsum_congr fun y1 => tsum_comm
    _ = _ := tsum_congr fun a => tsum_comm

theorem h2_eq (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) :
    volumeSquaredMarkedTwoPoint L β z = ∑' y1, ∑' y2, percolationMeasure L β
      {ω | y1 ∈ cluster ω 0 ∧ y2 ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := by
  classical
  have hS : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω 0} := measurableSet_mem_cluster z
  have hT : ∀ y1 y2, MeasurableSet
      {ω : Bond → Bool | y1 ∈ cluster ω 0 ∧ y2 ∈ cluster ω 0 ∧ z ∈ cluster ω 0} :=
    fun y1 y2 => (measurableSet_mem_cluster y1).inter
      ((measurableSet_mem_cluster y2).inter (measurableSet_mem_cluster z))
  have hc : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) =
      ∑' y, {ω' : Bond → Bool | y ∈ cluster ω' 0}.indicator 1 ω := fun ω =>
    Auxiliary217.encard_eq_tsum ω
  unfold volumeSquaredMarkedTwoPoint
  rw [← lintegral_indicator hS]
  have key : ∀ ω, {ω : Bond → Bool | z ∈ cluster ω 0}.indicator
      (fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2) ω =
      ∑' y1, ∑' y2, {ω : Bond → Bool | y1 ∈ cluster ω 0 ∧ y2 ∈ cluster ω 0 ∧
        z ∈ cluster ω 0}.indicator 1 ω := by
    intro ω
    by_cases h : z ∈ cluster ω 0
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Bond → Bool | z ∈ cluster ω 0} from h), sq,
        hc ω, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun y1 => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y2 => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h, and_true]
      split_ifs <;> simp_all
    · simp [h]
  simp_rw [key]
  have hm : ∀ y1 y2, Measurable ({ω : Bond → Bool | y1 ∈ cluster ω 0 ∧ y2 ∈ cluster ω 0 ∧
        z ∈ cluster ω 0}.indicator (1 : (Bond → Bool) → ℝ≥0∞)) :=
    fun y1 y2 => Measurable.indicator measurable_const (hT y1 y2)
  rw [lintegral_tsum fun y1 => (Measurable.tsum fun y2 => hm y1 y2).aemeasurable]
  refine tsum_congr fun y1 => ?_
  rw [lintegral_tsum fun y2 => (hm y1 y2).aemeasurable]
  refine tsum_congr fun y2 => ?_
  rw [lintegral_indicator_one (hT y1 y2)]

theorem tree_sum (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) :
    ∑' a, ∑' b, twoPoint L β a * susceptibility L β * twoPoint L β (b - a) *
        susceptibility L β * twoPoint L β (b - z) =
      susceptibility L β ^ 2 *
        (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) z := by
  rw [DiscreteConvolution.addRingConvolution_comm, conv_eq]
  simp only [conv_eq (twoPoint L β) (twoPoint L β)]
  rw [← ENNReal.tsum_mul_left, tsum_comm]
  refine tsum_congr fun b => ?_
  rw [Auxiliary13.twoPoint_sub_comm L β z b, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => by ring

end Auxiliary473

/-- The two powers of τ use counting convolution. -/
theorem entry_marked_two_point_tree_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let χ := susceptibility L β
    ∀ z, volumeMarkedTwoPoint L β z ≤ χ * τ2 z ∧
      volumeSquaredMarkedTwoPoint L β z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * (τ ⋆ᵣ₊ τ2) z := by
  have _ := hβ
  intro τ τ2 χ z
  refine ⟨?_, ?_⟩
  · have h := Auxiliary217.marked_le L β z
    show _ ≤ susceptibility L β * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z
    rw [Auxiliary473.tau2_eq]
    exact h
  · show _ ≤ susceptibility L β ^ 3 * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z +
      2 * susceptibility L β ^ 2 *
        (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) z
    rw [Auxiliary473.h2_eq]
    have hcl : ∀ ω : Bond → Bool, closeAt ∅ ω = ω := by
      intro ω; funext e; simp [closeAt]
    have h4 := (tree_graph_bounds L β ∅).2.2
    simp only [hcl] at h4
    have hb : ∀ y1 y2, percolationMeasure L β
        {ω | y1 ∈ cluster ω 0 ∧ y2 ∈ cluster ω 0 ∧ z ∈ cluster ω 0} ≤
        ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
          (twoPoint L β a * twoPoint L β (a - z) * twoPoint L β (b - a) *
              twoPoint L β (b - y1) * twoPoint L β (b - y2) +
            twoPoint L β a * twoPoint L β (a - y2) * twoPoint L β (b - a) *
              twoPoint L β (b - y1) * twoPoint L β (b - z) +
            twoPoint L β a * twoPoint L β (a - y1) * twoPoint L β (b - a) *
              twoPoint L β (b - y2) * twoPoint L β (b - z)) := by
      intro y1 y2
      simpa only [sub_zero] using h4 0 y1 y2 z
    refine (tsum_le_tsum fun y1 => tsum_le_tsum fun y2 => hb y1 y2).trans ?_
    rw [Auxiliary473.tsum_four]
    simp only [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      Auxiliary473.tsum_sub_left, Auxiliary473.tsum_sub_right]
    rw [Auxiliary473.tree_sum, ← Auxiliary473.tau2_eq]
    exact le_of_eq (by ring)
