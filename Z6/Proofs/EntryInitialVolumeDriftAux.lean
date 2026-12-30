module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint
import Z6.Foundations.Rerooting
import Z6.Proofs.EntryPairEnergyTreeBound

/-!
# Entry initial volume drift: the energy first moment

The root-cluster average of the unnormalized pair energy is bounded by the three-point tree bound:
`𝔼 ∑_(x,y ∈ K₀) b(y - x) ≤ χ (b ⋆ (τ ⋆ τ))(0)`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary520

/-- `(b ⋆ (τ ⋆ τ))(0) = ∑_u τ(u) ∑_y b(y) τ(u - y)`. -/
theorem contracted_zero (L : ℕ) (β : ℝ≥0) (b : (Fin 6 → ℤ) → ℝ≥0∞) :
    contractedPairKernel L β b 0 =
      ∑' u, twoPoint L β u * ∑' y, b y * twoPoint L β (u - y) := by
  unfold contractedPairKernel
  rw [Auxiliary467.conv_eq]
  have h1 : ∀ y, b y * (twoPoint L β ⋆ᵣ₊ twoPoint L β) (0 - y) =
      ∑' u, b y * twoPoint L β (u - y) * twoPoint L β (0 - u) := by
    intro y
    rw [Auxiliary467.conv_eq, ← ENNReal.tsum_mul_left]
    refine Eq.trans (tsum_congr fun a => ?_)
      ((Equiv.subRight y).symm.tsum_eq fun u => b y * twoPoint L β (u - y) * twoPoint L β (0 - u))
    simp only [Equiv.subRight_symm_apply]
    rw [show a + y - y = a by abel, show 0 - (a + y) = 0 - y - a by abel, mul_assoc]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  rw [zero_sub, twoPoint_neg, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  ring

theorem pair_sum_eq (L : ℕ) (β : ℝ≥0) (b : (Fin 6 → ℤ) → ℝ≥0∞) (w : Fin 6 → ℤ) :
    ∑' x, ∑' y, b (y - x) * twoPoint L β (w - x) * twoPoint L β (w - y) =
      ∑' u, twoPoint L β u * ∑' y, b y * twoPoint L β (u - y) := by
  rw [← (Equiv.subLeft w).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Equiv.subLeft_apply]
  rw [← (Equiv.addLeft (w - u)).tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addLeft]
  rw [show w - u + y - (w - u) = y by abel, show w - (w - u) = u by abel,
    show w - (w - u + y) = u - y by abel]
  ring

theorem closeAt_empty' (ω : Bond → Bool) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

open Classical in
/-- The pair energy sum of a set, as a double sum over membership. -/
noncomputable def pairSet (b : (Fin 6 → ℤ) → ℝ≥0∞) (K : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' x, ∑' y, if x ∈ K ∧ y ∈ K then b (y - x) else 0

theorem pairSet_coe (b : (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) :
    pairSet b (A : Set (Fin 6 → ℤ)) = pairEnergySum b A := by
  classical
  unfold pairSet pairEnergySum
  have h1 : ∀ x, ∑' y, (if x ∈ (A : Set (Fin 6 → ℤ)) ∧ y ∈ (A : Set (Fin 6 → ℤ)) then b (y - x)
      else 0) = if x ∈ A then ∑ y ∈ A, b (y - x) else 0 := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, ite_true]
      rw [tsum_eq_sum (s := A)]
      · exact Finset.sum_congr rfl fun y hy => by simp [hx, hy]
      · intro y hy
        simp [hy]
    · simp [hx]
  refine Eq.trans (tsum_congr fun x => ?_ :
    _ = ∑' x, (if x ∈ A then ∑ y ∈ A, b (y - x) else 0)) ?_
  · convert h1 x
  rw [tsum_eq_sum (s := A)]
  · exact Finset.sum_congr rfl fun x hx => by simp [hx]
  · intro x hx
    simp [hx]

theorem measurableSet_pair (x y : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0} :=
  (measurableSet_mem_cluster x).inter (measurableSet_mem_cluster y)

/-- The root-cluster average of the pair energy sum is at most `χ (b ⋆ (τ ⋆ τ))(0)`. -/
theorem energy_first_moment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (b : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} * pairEnergySum b A ≤
      susceptibility L β * contractedPairKernel L β b 0 := by
  classical
  have h0 : ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} * pairEnergySum b A =
      ∫⁻ ω, pairSet b (cluster ω 0) ∂percolationMeasure L β := by
    rw [lintegral_comp_cluster_eq_tsum hβ (pairSet b)]
    exact tsum_congr fun A => by rw [pairSet_coe]
  have hterm : ∀ x y : Fin 6 → ℤ, ∫⁻ ω, (if x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 then b (y - x)
      else 0) ∂percolationMeasure L β =
      b (y - x) * percolationMeasure L β {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0} := by
    intro x y
    have : (fun ω : Bond → Bool => if x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 then b (y - x) else 0) =
        {ω : Bond → Bool | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0}.indicator (fun _ => b (y - x)) := by
      funext ω
      simp [Set.indicator_apply]
    rw [this, lintegral_indicator_const (measurableSet_pair x y)]
  have h1 : ∫⁻ ω, pairSet b (cluster ω 0) ∂percolationMeasure L β =
      ∑' x, ∑' y, b (y - x) * percolationMeasure L β
        {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0} := by
    unfold pairSet
    have hm : ∀ x y : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
        (if x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 then b (y - x) else 0) := by
      intro x y
      have : (fun ω : Bond → Bool => if x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 then b (y - x) else 0) =
          {ω : Bond → Bool | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0}.indicator (fun _ => b (y - x)) := by
        funext ω
        simp [Set.indicator_apply]
      rw [this]
      exact measurable_const.indicator (measurableSet_pair x y)
    rw [lintegral_tsum fun x => (Measurable.tsum (fun y => hm x y)).aemeasurable]
    refine tsum_congr fun x => ?_
    rw [lintegral_tsum fun y => (hm x y).aemeasurable]
    exact tsum_congr fun y => hterm x y
  rw [h0, h1]
  calc ∑' x, ∑' y, b (y - x) * percolationMeasure L β
        {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0}
      ≤ ∑' x, ∑' y, b (y - x) * ∑' w, twoPoint L β (w - 0) * twoPoint L β (w - x) *
          twoPoint L β (w - y) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        refine mul_le_mul_right ?_ _
        have h3 := Auxiliary13.three_point L β ∅ 0 x y
        simpa only [closeAt_empty'] using h3
    _ = ∑' x, ∑' y, ∑' w, twoPoint L β w * (b (y - x) * twoPoint L β (w - x) *
          twoPoint L β (w - y)) := by
        refine tsum_congr fun x => tsum_congr fun y => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => by rw [sub_zero]; ring
    _ = ∑' w, twoPoint L β w * ∑' x, ∑' y, b (y - x) * twoPoint L β (w - x) *
          twoPoint L β (w - y) := by
        have e1 : ∀ x : Fin 6 → ℤ, ∑' y, ∑' w, twoPoint L β w * (b (y - x) * twoPoint L β (w - x) *
            twoPoint L β (w - y)) = ∑' w, ∑' y, twoPoint L β w * (b (y - x) * twoPoint L β (w - x) *
            twoPoint L β (w - y)) := fun x => tsum_comm
        rw [tsum_congr e1, tsum_comm]
        refine tsum_congr fun w => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by rw [← ENNReal.tsum_mul_left]
    _ = susceptibility L β * contractedPairKernel L β b 0 := by
        simp_rw [pair_sum_eq, ENNReal.tsum_mul_right, tsum_twoPoint, contracted_zero]

theorem conv_assoc' (f g k : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    ((f ⋆ᵣ₊ g) ⋆ᵣ₊ k) z = (f ⋆ᵣ₊ (g ⋆ᵣ₊ k)) z := by
  simp_rw [Auxiliary467.conv_eq]
  have e1 : ∀ y, (∑' a, f a * g (y - a)) * k (z - y) = ∑' a, f a * (g (y - a) * k (z - y)) := by
    intro y
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by ring
  simp_rw [e1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addLeft a).tsum_eq]
  refine tsum_congr fun c => ?_
  simp only [Equiv.coe_addLeft]
  rw [show a + c - a = c by abel, show z - (a + c) = z - a - c by abel]

theorem kernel_bound (L : ℕ) (β : ℝ≥0) (J h : (Fin 6 → ℤ) → ℝ≥0∞) (m2 c : ℝ≥0∞)
    (hh : ∀ z, h z ≤ c * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z) :
    contractedPairKernel L β (fun z => 2 * (m2 * (J ⋆ᵣ₊ twoPoint L β) z + c * (J ⋆ᵣ₊ h) z)) 0 ≤
      2 * m2 * (J ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 +
        2 * c * c * (J ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 := by
  set τ := twoPoint L β
  set τ2 := τ ⋆ᵣ₊ τ with hτ2
  have hJh : ∀ y, (J ⋆ᵣ₊ h) y ≤ c * (J ⋆ᵣ₊ τ2) y := by
    intro y
    rw [Auxiliary467.conv_eq, Auxiliary467.conv_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    calc J a * h (y - a) ≤ J a * (c * τ2 (y - a)) := mul_le_mul_right (hh _) _
      _ = c * (J a * τ2 (y - a)) := by ring
  unfold contractedPairKernel
  rw [Auxiliary467.conv_eq]
  calc ∑' y, 2 * (m2 * (J ⋆ᵣ₊ τ) y + c * (J ⋆ᵣ₊ h) y) * (τ ⋆ᵣ₊ τ) (0 - y)
      ≤ ∑' y, (2 * m2 * ((J ⋆ᵣ₊ τ) y * τ2 (0 - y)) +
          2 * c * c * ((J ⋆ᵣ₊ τ2) y * τ2 (0 - y))) := by
        refine tsum_le_tsum fun y => ?_
        have h1 : 2 * (m2 * (J ⋆ᵣ₊ τ) y + c * (J ⋆ᵣ₊ h) y) ≤
            2 * (m2 * (J ⋆ᵣ₊ τ) y + c * (c * (J ⋆ᵣ₊ τ2) y)) := by
          gcongr
          exact hJh y
        calc 2 * (m2 * (J ⋆ᵣ₊ τ) y + c * (J ⋆ᵣ₊ h) y) * (τ ⋆ᵣ₊ τ) (0 - y)
            ≤ 2 * (m2 * (J ⋆ᵣ₊ τ) y + c * (c * (J ⋆ᵣ₊ τ2) y)) * τ2 (0 - y) :=
              mul_le_mul_left h1 _
          _ = _ := by ring
    _ = 2 * m2 * ((J ⋆ᵣ₊ τ) ⋆ᵣ₊ τ2) 0 + 2 * c * c * ((J ⋆ᵣ₊ τ2) ⋆ᵣ₊ τ2) 0 := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Auxiliary467.conv_eq,
          Auxiliary467.conv_eq]
    _ = _ := by rw [conv_assoc', conv_assoc']

end Auxiliary520
end Z6
