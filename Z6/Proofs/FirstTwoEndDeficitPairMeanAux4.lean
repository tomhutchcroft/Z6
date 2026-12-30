module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
public import Z6.Foundations.TwoPoint.Translation
import PercLib.Probability.MassTransport

/-!
# First two-end deficit: mass transport for the per-site bracket (auxiliary)

Mass transport turns the per-site average over the root cluster into the rooted sum.
-/

public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

/-- The mass sent from `x` to `y`: the cluster of `x`, if it is finite and contains `y`, sends
the average of `∑ c f` at `y`. -/
noncomputable def tfun (f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' F : Finset (Fin 6 → ℤ), if cluster ω x = (F : Set (Fin 6 → ℤ)) then
    (if y ∈ F then (F.card : ℝ≥0∞)⁻¹ * ∑ c ∈ F, f ω F y c else 0) else 0

theorem tfun_measurable {f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (hf : ∀ F b c, Measurable fun ω => f ω F b c) (x y : Fin 6 → ℤ) :
    Measurable fun ω => tfun f ω x y := by
  refine Measurable.tsum fun F => ?_
  refine Measurable.ite (measurableSet_cluster_eq x _) ?_ measurable_const
  by_cases hy : y ∈ F
  · simp only [hy, ite_true]
    exact measurable_const.mul (Finset.measurable_sum _ fun c _ => hf F y c)
  · simp [hy]

theorem tfun_shift {f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (hcov : ∀ ω F b c z, f (shiftConfig z ω) (F.image (· + z)) (b + z) (c + z) = f ω F b c)
    (ω : Bond → Bool) (z x y : Fin 6 → ℤ) :
    tfun f (shiftConfig z ω) (x + z) (y + z) = tfun f ω x y := by
  unfold tfun
  have hinj : Function.Injective (fun w : Fin 6 → ℤ => w + z) := add_left_injective z
  let e : Finset (Fin 6 → ℤ) ≃ Finset (Fin 6 → ℤ) := Equiv.finsetCongr (Equiv.addRight z)
  have he : ∀ F, e F = F.image (· + z) := fun F => by
    simp [e, Equiv.finsetCongr, Finset.map_eq_image]
  rw [← e.tsum_eq]
  refine tsum_congr fun F => ?_
  rw [he, cluster_shiftConfig]
  have h1 : ((· + z) '' cluster ω x = ((F.image (· + z) : Finset _) : Set (Fin 6 → ℤ))) ↔
      cluster ω x = (F : Set (Fin 6 → ℤ)) := by
    rw [Finset.coe_image]
    exact hinj.image_injective.eq_iff
  have h2 : y + z ∈ F.image (· + z) ↔ y ∈ F := by
    constructor
    · intro h
      obtain ⟨w, hw, hwy⟩ := Finset.mem_image.mp h
      exact add_right_cancel hwy ▸ hw
    · exact fun h => Finset.mem_image_of_mem _ h
  by_cases hc : cluster ω x = (F : Set (Fin 6 → ℤ))
  · have h3 : (fun w : Fin 6 → ℤ => w + z) '' (F : Set (Fin 6 → ℤ)) =
        ((F.image (· + z) : Finset _) : Set (Fin 6 → ℤ)) := by rw [Finset.coe_image]
    simp only [hc, h3, ite_true, h2, Finset.card_image_of_injective _ hinj]
    by_cases hy : y ∈ F
    · simp only [hy, ite_true]
      rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      congr 1
      exact Finset.sum_congr rfl fun c _ => hcov ω F y c z
    · simp [hy]
  · have hc' := mt h1.1 hc
    simp only [hc, hc', ite_false]

theorem tfun_zero_row {f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (ω : Bond → Bool) (y : Fin 6 → ℤ) (K0 : Finset (Fin 6 → ℤ)) (hK : cluster ω 0 = (K0 : Set _)) :
    tfun f ω 0 y = if y ∈ K0 then (K0.card : ℝ≥0∞)⁻¹ * ∑ c ∈ K0, f ω K0 y c else 0 := by
  unfold tfun
  rw [tsum_eq_single K0]
  · simp [hK]
  · intro F hF
    have : ¬ cluster ω 0 = (F : Set (Fin 6 → ℤ)) := by
      rw [hK]; exact fun h => hF (Finset.coe_injective h.symm)
    simp [this]

theorem tfun_zero_col {f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (ω : Bond → Bool) (x : Fin 6 → ℤ) (K0 : Finset (Fin 6 → ℤ)) (hK : cluster ω 0 = (K0 : Set _)) :
    tfun f ω x 0 = if x ∈ K0 then (K0.card : ℝ≥0∞)⁻¹ * ∑ c ∈ K0, f ω K0 0 c else 0 := by
  unfold tfun
  by_cases hx : x ∈ K0
  · have hx' : x ∈ cluster ω 0 := by rw [hK]; exact_mod_cast hx
    have hcl : cluster ω x = cluster ω 0 := cluster_eq_of_mem hx'
    have h0 : (0 : Fin 6 → ℤ) ∈ K0 := by
      have := mem_cluster_self ω 0
      rw [hK] at this
      exact_mod_cast this
    rw [tsum_eq_single K0]
    · simp [hcl, hK, hx, h0]
    · intro F hF
      have : ¬ cluster ω x = (F : Set (Fin 6 → ℤ)) := by
        rw [hcl, hK]; exact fun h => hF (Finset.coe_injective h.symm)
      simp [this]
  · simp only [hx, ite_false]
    refine tsum_eq_zero_iff.mpr fun F => ?_
    by_cases hc : cluster ω x = (F : Set (Fin 6 → ℤ))
    · by_cases h0 : (0 : Fin 6 → ℤ) ∈ F
      · exfalso
        have h1 : (0 : Fin 6 → ℤ) ∈ cluster ω x := by rw [hc]; exact_mod_cast h0
        have h2 : x ∈ cluster ω 0 := (mem_cluster_comm ω x 0).1 h1
        rw [hK] at h2
        exact hx (by exact_mod_cast h2)
      · simp [h0]
    · simp [hc]

theorem transport (L : ℕ) (β : ℝ≥0)
    {f : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (hmeas : ∀ F b c, Measurable fun ω => f ω F b c)
    (hcov : ∀ ω F b c z, f (shiftConfig z ω) (F.image (· + z)) (b + z) (c + z) = f ω F b c) :
    ∫⁻ ω, finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, f ω F b c) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β =
      ∫⁻ ω, finLift (fun F => ∑ c ∈ F, f ω F 0 c) (cluster ω 0) ∂percolationMeasure L β := by
  have h := PercLib.Probability.lintegral_mass_transport_add (fun z ω => shiftConfig z ω)
    (fun z => measurePreserving_shiftConfig L β z) (tfun f) (fun x y => tfun_measurable hmeas x y)
    (fun ω z x y => by
      simp only [add_comm z]
      exact tfun_shift hcov ω z x y)
  have hout : ∀ ω, ∑' y, tfun f ω 0 y =
      finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, f ω F b c) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞) := by
    intro ω
    by_cases hK : (cluster ω 0).Finite
    · obtain ⟨K0, hK0⟩ := hK.exists_finset_coe
      have hK0' : cluster ω 0 = (K0 : Set _) := hK0.symm
      simp only [tfun_zero_row ω _ K0 hK0']
      rw [tsum_eq_sum (s := K0) (fun y hy => by simp [hy])]
      rw [hK0', finLift_coe, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv, mul_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [hy]
    · have h0 : ∀ y, tfun f ω 0 y = 0 := fun y => by
        unfold tfun
        refine tsum_eq_zero_iff.mpr fun F => ?_
        by_cases hc : cluster ω 0 = (F : Set (Fin 6 → ℤ))
        · exact absurd (hc ▸ F.finite_toSet) hK
        · simp [hc]
      simp only [h0, tsum_zero]
      have : ¬ (cluster ω 0).Finite := hK
      simp [finLift, this]
  have hin : ∀ ω, ∑' x, tfun f ω x 0 =
      finLift (fun F => ∑ c ∈ F, f ω F 0 c) (cluster ω 0) := by
    intro ω
    by_cases hK : (cluster ω 0).Finite
    · obtain ⟨K0, hK0⟩ := hK.exists_finset_coe
      have hK0' : cluster ω 0 = (K0 : Set _) := hK0.symm
      simp only [tfun_zero_col ω _ K0 hK0']
      rw [tsum_eq_sum (s := K0) (fun y hy => by simp [hy])]
      rw [hK0', finLift_coe]
      have hne : (K0.card : ℝ≥0∞) ≠ 0 := by
        have : K0.Nonempty := ⟨0, by
          have := mem_cluster_self ω 0
          rw [hK0'] at this
          exact_mod_cast this⟩
        exact_mod_cast this.card_pos.ne'
      simp only [Finset.sum_ite_mem, Finset.inter_self,
        Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_mul]
    · have h0 : ∀ x, tfun f ω x 0 = 0 := fun x => by
        unfold tfun
        refine tsum_eq_zero_iff.mpr fun F => ?_
        by_cases hc : cluster ω x = (F : Set (Fin 6 → ℤ))
        · by_cases h0 : (0 : Fin 6 → ℤ) ∈ F
          · exfalso
            have h1 : (0 : Fin 6 → ℤ) ∈ cluster ω x := by rw [hc]; exact_mod_cast h0
            have h2 := cluster_eq_of_mem ((mem_cluster_comm ω x 0).1 h1)
            exact hK (by rw [← h2, hc]; exact F.finite_toSet)
          · simp [h0]
        · simp [hc]
      simp only [h0, tsum_zero]
      simp [finLift, hK]
  simp only [hout, hin] at h
  exact h

end Auxiliary533
end Z6

end
