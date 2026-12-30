module

public import Mathlib
public import Z6.Foundations.EntryParameters

/-!
# Large lattice scale

The entry parameters are eventually small or large, as needed by the stopped marked-energy
barrier.
-/

public section

open Filter Set Topology

namespace Z6
namespace StoppedMarkedEnergyBarrierAuxAlt

/-- For `L` large: `1 ≤ L`, `Cb ≤ R` and `c₀⁻¹ j ≤ X`. -/
theorem aux26_large (Cb X c₀ : ℝ) (hX : 0 < X) :
    ∃ L₅ : ℕ, ∀ L : ℕ, L₅ ≤ L → 1 ≤ L ∧ Cb ≤ entryR L ∧ c₀⁻¹ * entryJ L ≤ X := by
  have hcount : Tendsto rangeCount atTop atTop :=
    tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
      (two_mul_le_rangeCount L)) tendsto_id
  have hj : Tendsto entryJ atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hcount).inv_tendsto_atTop
  have hj' : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa using hj.const_mul c₀⁻¹
  have h1 := hj'.eventually (ge_mem_nhds hX)
  have h2 := tendsto_log_rangeCount.eventually_ge_atTop Cb
  have h3 : ∀ᶠ L : ℕ in atTop, 1 ≤ L := eventually_ge_atTop 1
  obtain ⟨L₅, hL₅⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨L₅, fun L hL => ?_⟩
  obtain ⟨a, b, c⟩ := hL₅ L hL
  refine ⟨c, ?_, a⟩
  rw [entryR_eq]
  have : 0 ≤ Real.log (rangeCount L) :=
    Real.log_nonneg (by exact_mod_cast (rangeCount_pos c))
  linarith

end StoppedMarkedEnergyBarrierAuxAlt
end Z6
