module

public import Mathlib

/-! # A one-sided derivative of a series in the intensity -/

public section

open Filter Set
open scoped Topology

namespace Z6
namespace Auxiliary527

theorem hasDerivWithinAt_tsum_Ici {ι : Type*} {g g' : ι → ℝ → ℝ} {u : ι → ℝ} {b₀ b₁ : ℝ}
    (h0 : 0 ≤ b₀) (h01 : b₀ < b₁)
    (hg : ∀ i, ∀ c ∈ Icc 0 b₁, HasDerivWithinAt (g i) (g' i c) (Ici 0) c)
    (hu : Summable u) (hb : ∀ i, ∀ c ∈ Icc 0 b₁, ‖g' i c‖ ≤ u i)
    (hs : Summable fun i => g i b₀) :
    HasDerivWithinAt (fun c => ∑' i, g i c) (∑' i, g' i b₀) (Ici 0) b₀ := by
  have hb₀ : b₀ ∈ Icc 0 b₁ := ⟨h0, h01.le⟩
  have hmvt : ∀ i, ∀ c ∈ Icc 0 b₁, ‖g i c - g i b₀‖ ≤ u i * ‖c - b₀‖ := fun i c hc =>
    (convex_Icc 0 b₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg i x hx).mono Icc_subset_Ici_self) (fun x hx => hb i x hx) hb₀ hc
  have hsc : ∀ c ∈ Icc 0 b₁, Summable fun i => g i c := by
    intro c hc
    have h1 : Summable fun i => ‖g i c - g i b₀‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hmvt i c hc)
        (hu.mul_right _)
    have h2 : Summable fun i => g i c - g i b₀ := h1.of_norm
    simpa using h2.add hs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ c in 𝓝[Ici 0 \ {b₀}] b₀, c ∈ Icc 0 b₁ := by
    have : Icc 0 b₁ ∈ 𝓝[Ici 0] b₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Iio b₁, isOpen_Iio, h01, fun x hx => ⟨hx.2, hx.1.le⟩⟩
    exact nhdsWithin_mono b₀ sdiff_subset this
  have hslope : ∀ c ∈ Icc 0 b₁, slope (fun c => ∑' i, g i c) b₀ c =
      ∑' i, slope (g i) b₀ c := by
    intro c hc
    simp only [slope_def_field, ← Summable.tsum_sub (hsc c hc) hs, ← tsum_div_const]
  refine (tendsto_tsum_of_dominated_convergence (f := fun c i => slope (g i) b₀ c) (bound := u) hu ?_ ?_).congr' ?_
  · intro i
    exact hasDerivWithinAt_iff_tendsto_slope.1 (hg i b₀ hb₀)
  · filter_upwards [hev, self_mem_nhdsWithin] with c hc hc'
    intro i
    have hne : c - b₀ ≠ 0 := sub_ne_zero.2 hc'.2
    rw [slope_def_field, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.2 hne)]
    exact hmvt i c hc
  · filter_upwards [hev] with c hc
    exact (hslope c hc).symm

end Auxiliary527
end Z6
