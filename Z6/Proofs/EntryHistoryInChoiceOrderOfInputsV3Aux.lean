module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-! Monotonicity of the early rows in the radius, the threshold and the finite orders, the
three-fifths threshold read off the rows on the early window, and monotonicity of the fixed rank
item in the rank bound. -/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2481

/-- The early rows stay valid for a larger radius and threshold and for smaller finite orders. -/
theorem rows_mono {ε ς τ W P wide : ℝ} {h r N h' r' : ℕ}
    {radius a radius' a' cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv : ℝ} {L : ℕ}
    (H : EntryEarlyRows ε ς τ W P wide h r N radius a cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit
      Cenv L)
    (hr : radius ≤ radius') (ha : a ≤ a') (hh : h' ≤ h) (hrr : r' ≤ r) :
    EntryEarlyRows ε ς τ W P wide h' r' N radius' a' cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit
      Cenv L := by
  intro β hb h1 h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := H β hb h1 h2
  refine ⟨c1, c2, c3, c4, c5, c6, fun θ => ⟨fun hw hφ => (c7 θ).1 (hr.trans hw)
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans hφ), (c7 θ).2⟩, c8, c9, c10,
    fun h'' hh'' r'' hr'' => c11 h'' ⟨hh''.1, hh''.2.trans hh⟩ r'' ⟨hr''.1, hr''.2.trans hrr⟩⟩

/-- The three-fifths threshold from the θ-clause of the early rows, once `j ≤ c` and
`c j ≤ λ` on the early window. -/
theorem threeFifths_of_rows {ε ς τ W P wide : ℝ} {h r N : ℕ}
    {radius a radius' a' cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv c : ℝ} {L : ℕ}
    (H : EntryEarlyRows ε ς τ W P wide h r N radius a cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit
      Cenv L)
    (hτ : 0 < τ) (hrad : 0 < radius) (ha0 : 0 < a) (hr : radius ≤ radius') (ha : a ≤ a')
    (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1) (hjc : entryJ L ≤ c)
    (hlam : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β) :
    EntryThreeFifthsThreshold τ radius' a' L := by
  refine ⟨hτ, hrad.trans_le hr, ha0.trans_le ha, fun β hb h1 h2 θ hw hφ => ?_⟩
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := H β hb h1 h2
  have hl := hlam β hb h1 h2
  have hsq : entryJ L ^ 2 ≤ flowLambda L β := by
    rw [sq]; exact (mul_le_mul_of_nonneg_right hjc hj.le).trans hl
  have hpow : entryJ L ^ 2 ≤ (entryJ L ^ 2) ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hmono : (entryJ L ^ 2) ^ (3 / 5 : ℝ) ≤ flowLambda L β ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hsq (by norm_num)
  refine (c7 θ).1 (hr.trans hw) ?_
  calc a * entryJ L ^ 2 ≤ a' * entryJ L ^ 2 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ a' * flowLambda L β ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left (hpow.trans hmono) (ha0.le.trans ha)
    _ ≤ _ := hφ

/-- The fixed rank item is monotone in the rank bound. -/
theorem fixedRank_mono {Cboundary ν γ c C : ℝ} {order rankMax rankMax' : ℕ} {L : ℕ}
    (H : EntryFixedRank Cboundary rankMax' ν γ c order C L) (hle : rankMax ≤ rankMax') :
    EntryFixedRank Cboundary rankMax ν γ c order C L := by
  obtain ⟨h1, h2, h3, h4, H⟩ := H
  refine ⟨h1, h2, h3, h4, fun β hb ht hs => ?_⟩
  obtain ⟨T, Cy, Lo⟩ := H β hb ht hs
  exact ⟨fun k _ hk hk' => T k hk (hk'.trans hle),
    ⟨Cy.1, fun r _ hr hr' => Cy.2 r hr (hr'.trans hle)⟩, fun n _ hn => Lo n (hn.trans hle)⟩

/-- Provisional bounds on the half window from the slope sum, the variance bound and the
closeness of the coupling on the quarter window. -/
theorem provisional_of_window {L : ℕ} {δ M Bbar e : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-5)
    (hM : 2 ≤ M) (hBM : Bbar ≤ M) (he : e ≤ 1) (heB : e ≤ Bbar - 1) (hS : 0 ≤ entryS0 L)
    (H : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      0 < flowLambda L β ∧
      |gRate L β / flowLambda L β + 3| + |vRate L β / flowLambda L β + 6| +
        |uRate L β / flowLambda L β + 1 / 2| +
        |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| ≤ δ / 4 ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (e * flowLambda L β) ∧
      |flowB L β - 1| ≤ e) :
    ProvisionalBounds L δ M (entryS0 L / 2) (entryS0 L) := by
  refine ⟨hδ, hδ₁, hM, fun β hβ0 hβc h1 h2 => ?_⟩
  lift β to ℝ≥0 using hβ0
  rw [ENNReal.ofReal_coe_nnreal] at hβc
  simp only [Real.toNNReal_coe]
  obtain ⟨hlam, hs, heta, hB⟩ := H β hβc (by linarith only [h1, hS]) h2
  have a1 := abs_nonneg (gRate L β / flowLambda L β + 3)
  have a2 := abs_nonneg (vRate L β / flowLambda L β + 6)
  have a3 := abs_nonneg (uRate L β / flowLambda L β + 1 / 2)
  have a4 := abs_nonneg (timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2)
  refine ⟨by linarith only [hs, a1, a2, a3, a4], by linarith only [hs, a1, a2, a3, a4],
    by linarith only [hs, a1, a2, a3, a4],
    heta.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hlam.le he)), ?_⟩
  linarith only [(abs_le.mp hB).2, heB, hBM]

end Auxiliary2481
end Z6

end
