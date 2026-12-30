module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables

/-!
# Monotonicity of `G` and `S` on the entry history

On the whole entry history the provisional slopes give `g < 0` and `u ≤ 0`, so `G` and `S` are
nonincreasing in the intensity on intervals inside the history.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary501

/-- A function with nonpositive one-sided derivative and differentiable at positive points of
`[x, y]` is antitone there. -/
theorem antitoneOn_of_rate {F : ℝ → ℝ} {x y : ℝ} (hx : 0 < x)
    (hd : ∀ b ∈ Icc x y, DifferentiableAt ℝ F b)
    (hn : ∀ b ∈ Icc x y, derivWithin F (Ici 0) b ≤ 0) : AntitoneOn F (Icc x y) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · exact fun b hb => (hd b hb).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Icc] at hb
    exact (hd b ⟨hb.1.le, hb.2.le⟩).differentiableWithinAt
  · intro b hb
    rw [interior_Icc] at hb
    have hb0 : 0 < b := hx.trans hb.1
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hb0)]
    exact hn b ⟨hb.1.le, hb.2.le⟩

/-- The sign of the `S` slope and the differentiability of `log S`. -/
theorem logS_rate {L : ℕ} {β δ : ℝ} (hL : 1 ≤ L)
    (hβ0 : 0 < β) (hβ : ENNReal.ofReal β < criticalIntensity L) (hδ : δ ≤ 1e-5)
    (hV : |vRate L β / flowLambda L β + 6| ≤ δ)
    (hΛ : |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| ≤ δ) :
    DifferentiableAt ℝ (fun x => Real.log (flowS L x)) β ∧ uRate L β ≤ 0 := by
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL hβ0 hβ
  obtain ⟨_, hvUpper⟩ := abs_le.mp hV
  obtain ⟨hSlopeLower, hSlopeUpper⟩ := abs_le.mp hΛ
  have hvNeg : vRate L β < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hd).mp
      (show vRate L β / d < 0 by linarith)
  have hSlopeNeg : timeDeriv L (flowLambda L) β < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos hd)).mp
      (show timeDeriv L (flowLambda L) β / d ^ 2 < 0 by linarith)
  have hIci := Ici_mem_nhds hβ0
  have diff (f : ℝ → ℝ) (hf : timeDeriv L f β ≠ 0) : DifferentiableAt ℝ f β := by
    apply differentiableAt_of_deriv_ne_zero
    intro h
    exact hf (by rw [timeDeriv, derivWithin_of_mem_nhds hIci, h, zero_div])
  have hLogEq : (fun x : ℝ => Real.log (flowS L x)) =ᶠ[𝓝 β]
      (fun x => (Real.log continuumC4 + 2 * Real.log (flowV L x) -
        Real.log (flowLambda L x)) / 3) := by
    filter_upwards [lt_mem_nhds hβ0,
      (ENNReal.continuous_ofReal.tendsto β).eventually (gt_mem_nhds hβ)] with x hx0 hx
    have hC : continuumC4 ≠ 0 := by unfold continuumC4; positivity
    have hVx := (flowV_pos hx).ne'
    have hSx := (flowS_pos hL hx0 hx).ne'
    rw [flowLambda, Real.log_mul hC (div_ne_zero (pow_ne_zero _ hVx) (pow_ne_zero _ hSx)),
      Real.log_div (pow_ne_zero _ hVx) (pow_ne_zero _ hSx), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hVD := (diff _ hvNeg.ne).hasDerivAt
  have hΛD := (diff _ hSlopeNeg.ne).hasDerivAt.log hd.ne'
  have hD := (((hVD.const_mul 2).const_add (Real.log continuumC4)).sub hΛD).div_const 3
  have hSD := hD.congr_of_eventuallyEq hLogEq
  refine ⟨hSD.differentiableAt, ?_⟩
  have hRate : uRate L β = (2 * vRate L β - timeDeriv L (flowLambda L) β / d) / 3 := by
    simp only [uRate, vRate, timeDeriv, derivWithin_of_mem_nhds hIci, hSD.deriv]
    ring
  have hRatio : uRate L β / d =
      (2 * (vRate L β / d) - timeDeriv L (flowLambda L) β / d ^ 2) / 3 := by
    rw [hRate]
    field_simp [hd.ne']
  simpa only [zero_mul] using (div_le_iff₀ hd).mp (show uRate L β / d ≤ 0 by
    linarith only [hRatio, hvUpper, hSlopeLower, hδ])

/-- The sign of the `G` slope and the differentiability of `log G`, when `G > 0`. -/
theorem logG_rate {L : ℕ} {β δ : ℝ} (hL : 1 ≤ L)
    (hβ0 : 0 < β) (hβ : ENNReal.ofReal β < criticalIntensity L) (hδ : δ ≤ 1e-5)
    (hG : 0 < flowG L β) (hg : |gRate L β / flowLambda L β + 3| ≤ δ) :
    DifferentiableAt ℝ (fun x => Real.log (flowG L x)) β ∧
      derivWithin (fun x => Real.log (flowG L x)) (Ici 0) β ≤ 0 := by
  have hd : 0 < flowLambda L β := flowLambda_pos hL hβ0 hβ
  have hχ := chiReal_pos hβ
  obtain ⟨-, hgU⟩ := abs_le.mp hg
  have hgneg : gRate L β < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hd).mp
      (show gRate L β / flowLambda L β < 0 by linarith)
  have hGχ : 0 < flowG L β * chiReal L β := mul_pos hG hχ
  have hder : derivWithin (fun x => Real.log (flowG L x)) (Ici 0) β < 0 := by
    have := timeDeriv_eq (L := L) (fun x => Real.log (flowG L x)) hβ0.le hβ
    have h2 : gRate L β = derivWithin (fun x => Real.log (flowG L x)) (Ici 0) β /
        (flowG L β * chiReal L β) := this
    rw [h2, div_neg_iff] at hgneg
    rcases hgneg with h | h
    · exact absurd h.2 (not_lt.2 hGχ.le)
    · exact h.1
  exact ⟨(differentiableWithinAt_of_derivWithin_ne_zero hder.ne).differentiableAt
    (Ici_mem_nhds hβ0), hder.le⟩

theorem chiReal_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : chiReal L a ≤ chiReal L b :=
  ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

theorem flowTime_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hab).trans_lt hb))
    (chiReal_mono hab hb)

/-- On an interval inside the entry history, `G` and `S` are nonincreasing in the intensity. -/
theorem antitone_G_S {L : ℕ} {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ} (hL : 1 ≤ L)
    (hH : EntryHistory L δ M c₀ K K' T) {x y : ℝ} (hx : 0 < x)
    (hyc : ENNReal.ofReal y < criticalIntensity L) (hx1 : entryS0 L / 2 ≤ flowTime L x)
    (hy2 : flowTime L y ≤ T) (hG : ∀ b ∈ Icc x y, 0 < flowG L b) :
    AntitoneOn (flowG L) (Icc x y) ∧ AntitoneOn (flowS L) (Icc x y) := by
  obtain ⟨-, hδ, -, hpb⟩ := hH.1
  have hbc (b : ℝ) (hb : b ∈ Icc x y) : ENNReal.ofReal b < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb.2).trans_lt hyc
  have hb0 (b : ℝ) (hb : b ∈ Icc x y) : 0 < b := hx.trans_le hb.1
  have hpbb (b : ℝ) (hb : b ∈ Icc x y) := hpb b (hb0 b hb).le (hbc b hb)
    (hx1.trans (flowTime_mono hb.1 (hbc b hb))) ((flowTime_mono hb.2 hyc).trans hy2)
  have hGa : AntitoneOn (fun b => Real.log (flowG L b)) (Icc x y) :=
    antitoneOn_of_rate hx
      (fun b hb => (logG_rate hL (hb0 b hb) (hbc b hb) hδ (hG b hb) (hpbb b hb).1).1)
      (fun b hb => (logG_rate hL (hb0 b hb) (hbc b hb) hδ (hG b hb) (hpbb b hb).1).2)
  have hSa : AntitoneOn (fun b => Real.log (flowS L b)) (Icc x y) := by
    refine antitoneOn_of_rate hx
      (fun b hb => (logS_rate hL (hb0 b hb) (hbc b hb) hδ (hpbb b hb).2.1
        (hpbb b hb).2.2.1).1) (fun b hb => ?_)
    obtain ⟨hd, hu⟩ := logS_rate hL (hb0 b hb) (hbc b hb) hδ (hpbb b hb).2.1
      (hpbb b hb).2.2.1
    have h1 : uRate L b = derivWithin (fun x => Real.log (flowS L x)) (Ici 0) b /
        (flowG L b * chiReal L b) := timeDeriv_eq _ (hb0 b hb).le (hbc b hb)
    have hGχ : 0 < flowG L b * chiReal L b := mul_pos (hG b hb) (chiReal_pos (hbc b hb))
    rw [h1] at hu
    exact (div_nonpos_iff.1 hu).elim (fun h => absurd h.2 (not_le.2 hGχ))
      (fun h => h.1)
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · exact (Real.log_le_log_iff (hG b hb) (hG a ha)).1 (hGa ha hb hab)
  · exact (Real.log_le_log_iff (flowS_pos hL (hb0 b hb) (hbc b hb))
      (flowS_pos hL (hb0 a ha) (hbc a ha))).1 (hSa ha hb hab)

end Auxiliary501
end Z6
