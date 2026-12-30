module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Bridge.Sharpness
import Z6.Foundations.FlowVariables

/-!
# Stopped scalar ratios

The coupling identity and the provisional slope bounds give the scalar estimates.
The mean value theorem transfers the slope signs to comparisons along the intensity interval.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem intensity_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

private theorem stopped_flowTime_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hab).trans_lt hb))
    (ENNReal.toReal_mono (susceptibility_lt_top hb).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hab)))

private theorem scalar_rate_estimates {δ coupling g v u slope : ℝ}
    (hδ : δ ≤ 1e-5) (hCoupling : 0 < coupling)
    (hg : |g / coupling + 3| ≤ δ) (hv : |v / coupling + 6| ≤ δ)
    (hSlope : |slope / coupling ^ 2 + 21 / 2| ≤ δ)
    (hEq : slope = (2 * v - 3 * u) * coupling) :
    |u / coupling + 1 / 2| ≤ δ ∧ |g| + |v| + |u| ≤ 10 * coupling ∧
      g < 0 ∧ v < 0 ∧ u < 0 ∧ slope < 0 := by
  have hEq' : slope / coupling ^ 2 = 2 * (v / coupling) - 3 * (u / coupling) := by
    rw [hEq]
    field_simp
  obtain ⟨hg₁, hg₂⟩ := abs_le.mp hg
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hSlope
  have hu : |u / coupling + 1 / 2| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith only [hEq', hv₁, hv₂, hs₁, hs₂]
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hgn : g < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hCoupling).mp (by linarith only [hg₂, hδ] :
      g / coupling < 0)
  have hvn : v < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hCoupling).mp (by linarith only [hv₂, hδ] :
      v / coupling < 0)
  have hun : u < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hCoupling).mp (by linarith only [hu₂, hδ] :
      u / coupling < 0)
  have hsn : slope < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ (pow_pos hCoupling 2)).mp
      (by linarith only [hs₂, hδ] : slope / coupling ^ 2 < 0)
  refine ⟨hu, (div_le_iff₀ hCoupling).mp ?_, hgn, hvn, hun, hsn⟩
  simp only [add_div, abs_of_neg hgn, abs_of_neg hvn, abs_of_neg hun, neg_div]
  linarith only [hg₁, hv₁, hu₁, hδ]

private theorem stopped_antitone {L : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a)
    (hClock : ∀ x ∈ Icc a b, 0 < derivWithin (flowTime L) (Ici 0) x)
    (hSlope : ∀ x ∈ Icc a b, timeDeriv L f x < 0) :
    AntitoneOn f (Icc a b) := by
  have hDeriv (x : ℝ) (hx : x ∈ Icc a b) : deriv f x < 0 := by
    have h := (div_lt_iff₀ (hClock x hx)).mp (hSlope x hx)
    rwa [zero_mul, derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_le hx.1))] at h
  -- A strictly negative derivative also supplies differentiability at the endpoints.
  have hDiff (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ f x :=
    differentiableAt_of_deriv_ne_zero (hDeriv x hx).ne
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hDiff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hDiff x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => (hDeriv x (interior_subset hx)).le)

set_option linter.unusedVariables false in
theorem stopped_scalar_ratios_of_inputs
    (h_lambda_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) := by
  refine ⟨1, ?_⟩
  intro L hL T history βt hβt ht₀ htT
  obtain ⟨_, hδ, _, hPB⟩ := history.1
  have hhalf : entryS0 L / 2 ≤ entryS0 L := by
    linarith only [show 0 ≤ entryS0 L from sq_nonneg _]
  have hRates (x : ℝ) (hx₀ : 0 ≤ x) (hx : ENNReal.ofReal x < criticalIntensity L)
      (hxs : entryS0 L ≤ flowTime L x) (hxT : flowTime L x ≤ T) :
      |uRate L x / flowLambda L x + 1 / 2| ≤ δ ∧
      |gRate L x| + |vRate L x| + |uRate L x| ≤ 10 * flowLambda L x ∧
      gRate L x < 0 ∧ vRate L x < 0 ∧ uRate L x < 0 ∧ timeDeriv L (flowLambda L) x < 0 := by
    have hxpos := intensity_pos_of_entry hL hx₀ hxs
    let β : ℝ≥0 := ⟨x, hx₀⟩
    have hβ : (β : ℝ≥0∞) < criticalIntensity L := by
      rwa [← ENNReal.ofReal_coe_nnreal]
    obtain ⟨hg, hv, hs, _, _⟩ := hPB x hx₀ hx (hhalf.trans hxs) hxT
    exact scalar_rate_estimates hδ (flowLambda_pos hL hxpos hx) hg hv hs
      (h_lambda_flow L hL β hxpos hβ).2
  have ht : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hut, hsum, _⟩ := hRates βt βt.coe_nonneg ht ht₀ htT
  refine ⟨hut, hsum, ?_⟩
  intro βs hst hs₀
  let I := Icc (βs : ℝ) (βt : ℝ)
  have hsPos : 0 < (βs : ℝ) := intensity_pos_of_entry hL βs.coe_nonneg hs₀
  have hPos (x : ℝ) (hx : x ∈ I) : 0 < x := hsPos.trans_le hx.1
  have hSub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht
  have hSlopes (x : ℝ) (hx : x ∈ I) :
      gRate L x < 0 ∧ vRate L x < 0 ∧ uRate L x < 0 ∧ timeDeriv L (flowLambda L) x < 0 :=
    (hRates x (hPos x hx).le (hSub x hx)
      (hs₀.trans (stopped_flowTime_mono hx.1 (hSub x hx)))
      ((stopped_flowTime_mono hx.2 ht).trans htT)).2.2
  -- A zero value of G would make the time derivative quotient defining g vanish.
  have hG (x : ℝ) (hx : x ∈ I) : 0 < flowG L x := by
    refine lt_of_le_of_ne (flowG_nonneg (hSub x hx)) ?_
    intro hz
    have hg := (hSlopes x hx).1
    rw [gRate, timeDeriv_eq _ (hPos x hx).le (hSub x hx), ← hz, zero_mul, div_zero] at hg
    exact (lt_irrefl 0) hg
  have hClock (x : ℝ) (hx : x ∈ I) : 0 < derivWithin (flowTime L) (Ici 0) x := by
    rw [derivWithin_flowTime (hPos x hx).le (hSub x hx)]
    exact mul_pos (hG x hx) (chiReal_pos (hSub x hx))
  have hsMem : (βs : ℝ) ∈ I := ⟨le_rfl, hst⟩
  have htMem : (βt : ℝ) ∈ I := ⟨hst, le_rfl⟩
  have hLog {f : ℝ → ℝ} (hf : ∀ x ∈ I, 0 < f x)
      (hf' : ∀ x ∈ I, timeDeriv L (fun y => Real.log (f y)) x < 0) :
      f βt ≤ f βs :=
    (Real.log_le_log_iff (hf βt htMem) (hf βs hsMem)).mp
      (stopped_antitone hsPos hClock hf' hsMem htMem hst)
  exact ⟨hLog hG (fun x hx => (hSlopes x hx).1),
    hLog (fun x hx => flowV_pos (hSub x hx)) (fun x hx => (hSlopes x hx).2.1),
    hLog (fun x hx => flowS_pos hL (hPos x hx) (hSub x hx))
      (fun x hx => (hSlopes x hx).2.2.1),
    stopped_antitone hsPos hClock (fun x hx => (hSlopes x hx).2.2.2) hsMem htMem hst⟩

end Z6

end
