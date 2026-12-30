module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness

/-!
# `χ` as a time (`chi_bijection`, conditional on its inputs)
Strict monotonicity from `G > 0` (a positive `derivWithin` forces differentiability), surjectivity
from continuity, `χ(0) = 1` and divergence at `β_c`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary815

theorem chiReal_zero' (L : ℕ) : chiReal L 0 = 1 := by
  have : susceptibility L 0 = 1 := by
    simp [Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  simp [chiReal, this]

end Auxiliary815

theorem chi_bijection_of_inputs
    (h_flowG_flowV_bounds : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowV L β ∧ flowV L β ≤ 1)
    (_h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (_h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
      (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    (h_chi_divergence : ∀ (L : ℕ) (_hL : 1 ≤ L),
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        (criticalIntensity L - β)⁻¹ ≤ susceptibility L β) ∧
      susceptibility L (criticalIntensity L).toNNReal = ⊤ ∧
      Tendsto (chiReal L) (𝓝[<] (criticalIntensity L).toReal) atTop)
    {L : ℕ} (hL : 1 ≤ L) :
    let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
    StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0 := by
  intro I
  obtain ⟨-, hdiv2, hdiv3⟩ := h_chi_divergence L hL
  have hne : criticalIntensity L ≠ ⊤ := by
    intro h
    rw [h] at hdiv2
    simp [Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero] at hdiv2
  have hc0 : 0 < (criticalIntensity L).toReal := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (criticalIntensity L).toReal) with h | h
    · exfalso
      have h0 : (criticalIntensity L).toNNReal = 0 := by
        rw [← NNReal.coe_eq_zero, ENNReal.coe_toNNReal_eq_toReal]; exact h.symm
      rw [h0] at hdiv2
      simp [Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero] at hdiv2
    · exact h
  set c := (criticalIntensity L).toReal with hc
  have hIeq : I = Ico 0 c := by
    ext b
    simp only [I, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 hne).1 h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 hne).2 h1⟩
  have hmem : ∀ {b : ℝ}, b ∈ I → 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L := fun h => h
  have hGpos : ∀ {b : ℝ}, b ∈ I → 0 < flowG L b := by
    intro b hb
    obtain ⟨h0, h1⟩ := hmem hb
    have := (h_flowG_flowV_bounds L hL b.toNNReal (by simpa [ENNReal.ofReal] using h1)).1
    rwa [Real.coe_toNNReal _ h0] at this
  have hdpos : ∀ {b : ℝ}, b ∈ I → 0 < derivWithin (chiReal L) (Ici 0) b := by
    intro b hb
    have hg := hGpos hb
    have hχ := chiReal_pos (hmem hb).2
    rw [flowG] at hg
    by_contra hneg
    push Not at hneg
    exact absurd hg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)))
  have hdiff : ∀ {b : ℝ}, b ∈ I → DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b := by
    intro b hb
    by_contra h
    have := hdpos hb
    rw [derivWithin_zero_of_not_differentiableWithinAt h] at this
    exact lt_irrefl _ this
  have hcont : ContinuousOn (chiReal L) I := fun b hb =>
    ((hdiff hb).continuousWithinAt).mono (fun x hx => (hmem hx).1)
  have hmono : StrictMonoOn (chiReal L) I := by
    rw [hIeq] at hcont ⊢
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 c) hcont ?_
    intro x hx
    rw [interior_Ico] at hx
    have hxI : x ∈ I := by rw [hIeq]; exact ⟨hx.1.le, hx.2⟩
    have := hdpos hxI
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)] at this
  have himg : chiReal L '' I = Ici 1 := by
    apply Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      exact one_le_chiReal (hmem hb).2
    · intro y hy
      have h1 : ∀ᶠ b in 𝓝[<] c, y < chiReal L b := hdiv3.eventually_gt_atTop y
      have h2 : Ioo 0 c ∈ 𝓝[<] c := Ioo_mem_nhdsLT hc0
      obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
      have hsub : Icc 0 b ⊆ I := fun x hx => by rw [hIeq]; exact ⟨hx.1, hx.2.trans_lt hb2.2⟩
      have := intermediate_value_Icc hb2.1.le (hcont.mono hsub)
      have h0I : (0 : ℝ) ∈ I := by rw [hIeq]; exact ⟨le_rfl, hc0⟩
      have hy' : y ∈ Icc (chiReal L 0) (chiReal L b) := by
        rw [Auxiliary815.chiReal_zero']; exact ⟨hy, hb1.le⟩
      obtain ⟨x, hx, hxy⟩ := this hy'
      exact ⟨x, hsub hx, hxy⟩
  refine ⟨hmono, himg, ?_⟩
  have : flowTime L '' I = Real.log '' (chiReal L '' I) := by
    rw [image_image]; rfl
  rw [this, himg]
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact Real.log_nonneg hy
  · intro y hy
    exact ⟨Real.exp y, Real.one_le_exp hy, Real.log_exp y⟩

end Z6
