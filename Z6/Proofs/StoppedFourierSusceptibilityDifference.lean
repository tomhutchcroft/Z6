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
import Z6.Foundations.TwoPoint
import Z6.Foundations.FourierMarkNorm
import Z6.Bridge.Sharpness
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux3

/-!
# Pivotal difference of Fourier connection functions at two susceptibilities

The pivotal bound is integrated in the intensity as a comparison of derivatives against `-2 K
χ^(-1/2)`, tested against the finite truncations of the nonnegative difference; Parseval and
Young's inequality give the `ℓ²` size of `J ∗ τ ∗ τ` from the provisional square bound.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

section Helpers

open Set

namespace Auxiliary501

theorem flowTime_zero (L : ℕ) : flowTime L 0 = 0 := by
  simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero]

/-- On the entry history the intensity is positive. -/
theorem pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (h : entryS0 L / 2 ≤ flowTime L b)
    (hb0 : 0 ≤ b) : 0 < b := by
  rcases hb0.eq_or_lt with h0 | h0
  · exfalso
    rw [← h0, flowTime_zero] at h
    have : 1 ≤ entryS0 L := by
      have := one_le_entryR hL
      rw [entryS0]
      nlinarith
    linarith
  · exact h0

theorem a_eq_xi (L : ℕ) (b : ℝ≥0) :
    chiReal L b ^ 3 / corrLength L b ^ 6 = chiReal L b ^ 3 / xiSqReal L b ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, corrLength_sq]

theorem a_eq_inv (L : ℕ) (b : ℝ≥0) :
    chiReal L b ^ 3 / corrLength L b ^ 6 = (flowS L b)⁻¹ ^ 3 := by
  rw [a_eq_xi, flowS, inv_div, div_pow]

theorem summable_hat {c : (Fin 6 → ℤ) → ℝ} (hc : Summable c) (θ : UnitAddTorus (Fin 6)) :
    Summable fun x => (c x : ℂ) • mFourier x θ := by
  refine Summable.of_norm_bounded hc.norm (fun x => ?_)
  rw [norm_smul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ x)

/-- The finite-truncation form of the `ℓ²` bound for the difference of two-point functions. -/
theorem sum_sq_le {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hH : EntryHistory L δ M c₀ K K' T) (Q : ℝ) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hyβ : βy ≤ β)
    (hy0 : 0 < (βy : ℝ)) (hyh : entryS0 L / 2 ≤ flowTime L βy) (hβT : flowTime L β ≤ T)
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    (hQ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → βy ≤ b → b ≤ β →
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q)
    (s : Finset (Fin 6 → ℤ)) :
    ∑ z ∈ s, ((twoPoint L β z).toReal - (twoPoint L βy z).toReal) ^ 2 ≤
      (2 * Real.sqrt Q * Real.sqrt (chiReal L β ^ 3 / xiSqReal L β ^ 3) /
        (flowG L β * Real.sqrt (chiReal L βy))) ^ 2 := by
  classical
  have hx1c : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hbc : ∀ b ∈ Icc (βy : ℝ) β, ENNReal.ofReal b < criticalIntensity L :=
    fun b hb => (ENNReal.ofReal_le_ofReal hb.2).trans_lt hx1c
  have hb0 : ∀ b ∈ Icc (βy : ℝ) β, 0 < b := fun b hb => hy0.trans_le hb.1
  have nn : ∀ b ∈ Icc (βy : ℝ) β, ∃ B : ℝ≥0, (B : ℝ) = b ∧ βy ≤ B ∧ B ≤ β := by
    intro b hb
    refine ⟨b.toNNReal, Real.coe_toNNReal _ (hb0 b hb).le, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hb0 b hb).le]; exact hb.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hb0 b hb).le]; exact hb.2
  have hGpos : ∀ b ∈ Icc (βy : ℝ) β, 0 < flowG L b := by
    intro b hb
    obtain ⟨B, rfl, -, -⟩ := nn b hb
    have := hbc _ hb
    rw [ENNReal.ofReal_coe_nnreal] at this
    exact (hin B this).1
  obtain ⟨hGa, hSa⟩ := antitone_G_S hL hH hy0 hx1c hyh hβT hGpos
  have hxβ : (βy : ℝ) ≤ β := NNReal.coe_le_coe.2 hyβ
  have hβmem : (β : ℝ) ∈ Icc (βy : ℝ) β := ⟨hxβ, le_rfl⟩
  have hymem : (βy : ℝ) ∈ Icc (βy : ℝ) β := ⟨le_rfl, hxβ⟩
  -- the coefficient `a = χ³/ξ⁶ = S⁻³` is nondecreasing
  have ha_eq : ∀ b ∈ Icc (βy : ℝ) β, chiReal L b ^ 3 / xiSqReal L b ^ 3 = (flowS L b)⁻¹ ^ 3 := by
    intro b hb
    rw [flowS, inv_div, div_pow]
  have ha_mono : ∀ b ∈ Icc (βy : ℝ) β,
      chiReal L b ^ 3 / xiSqReal L b ^ 3 ≤ chiReal L β ^ 3 / xiSqReal L β ^ 3 := by
    intro b hb
    rw [ha_eq b hb, ha_eq _ hβmem]
    have hSb := flowS_pos hL (hb0 b hb) (hbc b hb)
    have hSβ := flowS_pos hL (hb0 _ hβmem) (hbc _ hβmem)
    exact pow_le_pow_left₀ (inv_nonneg.2 hSb.le)
      (inv_anti₀ hSβ (hSa hb hβmem hb.2)) 3
  have ha1nn : 0 ≤ chiReal L β ^ 3 / xiSqReal L β ^ 3 := by
    rw [ha_eq _ hβmem]
    exact pow_nonneg (inv_nonneg.2 (flowS_pos hL (hb0 _ hβmem) (hbc _ hβmem)).le) 3
  have hG1 : 0 < flowG L β := hGpos _ hβmem
  have hQ0 : 0 ≤ Q := by
    obtain ⟨-, h2⟩ := hQ β hβ hyβ le_rfl
    exact le_trans (integral_nonneg fun k => by positivity) h2
  have hg0 : ∀ z, 0 ≤ (twoPoint L β z).toReal - (twoPoint L βy z).toReal := fun z =>
    sub_nonneg.2 (ENNReal.toReal_mono (twoPoint_ne_top L β z)
      (Auxiliary519.twoPoint_mono_intensity L hyβ z))
  set g : (Fin 6 → ℤ) → ℝ := fun z => (twoPoint L β z).toReal - (twoPoint L βy z).toReal
    with hg_def
  have hN2nn : 0 ≤ ∑ z ∈ s, g z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set N := Real.sqrt (∑ z ∈ s, g z ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNsq : N ^ 2 = ∑ z ∈ s, g z ^ 2 := Real.sq_sqrt hN2nn
  set a1 := chiReal L β ^ 3 / xiSqReal L β ^ 3 with ha1
  set Kc := N * Real.sqrt Q * Real.sqrt a1 / flowG L β with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let Φ : ℝ → ℝ := fun c => ∑ z ∈ s, g z * (twoPoint L c.toNNReal z).toReal
  let Θ : ℝ → ℝ := fun c => -2 * Kc * (Real.sqrt (chiReal L c))⁻¹
  have key : ∀ b ∈ Icc (βy : ℝ) β, DifferentiableAt ℝ Φ b ∧ DifferentiableAt ℝ Θ b ∧
      deriv Φ b ≤ deriv Θ b := by
    intro b hb
    have hbb := hb
    obtain ⟨B, rfl, hB1, hB2⟩ := nn b hb
    have hbc' := hbc _ hb
    have hBc : (B : ℝ≥0∞) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal] at hbc'
    obtain ⟨hG, hχd, hz⟩ := hin B hBc
    have hb0' : 0 < (B : ℝ) := hb0 _ hb
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 (B : ℝ) := Ici_mem_nhds hb0'
    have hτ : ∀ z, HasDerivAt (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
        (derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) (B : ℝ)) B := by
      intro z
      have := ((hz z).1.differentiableAt hnhds).hasDerivAt
      rwa [← derivWithin_of_mem_nhds hnhds] at this
    have hΦd : HasDerivAt Φ (∑ z ∈ s, g z * derivWithin
        (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) (B : ℝ)) B :=
      HasDerivAt.fun_sum fun z _ => (hτ z).const_mul (g z)
    have hΘd : HasDerivAt Θ (-2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2)) B :=
      (hasDerivAt_inv_sqrt_chi hb0' hbc' hχd).const_mul (-2 * Kc)
    refine ⟨hΦd.differentiableAt, hΘd.differentiableAt, ?_⟩
    rw [hΦd.deriv, hΘd.deriv]
    have hint := hQ B hBc hB1 hB2
    have hχ := chiReal_pos hbc'
    have hSB := flowS_pos hL hb0' hbc'
    have hxi : 0 < xiSqReal L B := by
      have := mul_pos hSB hχ
      rwa [flowS, div_mul_cancel₀ _ hχ.ne'] at this
    have hξ : 0 < corrLength L B := Real.sqrt_pos.2 hxi
    have hξ6 : corrLength L B ^ 6 = xiSqReal L B ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, corrLength_sq]
    have hz' := fun z => (hz z).2
    simp only [Real.toNNReal_coe] at hz'
    have step1 : ∑ z ∈ s, g z * derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
        (Ici 0) (B : ℝ) ≤ ∑ z ∈ s, g z * ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz' z) (hg0 z)
    have step2 := Real.sum_mul_le_sqrt_mul_sqrt s g
      (fun z => (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z)
    have step3 := B_sum_sq_le L hL hBc hξ hint.1 hint.2 s
    have haB : chiReal L B ^ 4 * Q / corrLength L B ^ 6 ≤
        Q * a1 * chiReal L B := by
      have h1 := ha_mono _ hbb
      rw [hξ6]
      calc chiReal L B ^ 4 * Q / xiSqReal L B ^ 3
          = Q * (chiReal L B ^ 3 / xiSqReal L B ^ 3) * chiReal L B := by ring
        _ ≤ Q * a1 * chiReal L B := by gcongr
    have step4 : Real.sqrt (∑ z ∈ s, ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z) ^ 2) ≤
        Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B) := by
      rw [← Real.sqrt_mul hQ0, ← Real.sqrt_mul (mul_nonneg hQ0 ha1nn)]
      exact Real.sqrt_le_sqrt (step3.trans haB)
    have hGB : flowG L β ≤ flowG L B := hGa hb hβmem hb.2
    have hsq := (Real.sqrt_pos.2 hχ)
    have step5 : N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B)) ≤
        -2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2) := by
      have e : -2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2) =
          (N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B))) *
            (flowG L B / flowG L β) := by
        rw [hKc]
        field_simp
      rw [e]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [le_div_iff₀ hG1]
      linarith
    calc _ ≤ _ := step1
      _ ≤ _ := step2
      _ ≤ N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B)) := by
        rw [← hN]
        exact mul_le_mul_of_nonneg_left step4 hN0
      _ ≤ _ := step5
  have hode := ode_compare hxβ (fun b hb => (key b hb).1) (fun b hb => (key b hb).2.1)
    fun b hb => (key b hb).2.2
  have hΦβ : Φ β - Φ βy = ∑ z ∈ s, g z ^ 2 := by
    simp only [Φ, Real.toNNReal_coe, ← Finset.sum_sub_distrib, hg_def]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hχy := chiReal_pos (show ENNReal.ofReal (βy : ℝ) < criticalIntensity L from
    (ENNReal.ofReal_le_ofReal hxβ).trans_lt hx1c)
  have hΘ : Θ β - Θ βy ≤ 2 * Kc * (Real.sqrt (chiReal L βy))⁻¹ := by
    simp only [Θ]
    have : 0 ≤ 2 * Kc * (Real.sqrt (chiReal L β))⁻¹ := by positivity
    linarith
  set Bd := 2 * Real.sqrt Q * Real.sqrt a1 / (flowG L β * Real.sqrt (chiReal L βy)) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hmain : N ^ 2 ≤ N * Bd := by
    have : 2 * Kc * (Real.sqrt (chiReal L βy))⁻¹ = N * Bd := by
      rw [hKc, hBd]
      field_simp
    rw [hNsq, ← hΦβ, ← this]
    exact hode.trans hΘ
  have hNB : N ≤ Bd := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h]; exact hBd0
    · nlinarith
  calc ∑ z ∈ s, g z ^ 2 = N ^ 2 := hNsq.symm
    _ ≤ Bd ^ 2 := pow_le_pow_left₀ hN0 hNB 2

end Auxiliary501

end Helpers

set_option linter.unusedVariables false in
/-- The unscaled L² norm is for Haar probability on the unit torus. -/
theorem stopped_fourier_susceptibility_difference_of_inputs
    (h_entry_pivotal_pointwise_inequalities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let J := interaction L
    let χ := chiReal L β
    let G := flowG L β
    let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
    let μ := normalizedTwoPoint L β
    0 < G ∧
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
    (∀ z, let f := fun b => τ b z
      let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
      Summable (fun w => τ β w * τ β (z - w)) ∧
      Summable (fun w => μ w * μ (z - w)) ∧
      Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
      Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
      derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
      sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
      timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
    (∀ a r : ℕ, 1 ≤ r → ∀ z,
      let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
      derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
        ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (Q : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
      (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q) →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
    let f (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := (chiReal L b : ℂ) * phiHat L b k
    let a (b : ℝ≥0) := chiReal L b ^ 3 / corrLength L b ^ 6
    a βy ≤ a β ∧ eLpNorm (fun k => f β k - f βy k) 2 volume ≤
      ENNReal.ofReal (C * Real.sqrt (a β) / (flowG L β * Real.sqrt (chiReal L βy)))   := by
  classical
  refine ⟨2 * Real.sqrt Q + 1, by positivity, 1, ?_⟩
  intro L hL T hH β hβ hs0 hβT hQ βy hyβ hyh f a
  have hL1 : 1 ≤ L := hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hy0 : 0 < (βy : ℝ) := Auxiliary501.pos_of_entry hL1 hyh (NNReal.coe_nonneg βy)
  have hxβ : (βy : ℝ) ≤ β := NNReal.coe_le_coe.2 hyβ
  have hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
          (Set.Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Set.Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z := by
    intro b hb
    obtain ⟨hG, hχd, -, -, hz, -⟩ := h_entry_pivotal_pointwise_inequalities L hL1 b hb
    exact ⟨hG, hχd, fun z => ⟨(hz z).1, (hz z).2.2.2.2.2.2.1⟩⟩
  have hQ' : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → βy ≤ b → b ≤ β →
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q := by
    intro b hb h1 h2
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    exact hQ b hb (hyh.trans (Auxiliary501.flowTime_mono (NNReal.coe_le_coe.2 h1) hb'))
      (Auxiliary501.flowTime_mono (NNReal.coe_le_coe.2 h2) hβ')
  have hGpos : ∀ b ∈ Set.Icc (βy : ℝ) β, 0 < flowG L b := by
    intro b hb
    lift b to ℝ≥0 using (hy0.trans_le hb.1).le
    have hbc : (b : ℝ≥0∞) < criticalIntensity L := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
    exact (hin b hbc).1
  have hSa := (Auxiliary501.antitone_G_S hL1 hH hy0 hβ' hyh hβT hGpos).2
  have ha_eq : ∀ b : ℝ≥0, a b = (flowS L b)⁻¹ ^ 3 := fun b => Auxiliary501.a_eq_inv L b
  have hβyc' : ENNReal.ofReal (βy : ℝ) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hxβ).trans_lt hβ'
  constructor
  · rw [ha_eq, ha_eq]
    have hSy := flowS_pos hL1 hy0 hβyc'
    have hSβ := flowS_pos hL1 (hy0.trans_le hxβ) hβ'
    have hle : flowS L β ≤ flowS L βy := hSa ⟨le_rfl, hxβ⟩ ⟨hxβ, le_rfl⟩ hxβ
    exact pow_le_pow_left₀ (inv_nonneg.2 hSy.le) (inv_anti₀ hSβ hle) 3
  · have hβyc : (βy : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hyβ) hβ
    obtain ⟨-, hτsβ, -⟩ := Auxiliary501.tau_facts L hβ
    obtain ⟨-, hτsy, -⟩ := Auxiliary501.tau_facts L hβyc
    set D : (Fin 6 → ℤ) → ℝ := fun x => (twoPoint L β x).toReal - (twoPoint L βy x).toReal
      with hD
    have hDs : Summable D := hτsβ.sub hτsy
    have hF : ∀ θ : UnitAddTorus (Fin 6), f β θ - f βy θ =
        ∑' x, (D x : ℂ) • mFourier x θ := by
      intro θ
      show (chiReal L β : ℂ) * phiHat L β θ - (chiReal L βy : ℂ) * phiHat L βy θ = _
      rw [Auxiliary501.f_eq_tsum L hβ, Auxiliary501.f_eq_tsum L hβyc, ← Summable.tsum_sub
        (Auxiliary501.summable_hat hτsβ θ) (Auxiliary501.summable_hat hτsy θ)]
      refine tsum_congr fun x => ?_
      simp only [hD, Complex.ofReal_sub, sub_smul]
    have hcont : Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, (D x : ℂ) • mFourier x θ :=
      Auxiliary214.continuous_hat (fun x => (D x : ℂ)) (by simpa only [Complex.norm_real] using hDs.norm)
    have hF' : (fun k => f β k - f βy k) =
        fun θ : UnitAddTorus (Fin 6) => ∑' x, (D x : ℂ) • mFourier x θ := funext hF
    rw [hF', eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hcont.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← Auxiliary501.parseval_real hDs]
    have hGβ : 0 < flowG L β := hGpos β ⟨hxβ, le_rfl⟩
    have hχy := chiReal_pos hβyc'
    set Bd := 2 * Real.sqrt Q * Real.sqrt (chiReal L β ^ 3 / xiSqReal L β ^ 3) /
      (flowG L β * Real.sqrt (chiReal L βy)) with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hsum : ∑' x, ENNReal.ofReal (D x ^ 2) ≤ ENNReal.ofReal (Bd ^ 2) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal
        (Auxiliary501.sum_sq_le hL1 hH Q hβ hyβ hy0 hyh hβT hin hQ' s)
    have haβ : a β = chiReal L β ^ 3 / xiSqReal L β ^ 3 := Auxiliary501.a_eq_xi L β
    rw [haβ]
    calc (∑' x, ENNReal.ofReal (D x ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (Bd ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = ENNReal.ofReal Bd := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hBd0]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hBd]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := Real.sqrt_nonneg (chiReal L β ^ 3 / xiSqReal L β ^ 3)
        nlinarith [Real.sqrt_nonneg Q]

end Z6
