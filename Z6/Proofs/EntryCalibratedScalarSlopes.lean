module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryCalibratedScalarSlopesAux2

/-!
# Calibrated scalar slopes at the entry

base:entry
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary603

set_option linter.unusedVariables false in
theorem entry_calibrated_scalar_slopes_of_inputs
    (h_entry_calibrated_scalar_forcings :
    ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let G := flowG L β
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      let lam := flowLambda L β
      0 < lam ∧
      |gRate L β + 3 * lam| + |FV + 15 * lam| + |FS + 13 / 2 * lam| ≤ ε * lam)
    (h_v_flow : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0) (_ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
    timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
      (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2) - 3 * gRate L β)
    (h_u_flow : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0) (_ : 0 < β)
    (_ : (β : ℝ≥0∞) < criticalIntensity L),
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
    timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
      (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
        2 * gRate L β)
    (h_lambda_flow : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0) (_ : 0 < β)
    (_ : (β : ℝ≥0∞) < criticalIntensity L),
    DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
    timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β)
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let lam := flowLambda L β
      let eV (b : ℝ) := vRate L b + 6 * flowLambda L b
      let eS (b : ℝ) := uRate L b + flowLambda L b / 2
      let aV := gRate L β + vRate L β / 3
      let aS := gRate L β + uRate L β
      0 < lam ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ eV (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ eS (Set.Ici 0) β ∧
      |aV| + |aS| ≤ C * entryJ L ∧
      |timeDeriv L eV β + (1 + aV) * eV β| +
        |timeDeriv L eS β + (1 + aS) * eS β| ≤ δ * lam / 4 + C * lam ^ 2 ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * lam ∧
      |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4 := by
  obtain ⟨Cb, C₂, c, hCb, hC₂, hc0, Lc, hLc1, hcoarse, -, -, -⟩ := h_entry_coarse_early_regime
  refine ⟨2 * C₂ + 20 * C₂ / c + 1, by positivity, fun δ hδ => ?_⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = δ / 56 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = γ * c := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hQ0 : 0 < Q := by rw [hQdef]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (δ / 20) (Q / (40 * C₂)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ δ / 20 := by rw [hεdef]; exact min_le_left _ _
  have hε2 : 5 * ε * C₂ ≤ Q / 8 := by
    have h : ε ≤ Q / (40 * C₂) := by rw [hεdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨Lf, hLf1, hfor⟩ := h_entry_calibrated_scalar_forcings ε hε0
  have hev : ∀ᶠ L : ℕ in atTop, 3 ≤ entryR L ∧ 8 * Cb ≤ entryR L ∧
      entryJ L ≤ min (1 / (4 * C₂)) (Q / (160 * C₂ ^ 2)) ∧
      Real.exp (-(entryS0 L / 16)) ≤ Q ^ 2 / (98 * C₂ ^ 2) := by
    have h1 := tendsto_entryR.eventually_ge_atTop 3
    have h2 := tendsto_entryR.eventually_ge_atTop (8 * Cb)
    have hη : (0 : ℝ) < min (1 / (4 * C₂)) (Q / (160 * C₂ ^ 2)) :=
      lt_min (by positivity) (by positivity)
    have h3 := (tendsto_entryJ.eventually (gt_mem_nhds hη)).mono fun _ h => h.le
    have hη' : (0 : ℝ) < Q ^ 2 / (98 * C₂ ^ 2) := by positivity
    have h4 := (tendsto_exp_entryS0.eventually (gt_mem_nhds hη')).mono fun _ h => h.le
    filter_upwards [h1, h2, h3, h4] with L a b c d using ⟨a, b, c, d⟩
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨max (max Lc Lf) (max L₁ 1), le_trans (le_refl _) (le_max_of_le_right (le_max_right _ _)),
    fun L hL β hβ h4 h5 => ?_⟩
  have hLc : Lc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLf : Lf ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  obtain ⟨hR3, hR8, hjη, hX⟩ := hL₁ L hLL₁
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have hjA : entryJ L ≤ 1 / (4 * C₂) := hjη.trans (min_le_left _ _)
  have hjB : entryJ L ≤ Q / (160 * C₂ ^ 2) := hjη.trans (min_le_right _ _)
  have hj : C₂ * entryJ L ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hjA
    linarith
  have hj2 : 20 * C₂ ^ 2 * entryJ L ≤ Q / 8 := by
    rw [le_div_iff₀ (by positivity)] at hjB
    nlinarith
  have hX' : 49 * C₂ ^ 2 * Real.exp (-(entryS0 L / 16)) ≤ Q ^ 2 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hX
    nlinarith
  have hsmall := small_aux hj0.le hC₂ hε0.le hε2 hj2 hX' hQdef
  have hS0 : entryS0 L = entryR L ^ 2 := rfl
  have hRpos : 0 < entryR L := by linarith
  have hs8 : 1 ≤ entryS0 L / 8 := by rw [hS0]; nlinarith
  have hlog : Real.log 2 < entryS0 L / 8 := by
    have := Real.log_two_lt_d9
    linarith
  have hCbR : Cb * entryR L ≤ entryS0 L / 8 := by rw [hS0]; nlinarith
  have hwin : ∀ x : ℝ, 1 / 2 ≤ x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L x → flowTime L x ≤ entryS0 L → PF L C₂ c ε x := by
    intro x hx1 hxc h8 hs
    lift x to ℝ≥0 using (by linarith) with x' hx'
    have hxc' : (x' : ℝ≥0∞) < criticalIntensity L := by simpa using hxc
    have hx0 : 0 < x' := by
      have : (0 : ℝ) < x' := by linarith
      exact_mod_cast this
    obtain ⟨-, -, hG, hχ, -, -, -, -, -, -, hlam, hF⟩ := hfor L hLf x' hxc' h8 hs
    obtain ⟨-, -, hdv, hdV⟩ := h_v_flow L hL1 x' hxc'
    obtain ⟨-, -, hdu, hdU⟩ := h_u_flow L hL1 x' hx0 hxc'
    obtain ⟨hdl, htdl⟩ := h_lambda_flow L hL1 x' hx0 hxc'
    obtain ⟨-, -, -, hdt, -, -, -, hlo, hhi, hS, -⟩ :=
      (hcoarse L hLc).2.2.2 x' hxc' (hCbR.trans h8) hs
    have hres := residual_bound hlam hdV hdU htdl hF
    have e1 : timeDeriv L (fun b => vRate L b + 6 * flowLambda L b) x' =
        timeDeriv L (vRate L) x' + 6 * timeDeriv L (flowLambda L) x' :=
      timeDeriv_add_mul hdv hdl 6
    have e2 : timeDeriv L (fun b => uRate L b + flowLambda L b / 2) x' =
        timeDeriv L (uRate L) x' + (1 / 2) * timeDeriv L (flowLambda L) x' := by
      have : (fun b => uRate L b + flowLambda L b / 2) =
          fun b => uRate L b + (1 / 2) * flowLambda L b := by funext b; ring
      rw [this]; exact timeDeriv_add_mul hdu hdl (1 / 2)
    refine ⟨hG, hχ, hlam, hdt, hdl, hdv, hdu, htdl, ?_, ?_, hlo, hhi, hS⟩
    · rw [e1, e2]; exact hres
    · exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))).trans hF
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs0 : 0 ≤ entryS0 L := by linarith
  obtain ⟨hhalf, hV, hS⟩ := assemble hL1 hC₂ hc0 hε0.le hj hsmall hγ0.le hlog hwin hβ' h4 h5
  exact conclusion hC₂ hc0 hδ hε1 hγdef (hwin β hhalf hβ' (by linarith) h5) hV hS

end Z6
