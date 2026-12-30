module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8

import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-! # Provisional bounds at the attained subcritical start -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary606

private theorem realization {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t := by
  have hi := (Auxiliary2967.chi_bijection_from_mean hL
    (fun _ hb => (attachment_normalization hL hb).2.2.2.1)).2.2
  obtain ⟨b, hb, he⟩ := hi.symm ▸ (show t ∈ Ici 0 from ht)
  exact ⟨b.toNNReal, hb.2, by rwa [Real.coe_toNNReal b hb.1]⟩

end Auxiliary606

theorem entry_provisional_bounds_start_strictly_of_inputs
    (h_entry_calibrated_scalar_slopes :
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
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4)
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
      ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
      ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
      ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
      ∃ Cform Cmom : ℕ → ℝ,
      ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 ∧
        EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
        EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let lam := flowLambda L β
        let j := entryJ L
        let χ := chiReal L β
        let ζ := zetaReal L β
        let ξ := corrLength L β
        0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
        c * j ≤ lam ∧ lam ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
        |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (δ M : ℝ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1e-5) (hM : 2 ≤ M) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
      (∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = entryS0 L) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        let lam := flowLambda L β
        0 < lam ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| < δ ∧
        |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
        flowB L β < M := by
  obtain ⟨C, hC, hs⟩ := h_entry_calibrated_scalar_slopes
  obtain ⟨L1, hL1, hS⟩ := hs δ hδ
  obtain ⟨Cb, c, Ce, Cabs, hCb, hc, hCe, hCa, hR⟩ :=
    h_entry_strict_variance_bounded_moments_and_quantitative_profiles
  obtain ⟨Cp, Cm, hCp, hCm, Cf, Cmo, hE⟩ := hR 0 0 0 le_rfl
  obtain ⟨L2, hL2, hE2⟩ := hE (1 / 2) (by norm_num)
  -- the strict bundle at an attained start
  have key : ∀ L : ℕ, max L1 L2 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      flowTime L β = entryS0 L →
      let lam := flowLambda L β
      0 < lam ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| < δ ∧
        |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
        flowB L β < M := by
    intro L hL β hβ ft
    have s0nn : 0 ≤ entryS0 L := by simp only [entryS0]; positivity
    have A := hS L (le_trans (le_max_left _ _) hL) β hβ (by rw [ft]; linarith) ft.le
    have B := (hE2 L (le_trans (le_max_right _ _) hL)).2.2.2.2.2.2 β hβ
      (by rw [ft]; linarith) ft.le
    obtain ⟨h1, -, -, -, h5, -, -, -, -, -, h11⟩ := A
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -, -⟩ := B
    simp only at h1 h5 h11 h8 h9 ⊢
    have a1 := abs_nonneg (gRate L β / flowLambda L β + 3)
    have a2 := abs_nonneg (vRate L β / flowLambda L β + 6)
    have a3 := abs_nonneg (uRate L β / flowLambda L β + 1 / 2)
    have a4 := abs_nonneg (timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2)
    have hδ4 : δ / 4 < δ := by linarith
    refine ⟨h1, h5, by linarith, by linarith, by linarith, ?_, ?_⟩
    · refine lt_of_le_of_lt h8 ?_
      exact (ENNReal.ofReal_lt_ofReal_iff h1).2 (by linarith)
    · have := (abs_le.1 h9).2
      linarith
  refine ⟨max (max L1 L2) 1, le_max_right _ _, fun L hL => ?_⟩
  have hL' : max L1 L2 ≤ L := le_trans (le_max_left _ _) hL
  have hL1' : 1 ≤ L := le_trans (le_max_right _ _) hL
  have s0nn : 0 ≤ entryS0 L := by simp only [entryS0]; positivity
  refine ⟨⟨hδ, hδmax, hM, ?_⟩, Auxiliary606.realization hL1' s0nn, key L hL'⟩
  intro β hβ0 hβc hs1 hs2
  have hb : (β.toNNReal : ℝ≥0∞) < criticalIntensity L := hβc
  have ft : flowTime L β.toNNReal = flowTime L β := by rw [Real.coe_toNNReal β hβ0]
  have hfl : flowTime L β = entryS0 L := le_antisymm hs2 hs1
  have K := key L hL' β.toNNReal hb (by rw [ft]; exact hfl)
  rw [Real.coe_toNNReal β hβ0] at K
  obtain ⟨-, -, k3, k4, k5, k6, k7⟩ := K
  exact ⟨k3.le, k4.le, k5.le, k6.le, k7.le⟩

end Z6

end
