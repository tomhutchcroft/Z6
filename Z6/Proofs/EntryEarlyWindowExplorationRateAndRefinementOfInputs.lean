module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux
import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux2
import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux3
import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux4
import Z6.Proofs.EarlierExplorationRateAndRefinementAux5
import Z6.Proofs.ExplorationRateCrudeBound

/-!
# Early-window exploration rate and refinement

The argument of ana:exploration on the early window with `j` in place of `λ`, conditional on the
early general test bound, the coarse inputs, the early late-Fourier bound and the early tree norm.
The refined clause follows from the plain one because `V ≥ 1/16` on the early window (the coarse
lower bound on `G` with `β ≤ B`), so `(V R²)^(1/2) ≥ 1/4`.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- The early general test bound gives the general estimate (with `ρ = η/4`), the coarse inputs give
`G ≥ 1/2` and `λ ≥ c j`, the early late-Fourier bound gives the weak norm and the `L^p(ν)` norms of
`φ`, and the early tree norm bound gives the tree norm. -/
theorem entry_early_window_exploration_rate_and_refinement_of_inputs
    (h_entry_early_window_exploration_general_test_bound : ∀ (W : ℝ) (_hW : 0 < W) (m : ℝ) (_hm : 1 ≤ m) (ρ : ℝ) (_hρ : 0 < ρ) (Klook : ℝ) (_hKlook : 0 ≤ Klook),
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ C > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ Cρ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
        entryJ L ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
    ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) →
      eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
        (C * flowG L β * chiReal L βy * Mg * entryJ L ^ (-2 * ρ) +
          Cρ * Λ ^ 2 * chiReal L β * Mg *
            entryJ L ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_early_window_late_fourier_bounds : ∀ (Klook : ℝ) (_hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4))
    (h_entry_early_window_rooted_test_tree_norm : ∀ (m : ℝ) (_hm : 1 ≤ m) (q₀ : ℝ) (_hq₀ : 2 < q₀) (_hq₄ : q₀ ≤ 4) (Klook : ℝ) (_hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (W : ℝ) (hW : 0 < W) (m : ℝ)
    (hm : 1 ≤ m) (η P A : ℝ) (hη : 0 < η) (hP : 0 < P) (hA : 0 < A)
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ Cb : ℝ, 0 < Cb ∧
    ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 4 →
    (∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
          entryJ L ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (entryJ L ^ (-A)) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * entryJ L ^ P)) ∧
    (∀ ε : ℝ, 0 < ε → 6 < q₀ * (2 - ε) →
      ∃ n : ℕ, m ≤ (n : ℝ) ∧
      ∀ Cₑ : ℝ, 0 < Cₑ →
      ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
          entryJ L ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ R : ℝ, 1 ≤ R →
        (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
            phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
            (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (entryJ L ^ (-A)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cr * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
              Real.sqrt (flowV L β * R ^ 2)) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (Cr * entryJ L ^ P)) := by
  classical
  have _hP := hP
  have hco : Auxiliary2622.CoarseFacts := by
    obtain ⟨Cb, c, Cabs, -, hc, -, hrest⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
    obtain ⟨_Cmom, _C, _Cσ, _, _, L₀, _, hall⟩ := hrest 0 1 0 le_rfl one_pos
    refine ⟨Cb, c, hc, L₀, fun L hL β hβ ht hT => ?_⟩
    have h := hall L hL
    refine ⟨h.1 β hβ ht hT, ?_⟩
    have hh := h.2.2.2.2.1 β hβ ht hT β hβ ht hT (by simp)
    exact hh.2.2.2.2.1
  have hT3 : Auxiliary2622.T3Prop Klook := h_entry_early_window_late_fourier_bounds Klook hKlook
  have hT6 : Auxiliary2622.T6Prop Klook := fun m hm q hq hq4 =>
    h_entry_early_window_rooted_test_tree_norm m hm q hq hq4 Klook hKlook
  have hρ : 0 < η / 4 := by linarith
  obtain ⟨Cb, hCb, Cg, hCg, hGT0⟩ :=
    h_entry_early_window_exploration_general_test_bound W hW m hm (η / 4) hρ Klook hKlook
  refine ⟨Cb, hCb, fun q₀ hq₀ hq₄ => ?_⟩
  -- the plain clause
  have hplain : ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
      flowTime L β ≤ entryS0 L →
      ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
        entryJ L ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
      ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
        eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
          ENNReal.ofReal (entryJ L ^ (-A)) →
        eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
          ENNReal.ofReal (C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
            scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
          ENNReal.ofReal (C * entryJ L ^ P) := by
    obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : ℝ, 0 < B ∧ 0.287 + W ≤ B * (q₀ / 2) / 3 - 2 ∧
        0.287 + W ≤ B - 2 := by
      refine ⟨2 * (2 + 0.287 + W + 1), by linarith, ?_, ?_⟩
      · nlinarith
      · linarith
    obtain ⟨Cc, hCc, Lc, -, hcr⟩ :=
      Auxiliary2622.crude Klook hKlook hco hT3 hT6 m hm q₀ (by linarith) hq₄
    obtain ⟨Ch, hCh, Lh, -, hhi⟩ :=
      Auxiliary2622.high_part Klook hKlook hco hT3 hT6 m hm q₀ hq₀ hq₄ B
    obtain ⟨D, -, h52D⟩ := Auxiliary2622.test_hypotheses Klook hKlook hco hT3 hT6 q₀ hq₀ hq₄ m hm
      (P + 2) (max A (2 * B)) (lt_max_of_lt_left hA)
    obtain ⟨n, hn, hen⟩ := Auxiliary1930.exists_n m (η / 4) (2 * D + 0.287 + W + η / 4)
      (by linarith) hρ
    obtain ⟨C₅, hC₅, L₅, -, h52⟩ := h52D n hn
    obtain ⟨Cρ, hCρ, Lg, -, hGT⟩ := hGT0 n hn
    obtain ⟨c', -, Lf, -, facts⟩ := Auxiliary2622.window_facts Klook hKlook hco
    have hfacts : ∀ L : ℕ, Lf ≤ L → ∀ β : ℝ≥0, Auxiliary2622.Win Klook L β →
        0 < entryJ L ∧ entryJ L ≤ 1 ∧ 0 < corrLength L β ∧
          (1 / 2 : ℝ) * entryJ L ^ (0.287 : ℝ) ≤ flowG L β := by
      intro L hL β hw
      obtain ⟨-, hj, hj1, -, -, -, -, hξ, hG, -⟩ := facts L hL β hw
      refine ⟨hj, hj1, hξ, ?_⟩
      have : entryJ L ^ (0.287 : ℝ) ≤ 1 := Real.rpow_le_one hj.le hj1 (by norm_num)
      linarith
    obtain ⟨C, hC, L₀, hres⟩ := Auxiliary2622.conj1e W m q₀ η P A Klook Cb hm hη
      Auxiliary2981.aux27_explorationRateNorm_add (1 / 2) (by norm_num) Lf hfacts 2 2 B (P + 2)
      (max A (2 * B)) hB1 hB2 (le_max_left _ _) (le_max_right _ _) rfl Cc hCc Lc hcr
      Ch hCh Lh hhi (η / 4) hρ (by linarith) Cg Cρ hCg hCρ Lg n hGT D hen C₅ hC₅ L₅ h52
    exact ⟨C, hC, max L₀ 1, le_max_right _ _, fun L hL => hres L ((le_max_left _ _).trans hL)⟩
  obtain ⟨C, hC, L₀, hL₀, hres⟩ := hplain
  refine ⟨⟨C, hC, L₀, hL₀, hres⟩, ?_⟩
  -- the refined clause: `(V R²)^(1/2) ≥ 1/4` on the early window
  intro ε _hε _hdecay
  refine ⟨⌈m⌉₊, Nat.le_ceil m, fun Cₑ _hCₑ => ?_⟩
  obtain ⟨c', -, Lf, hLf, facts⟩ := Auxiliary2622.window_facts Klook hKlook hco
  refine ⟨4 * C, by positivity, max L₀ Lf, hL₀.trans (le_max_left _ _), ?_⟩
  intro L hL β hβ ht hT βy hy hy2 hχ1 hχ2 R hR _hhist g hg _hsupp
  obtain ⟨-, hj, -, -, -, -, -, -, hG, hV, -⟩ :=
    facts L ((le_max_right _ _).trans hL) β ⟨hβ, ht, hT⟩
  have h0 := hres L ((le_max_left _ _).trans hL) β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  dsimp only
  refine h0.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    (ENNReal.ofReal_le_ofReal ?_))
  · have hs : 1 / 4 ≤ Real.sqrt (flowV L β * R ^ 2) := by
      have hVR : flowV L β ≤ flowV L β * R ^ 2 := by
        have : 1 ≤ R ^ 2 := one_le_pow₀ hR
        nlinarith
      calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
            rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ _ := Real.sqrt_le_sqrt (hV.trans hVR)
    have hχ0 : 0 ≤ chiReal L βy / chiReal L β :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hX : 0 ≤ C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) := by
      have : 0 ≤ entryJ L ^ (-η) := Real.rpow_nonneg hj.le _
      have : 0 ≤ flowG L β := by linarith
      positivity
    calc C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)
        = C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) * (4 * (1 / 4)) := by
          ring
      _ ≤ C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
          (4 * Real.sqrt (flowV L β * R ^ 2)) := by gcongr
      _ = _ := by ring
  · have : 0 ≤ entryJ L ^ P := Real.rpow_nonneg hj.le _
    nlinarith

end Z6
