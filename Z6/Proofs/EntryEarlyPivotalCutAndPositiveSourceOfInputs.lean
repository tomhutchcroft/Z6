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
import Z6.Proofs.EntryEarlyPivotalCutAndPositiveSourceC1OfInputs

/-! Conditional form of `entry_early_pivotal_cut_and_positive_source`. The pivotal-cut conjunct is the
early-window pivotal-cut premise at zero lookback. -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The hypotheses on the pivotal and small-seed estimates and on the coarse regime are not needed.
-/
theorem entry_early_pivotal_cut_and_positive_source_of_inputs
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
    (h_entry_early_pivotal_and_small_seed_estimates :
    ∀ (C₀ Klook : ℝ) (hKlook : 0 ≤ Klook),
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) ∧
    (
    (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx →
      entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx →
      entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
      ∀ next : List (Bond × Bool) → Option Bond,
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let cap := ⌊R⌋₊ + 1
      let N := rangeCount L * cap
      (∀ ω m e, next (run ω m) = some e →
        e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
          (∀ x ∈ e.1, x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
      (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
      (∀ ω, next (run ω N) = none) →
      (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
        (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
      let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
      let ratio := fun T : List (Bond × Bool) =>
        (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
        ENNReal.ofReal C * offMoment L βy U 1 u))
    (h_entry_coarse_early_regime_v2 :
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
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
    (h_entry_early_window_pivotal_cut :
    ∀ (P Klook : ℝ) (hP : 0 < P) (hKlook : 0 ≤ Klook),
    ∃ c C₁ C₂ cut Ccut : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (susceptibility L β)⁻¹ *
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
        C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
        (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Ccut * j ^ P))
    (h_entry_early_window_positive_variation :
    ∀ (W Klook : ℝ) (hW : 0 < W) (hKlook : 0 ≤ Klook),
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)))
    (h_entry_early_window_source_block_bounds :
    ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook),
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_entry_early_window_incoming_mixture :
    ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook),
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (W P : ℝ) (hW : 0 < W) (hP : 0 < P) :
    ∃ c C₁ C₂ cut Ccut Csrc : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧ 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      F20b.EarlyPositiveSource W P Csrc L β ∧
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (susceptibility L β)⁻¹ *
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
        C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
        (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Ccut * j ^ P) := by
  have _ := h_entry_early_pivotal_and_small_seed_estimates
  have _ := h_entry_coarse_early_regime_v2
  obtain ⟨c, C₁, C₂, cut, Ccut, hc, hC₁, hC₂, hcut, hCcut, L₂, -, h2⟩ :=
    h_entry_early_window_pivotal_cut P 0 hP le_rfl
  obtain ⟨-, -, -, -, -, Csrc, -, -, -, -, -, hCsrc, L₁, hL₁, h1⟩ :=
    entry_early_pivotal_cut_and_positive_source_c1_of_inputs
      h_entry_early_window_positive_variation h_entry_early_window_source_block_bounds
      h_entry_early_window_incoming_mixture h_entry_coarse_inputs_for_early_analytic_estimates
      W P hW hP
  refine ⟨c, C₁, C₂, cut, Ccut, Csrc, hc, hC₁, hC₂, hcut, hCcut, hCsrc, max L₁ L₂,
    le_max_of_le_left hL₁, ?_⟩
  intro L hL β hβ hlo hhi
  have hlo' : entryS0 L / 32 - 0 * Real.log (1 / entryJ L) ≤ flowTime L β := by
    rw [zero_mul, sub_zero]
    exact hlo
  exact ⟨h1 L (le_of_max_le_left hL) β hβ hlo hhi, h2 L (le_of_max_le_right hL) β hβ hlo' hhi⟩

end Z6
