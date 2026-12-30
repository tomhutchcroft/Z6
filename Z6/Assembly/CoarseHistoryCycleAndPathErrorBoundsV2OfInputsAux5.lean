module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputsAux3

/-! # History projections for the phased and closing premises -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2725

/-- The history block of the target implies the history block of the phased-remainder premise (a smaller moment order `J'`; its small parameter is `j`). -/
theorem hist_phased {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ} {M : ℝ}
    {J J' : ℕ} (hJ : J' ≤ J) {L : ℕ} {a b j : ℝ} :
    let Site := Fin 6 → ℤ
    let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
    (∀ β : ℝ≥0, S β →
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let Ωplus := j ^ (-(1 / 128 : ℝ))
      let ψ := F22.psiAtFrequency L β
      let square := ∑' (x : Site) (y : Site) (z : Site),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / χ
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      let H (A D : Set Site) : ℝ≥0∞ :=
        (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
          if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
      let P (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let loss (m : ℕ) (A D : Set Site) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
      c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
      |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
      (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      square < ⊤ ∧ |Δ / lam - 1| ≤ C₀ * j ^ (1 / 4000000 : ℝ) ∧
      (∀ θ, w θ ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
        |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, w (k i) ≤ 2 * Ω) →
        let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => f q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
      (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
      (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
      volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
        ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
      boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
      P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ J →
        P (fun A D => Y A D ^ k) ≤ ENNReal.ofReal (Cmom k * j ^ (1 + 1 / 500 : ℝ))) ∧
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        let cap := ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))
        P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧
        P (fun A D => mark i l A D * finLift f D * loss m A D) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧
        P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧
      (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤
          ENNReal.ofReal (Cpair 0 * j ^ (1 + ca))) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        let E (ω : Bond → Bool) (v : Site) :=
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
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
      (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
    (∀ β : ℝ≥0, S β →
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      let P (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let loss (m : ℕ) (A D : Set Site) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let Ωplus := j ^ (-(1 / 128 : ℝ))
      let ψ := F22.psiAtFrequency L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      let H (A D : Set Site) : ℝ≥0∞ :=
        (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
          if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
      c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
      c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
      |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
      (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J' →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        let cap := ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))
        P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧
        P (fun A D => mark i l A D * finLift f D * loss m A D) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧
        P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧
      (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤
          ENNReal.ofReal (Cpair 0 * j ^ (1 + ca))) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ J' → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
      (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J' →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
      (∀ θ, w θ ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
        |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, w (k i) ≤ 2 * Ω) →
        let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => f q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
      (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
      (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
      volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
        ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
      boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        let E (ω : Bond → Bool) (v : Site) :=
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
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2)) := by
  intro Site S h β hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h β hS
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun k hk hkJ => h16 k hk (hkJ.trans hJ), h25, h27, h28, fun q hq hqJ => h29 q hq (hqJ.trans hJ), h31, h15, fun k hk hkJ => ⟨(h16 k hk (hkJ.trans hJ)).1, (h16 k hk (hkJ.trans hJ)).2.1,
      (h16 k hk (hkJ.trans hJ)).2.2.1⟩, h19, h20, h21, h22, h23, h24, h30⟩

/-- The history block of the target implies the history block of the closing-cycle premise (a smaller moment order `J'`). -/
theorem hist_closing {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ} {M : ℝ}
    {J J' : ℕ} (hJ : J' ≤ J) {L : ℕ} {a b j : ℝ} :
    let Site := Fin 6 → ℤ
    let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
    (∀ β : ℝ≥0, S β →
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let Ωplus := j ^ (-(1 / 128 : ℝ))
      let ψ := F22.psiAtFrequency L β
      let square := ∑' (x : Site) (y : Site) (z : Site),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / χ
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      let H (A D : Set Site) : ℝ≥0∞ :=
        (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
          if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
      let P (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let loss (m : ℕ) (A D : Set Site) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
      c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
      |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
      (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      square < ⊤ ∧ |Δ / lam - 1| ≤ C₀ * j ^ (1 / 4000000 : ℝ) ∧
      (∀ θ, w θ ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
        |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, w (k i) ≤ 2 * Ω) →
        let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => f q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
      (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
      (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
      volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
        ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
      boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
      P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ J →
        P (fun A D => Y A D ^ k) ≤ ENNReal.ofReal (Cmom k * j ^ (1 + 1 / 500 : ℝ))) ∧
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        let cap := ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))
        P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧
        P (fun A D => mark i l A D * finLift f D * loss m A D) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧
        P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
        P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧
      (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤
          ENNReal.ofReal (Cpair 0 * j ^ (1 + ca))) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        let E (ω : Bond → Bool) (v : Site) :=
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
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
      (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
    (∀ β : ℝ≥0, S β →
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let Ωplus := j ^ (-(1 / 128 : ℝ))
      let ψ := F22.psiAtFrequency L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      let H (A D : Set Site) : ℝ≥0∞ :=
        (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
          if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
      let P (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let loss (m : ℕ) (A D : Set Site) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
      c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
      c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
      |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
      (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J' →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      (∀ θ, w θ ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
        |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
        F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
      (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
      volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
        ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
      boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
      P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ J' → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        let E (ω : Bond → Bool) (v : Site) :=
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
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
      (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J' →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, w (k i) ≤ 2 * Ω) →
        let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => f q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + ca)))) := by
  intro Site S h β hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h β hS
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, fun k hk hkJ => h16 k hk (hkJ.trans hJ), h19, h21, h22, h23, h24, h25, fun q hq hqJ => h29 q hq (hqJ.trans hJ), h30, h31, fun k hk hkJ => ⟨(h16 k hk (hkJ.trans hJ)).1, (h16 k hk (hkJ.trans hJ)).2.1,
      (h16 k hk (hkJ.trans hJ)).2.2.1⟩, h20, ?_⟩
  intro C_f hC_f f hf₁ hf₂ hf₃
  simpa only [pow_zero, one_mul] using
    (h27 C_f hC_f f hf₁ hf₂ hf₃ 0 0 (by norm_num) 1 1 (Or.inl rfl) (Or.inl rfl)).1

/-- A finite index set cut out by a predicate bounded above. -/
theorem exists_finset_of_bounded (p : ℕ → Prop) (B : ℕ) (h : ∀ k, p k → k ≤ B) :
    ∃ s : Finset ℕ, ∀ k, k ∈ s ↔ p k := by
  refine ⟨(Finset.range (B + 1)).filter p, fun k => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hk => hk.2, fun hk => ⟨Nat.lt_succ_of_le (h k hk), hk⟩⟩

/-- A real function on a finite set is bounded above by a nonnegative constant. -/
theorem fin_ub {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ s, f i ≤ B :=
  ⟨∑ i ∈ s, |f i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i hi =>
    (le_abs_self (f i)).trans
      (Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) hi)⟩

/-- A natural-valued function on a finite set is bounded above. -/
theorem fin_ub_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ∃ B : ℕ, ∀ i ∈ s, f i ≤ B :=
  ⟨∑ i ∈ s, f i, fun _ hi => Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi⟩

/-- A positive real function on a finite set has a positive lower bound. -/
theorem fin_lb_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ x : ℝ, 0 < x ∧ ∀ i ∈ s, x ≤ f i := by
  obtain ⟨B, hB0, hB⟩ := fin_ub s (fun i => 1 / f i)
  refine ⟨1 / (B + 1), by positivity, fun i hi => ?_⟩
  have h1 : 1 / f i ≤ B + 1 := (hB i hi).trans (by linarith)
  have hfi := hf i hi
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hfi] at h1
  linarith

/-- A function on a finite set with values in `(0,1)` has a lower bound in `(0,1)`. -/
theorem fin_lb_Ioo {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ i ∈ s, x ≤ f i := by
  obtain ⟨x, hx, hxf⟩ := fin_lb_pos s f (fun i hi => (hf i hi).1)
  refine ⟨min x (1 / 2), ⟨lt_min hx (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun i hi => (min_le_left _ _).trans (hxf i hi)⟩

/-- Seven positive reals have a common positive lower bound. -/
theorem pos_le_seven {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (h₄ : 0 < a₄) (h₅ : 0 < a₅) (h₆ : 0 < a₆) (h₇ : 0 < a₇) :
    ∃ c : ℝ, 0 < c ∧ c ≤ a₁ ∧ c ≤ a₂ ∧ c ≤ a₃ ∧ c ≤ a₄ ∧ c ≤ a₅ ∧ c ≤ a₆ ∧ c ≤ a₇ := by
  refine ⟨min a₁ (min a₂ (min a₃ (min a₄ (min a₅ (min a₆ a₇))))), ?_, ?_⟩
  · simp only [lt_min_iff]; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · simp only [min_le_iff, le_refl, true_or, or_true, and_self]

/-- Seven numbers in `(0,1)` have a common lower bound in `(0,1)`. -/
theorem ioo_le_seven {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ} (h₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1)
    (h₂ : a₂ ∈ Set.Ioo (0 : ℝ) 1) (h₃ : a₃ ∈ Set.Ioo (0 : ℝ) 1) (h₄ : a₄ ∈ Set.Ioo (0 : ℝ) 1)
    (h₅ : a₅ ∈ Set.Ioo (0 : ℝ) 1) (h₆ : a₆ ∈ Set.Ioo (0 : ℝ) 1) (h₇ : a₇ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, x ≤ a₁ ∧ x ≤ a₂ ∧ x ≤ a₃ ∧ x ≤ a₄ ∧ x ≤ a₅ ∧ x ≤ a₆ ∧ x ≤ a₇ := by
  refine ⟨min a₁ (min a₂ (min a₃ (min a₄ (min a₅ (min a₆ a₇))))), ⟨?_, ?_⟩, ?_⟩
  · simp only [lt_min_iff]; exact ⟨h₁.1, h₂.1, h₃.1, h₄.1, h₅.1, h₆.1, h₇.1⟩
  · exact lt_of_le_of_lt (min_le_left _ _) h₁.2
  · simp only [min_le_iff, le_refl, true_or, or_true, and_self]

end Auxiliary2725
end Z6
