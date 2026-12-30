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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.CoarseHistoryHierarchyIntegrationV2OfInputsAux2

/-! # Assembly of the coarse-history hierarchy integration -/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2843

noncomputable section

/-- The uniform history package with moment cutoff `J`. -/
def Full (L : ℕ) (a b j M : ℝ) (J : ℕ) (c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) : Prop :=
  let Site := Fin 6 → ℤ
  let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      ∀ β : ℝ≥0, S β →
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
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)

/-- The shorter history package read by the cycle inputs. -/
def Small (L : ℕ) (a b j M : ℝ) (J : ℕ) (c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) : Prop :=
  let Site := Fin 6 → ℤ
  let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      ∀ β : ℝ≥0, S β →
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
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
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
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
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
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)

variable {L : ℕ} {a b j M : ℝ} {J J' : ℕ} {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ}
  {Cpiv : ℕ → ℝ}

theorem Full.mono (h : Full L a b j M J c₀ C₀ Cmom Cpair Cpiv) (hJ : J' ≤ J) :
    Full L a b j M J' c₀ C₀ Cmom Cpair Cpiv := by
  intro β hβ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h β hβ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun k hk hk' => h16 k hk (hk'.trans hJ), h17, h18, h19, h20, h21, h22, h23, h24, h25,
    fun k hk hk' => h26 k hk (hk'.trans hJ), h27, h28,
    fun q hq hq' => h29 q hq (hq'.trans hJ), h30, h31⟩

theorem Full.small (h : Full L a b j M J c₀ C₀ Cmom Cpair Cpiv) (hJ : J' ≤ J) :
    Small L a b j M J' c₀ C₀ Cmom Cpair Cpiv := by
  intro β hβ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, -,
    h19, h20, h21, h22, h23, h24, h25, -, h27, -, h29, h30, h31⟩ := h β hβ
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun k hk hk' => ⟨(h16 k hk (hk'.trans hJ)).1, (h16 k hk (hk'.trans hJ)).2.1,
      (h16 k hk (hk'.trans hJ)).2.2.1⟩, h19, h20, h21, h22, h23, h24, h25, ?_,
    fun q hq hq' => h29 q hq (hq'.trans hJ), h30, h31⟩
  intro C_f hC f hf₁ hf₂ hf₃
  have h := (h27 C_f hC f hf₁ hf₂ hf₃ 0 0 (by norm_num) 1 1 (Or.inl rfl) (Or.inl rfl)).1
  simpa only [pow_zero, one_mul] using h

theorem Full.pos (h : Full L a b j M J c₀ C₀ Cmom Cpair Cpiv) (hc₀ : 0 < c₀) (β : ℝ≥0)
    (hβ : OnHistory L a b β) :
    (0 < (β : ℝ) ∧ 0 < flowG L β) ∧ |gRate L β| + |vRate L β| + |uRate L β| +
      |timeDeriv L (flowLambda L) β / flowLambda L β| ≤ C₀ * j := by
  obtain ⟨-, -, h3, -, -, -, -, h8, -, -, -, h12, -⟩ := h β hβ
  exact ⟨⟨by linarith only [h12], hc₀.trans_le h3⟩, h8⟩

theorem pow_scale {A B c d : ℝ} (hj : 0 < j) (hj' : j ≤ 1) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hcd : c ≤ d) : A * j ^ d ≤ B * j ^ c :=
  mul_le_mul hAB (Real.rpow_le_rpow_of_exponent_ge hj hj' hcd) (by positivity) (hA.trans hAB)

theorem ofFn_three {r : ℕ} (x y z : Fin r) : List.ofFn ![x, y, z] = [x, y, z] := rfl

/-- The rate changes are absorbed as in `absorb`. -/
theorem raw_of_inputs {N : ℕ} {β : ℝ≥0} {ν c₁ c₂ Cc Ce Ce' Cr D w u : ℝ}
    (hj : 0 < j) (hj' : j ≤ 1) (hCr : 0 < Cr) (hD : 0 < D) (hCe : 0 ≤ Ce) (hCe' : 0 ≤ Ce')
    (hrate : ∀ r : ℕ, r ≤ N + 3 →
      |(r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β| +
        |vRate L β| + |uRate L β| ≤ Cr * j)
    (hCD : 4 * Cc ≤ D) (hED : Ce + Ce' ≤ D) (hw : 4 * Cc * j ^ (-ν) ≤ w)
    (hu : (4 * D + 16 * Cr * D) * j ^ min (min c₁ c₂) (1 - ν) ≤ u)
    (hsc :
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
        let aₙ := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hK (b : ℝ) (r : ℕ) [NeZero r] := normalizedSecondMomentPathDeficit L b.toNNReal r
        let hA (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedMarkedPathDeficit L b.toNNReal r i
        let v := vRate L β
        let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
        let c₃ (l : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, l])
        let eH := timeDeriv L (fun b => h b n) β + aₙ * h β n -
          (((n : ℝ) + 2) * h β (n + 1) + c₂)
        let eK := timeDeriv L (fun b => hK b n) β + (aₙ + 1 + v) * hK β n -
          (((n : ℝ) + 2) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
            c₃ 1 + (1 + v / 3) * h β n)
        DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
        DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
        cycleSum L β (n + 2) (markVector [0, 1]) < ⊤ ∧
        cycleSum L β (n + 2) (markVector [0, 1, 1]) < ⊤ ∧
        ∀ i : Fin n,
          let eA := timeDeriv L (fun b => hA b n i) β + (aₙ + 1 + v) * hA β n i -
            (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
          DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
          cycleSum L β (n + 2) (markVector [0, 1, i.succ.succ]) < ⊤ ∧
          |eH| + |eK| + |eA| ≤ Ce * j ^ c₁)
    (hsp :
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
        let aₙ := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hξ (b : ℝ) (r : ℕ) [NeZero r] := spatialPathDeficitCoeff L b.toNNReal r
        let u := uRate L β
        let eξ := timeDeriv L (fun b => hξ b n) β + (aₙ + 1 + u) * hξ β n -
          (((n : ℝ) + 2) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 +
            2 * (1 + u) * h β n)
        DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β (n + 2) 1) 0 ∧
        |eξ| ≤ Ce' * j ^ c₂)
    (hcr :
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
            (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
            Cc * j ^ (-ν)) :
    Raw L N β w u := by
  intro n _ hn i
  obtain ⟨dH, dK, -, -, hi⟩ := hsc n hn
  obtain ⟨dA, -, he⟩ := hi i
  obtain ⟨dX, -, hx⟩ := hsp n hn
  have hc := hcr n hn i
  have hθ := hrate (n + 1) (by omega)
  simp only [max_le_iff] at hc
  have hp : |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
      |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤
      D * j ^ (-ν) := by
    have := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hj.le (-ν))
    linarith only [hc, this]
  have h₁ := pow_scale hj hj' hCe le_rfl (min_le_left c₁ c₂)
  have h₂ := pow_scale hj hj' hCe' le_rfl (min_le_right c₁ c₂)
  have hd := mul_le_mul_of_nonneg_right hED (Real.rpow_nonneg hj.le (min c₁ c₂))
  simp only [C2, C3, Real.toNNReal_coe, ofFn_three]
  refine ⟨dH, dA, dK, dX, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (le_refl (4 * Cc)) (Real.rpow_nonneg hj.le (-ν))
    linarith only [hc, hw]
  refine (absorb hj hj' hCr hD hθ hp ?_).trans hu
  simp only [Real.toNNReal_coe] at he hx
  have key : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ, x₁ = y₁ → x₂ = y₂ → x₃ = y₃ → x₄ = y₄ →
      |y₁| + |y₃| + |y₂| ≤ Ce * j ^ c₁ → |y₄| ≤ Ce' * j ^ c₂ →
      |x₁| + |x₂| + |x₃| + |x₄| ≤ D * j ^ min c₁ c₂ := by
    intro x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ e₁ e₂ e₃ e₄ k₁ k₂
    subst e₁ e₂ e₃ e₄
    linarith only [k₁, k₂, h₁, h₂, hd]
  exact key _ _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring) he hx

theorem cycleRows_of_input {N : ℕ} {β : ℝ≥0} {ν c Csrc C w u : ℝ}
    (hw : Csrc * j ^ (-ν) ≤ w) (hu : Csrc * j ^ c ≤ u)
    (h :
        let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector [0, i])
        let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
        let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
        let lam := flowLambda L β
        let θ (r : ℕ) := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
          |θ r| + |vRate L β| + |uRate L β| ≤ C * j ∧
          (∀ i : Fin r, i ≠ 0 →
            let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
            let e := timeDeriv L (fun x => c₂ x r i) β + ((r : ℝ) - 1) * c₂ β r i -
              split (c₂ β (r + 1) i.succ) (c₂ β (r + 1) i.castSucc)
            let eξ := timeDeriv L (fun x => cξ x r i) β + (r : ℝ) * cξ β r i -
              (split (cξ β (r + 1) i.succ) (cξ β (r + 1) i.castSucc) + 2 * c₂ β r i)
            DifferentiableAt ℝ (fun x => c₂ x r i) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => cξ x r i) (β : ℝ) ∧
            |c₂ β r i| + |cξ β r i| ≤ Csrc * j ^ (-ν) ∧ |e| + |eξ| ≤ Csrc * j ^ c) ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let marks := markVector (List.ofFn m)
            let split := ∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
              c₃ β (r + 1) (fun z => if m z < l then (m z).castSucc
                else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)
            let lower := if Function.Injective m then 0 else
              normalizedCycleSum L β r (fun i => if 0 < marks i then 1 else 0)
            let e := timeDeriv L (fun x => c₃ x r m) β + r * c₃ β r m - (split + lower)
            DifferentiableAt ℝ (fun x => c₃ x r m) (β : ℝ) ∧
            |c₃ β r m| ≤ Csrc * j ^ (-ν) ∧ |e| ≤ Csrc * j ^ c)) :
    CycleRows L N β w u := by
  intro r _ hr hr'
  obtain ⟨-, h2, h3⟩ := h r hr hr'
  refine ⟨fun i hi => ?_, fun m hm => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h2 i hi
    exact ⟨a1, a2, a3.trans hw, a4.trans hu⟩
  · obtain ⟨a1, a2, a3⟩ := h3 m hm
    refine ⟨a1, a2.trans hw, ?_⟩
    simpa only [Real.toNNReal_coe] using a3.trans hu

/-- The boundary rank bounds from the two fixed-rank laws at rank `N + 3`. -/
theorem atRank_of_inputs {r : ℕ} [NeZero r] (hr : 2 ≤ r) {β : ℝ≥0} {e : ℝ}
    (h2 : ∀ i : Fin r, i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L (β : ℝ).toNNReal r (markVector [0, i]) - cycleConst r| +
        |normalizedCycleSum L (β : ℝ).toNNReal r (markVector (List.ofFn m)) -
          (if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r)| ≤ e)
    (hx : ∀ i : Fin r, i ≠ 0 →
      |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ e) :
    AtRank L r β e e := by
  have h1 : (1 : Fin r) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.mpr (by omega)] at this
    exact one_ne_zero this
  have hm : 2 ≤ (Finset.univ.image (![0, 1, 1] : Fin 3 → Fin r)).card := by
    refine le_trans (b := ({0, 1} : Finset (Fin r)).card) (by simp [h1.symm]) (Finset.card_le_card ?_)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun m hm' => ?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h2 i hi _ hm)
  · simpa only [CX, Real.toNNReal_coe] using hx i hi
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (h2 1 h1 m hm')

end

end Z6.Auxiliary2843
