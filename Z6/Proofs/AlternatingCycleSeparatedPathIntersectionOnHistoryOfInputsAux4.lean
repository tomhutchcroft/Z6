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
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Cycles.GraphCore
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAltAux
import Z6.Proofs.AlternatingMiddlePathVertexEstimatesAux
import Z6.Proofs.AlternatingCycleSeparatedPathIntersectionOnHistoryOfInputsAux
import Z6.Proofs.AlternatingCycleSeparatedPathIntersectionOnHistoryOfInputsAux2
import Z6.Proofs.AlternatingCycleSeparatedPathIntersectionOnHistoryOfInputsAux3
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionOnHistoryOfInputsAux5
import TauCeti.Analysis.Fourier.Monomial

/-! # Assembly of the separated-path intersection on the history window -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary2702
open Auxiliary1294
open Auxiliary170 hiding prob
open Auxiliary1034 (prob)
open Auxiliary2976.AlternatingCycleSeparatedPathIntersection

/-- The target of cyc:intersection#on-history from the hs-bound and run-row premises. -/
theorem separated_path_on_history_assembly
    (h_alternating_volume_block_hilbert_schmidt_on_history : ∀ (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
      (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∀ (pa pb pc : ℕ) (r : ℕ), 18 ≤ r → Even r →
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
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
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ pb
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ pb)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * pa) * z C ^ (2 * pb))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * pa)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ pa * block θ f test A C * (Z C : ℂ) ^ pc‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C * G ^ (-(3 : ℤ))))
    (h_long_alternating_run_row_bounds_on_history : ∀ (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
      (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∀ M : ℝ,
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n →
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ Cn > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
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
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (jp : ℕ) => (append θ)^[jp] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ jp A C, Summable (productTerm θ (power θ jp) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C')
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 0 < γ) (hγmax : γ ≤ 1 / 100)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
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
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let j := j
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i jp : Fin g.n) => ((jp.val + 2 * k) - i.val) % (2 * k)
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
          ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
        let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
          insert (ℓ ((finRotate (2 * k)).symm i)).2
            (insert (ℓ i).1 (Finset.univ.image (v i)))
        ∀ (jp l : Fin g.n), g.odd jp = true → g.odd l = false →
          449 ≤ arc jp l / 2 → 449 ≤ arc l jp / 2 →
        (exposureIe L β g root a (fun η A ℓ v =>
          if hit (η jp) (labels jp ℓ v) (A l) then 1 else 0) ≤
          C * j ^ (2 / 5 - 22 * γ)) ∧
        (exposureIe L β g root a (fun η A ℓ v =>
          ENNReal.ofReal (j ^ (-γ) / zetaReal L β) *
            ∑ w ∈ A jp, if hit (η jp) (insert w (labels jp ℓ v)) (A l) then 1 else 0) ≤
          C * j ^ (2 / 5 - 22 * γ)) := by
  intro M
  classical
  let : NeZero k := ⟨by omega⟩
  have _ := hγmax
  by_cases hk' : 450 ≤ k
  case neg =>
    refine ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro L _ a b j _ _ _ _ Site S _ _ βa _ _ β _ _ j' g root av _ _ _ arc onPath hit labels jp l
      hjp hl h h'
    have e : jp = odd (half jp) := (Auxiliary1034.site_parity jp).resolve_left fun he => by
      rw [he] at hjp; simp [g, ContactGraph.cycle, even] at hjp
    have e' : l = even (half l) := (Auxiliary1034.site_parity l).resolve_right fun he => by
      rw [he] at hl; simp [g, ContactGraph.cycle, odd] at hl
    rw [e, e'] at h h'
    have := arcs (half jp) (half l) h h'
    omega
  obtain ⟨Q, hQ⟩ := exists_nat_ge ((2 * (k : ℝ) + 1) / γ)
  let q := Q + 6
  have hs0 := fun x y => h_alternating_volume_block_hilbert_schmidt_on_history K₀ c₀ C₀ hK₀ hc₀
    hC₀ Cmom Cpair Csmall Cpiv x y 0 18 le_rfl (by decide) M
  obtain ⟨JA, hJA, KA, hKA, CA, hCA, jA, hjA, HA⟩ := hs0 0 0
  obtain ⟨JB, hJB, KB, hKB, CB, hCB, jB, hjB, HB⟩ := hs0 q 0
  obtain ⟨JC, hJC, KC, hKC, CC, hCC, jC, hjC, HC⟩ := hs0 0 q
  obtain ⟨JD, hJD, KD, hKD, CD, hCD, jD, hjD, HD⟩ := hs0 0 2
  obtain ⟨R, hR, hRun⟩ := h_long_alternating_run_row_bounds_on_history K₀ c₀ C₀ hK₀ hc₀ hC₀
    Cmom Cpair Csmall Cpiv M
  let Jt := {n : Fin (k + 1) // 448 ≤ n.val}
  let t₀ : Jt := ⟨⟨448, by omega⟩, le_rfl⟩
  choose Jn hJn Kn hKn D hd jn hjn hs using (fun t : Jt => hRun t.val.val t.property)
  obtain ⟨D₀, hD⟩ := Finite.bddAbove_range D
  obtain ⟨JR, hJR⟩ := Finite.bddAbove_range Jn
  obtain ⟨KR, hKR⟩ := Finite.bddAbove_range Kn
  let jR := Finset.univ.inf' ⟨t₀, Finset.mem_univ _⟩ jn
  have hjR : 0 < jR := (Finset.lt_inf'_iff _).mpr fun t _ => (hjn t).1
  have hjRle (t : Jt) : jR ≤ jn t := Finset.inf'_le _ (Finset.mem_univ t)
  have hd₀ := (hd t₀).trans_le (hD (Set.mem_range_self t₀))
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let E := Real.sqrt ((CA + CB + CC) * c₀⁻¹ ^ 3)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  let Ct := E ^ (k - 448) * (D₀ * R / continuumC4)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  let Cm5 := max (Cmom 5) 1
  have hCm5 : 0 < Cm5 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Cm := 2 * (R + 1 + 2) ^ 2 + (4 * R + 2 * (4 * (2 * c₀⁻¹) * (18 + Cm5 + 4 * (2 * c₀⁻¹) ^ 2) +
    4 * (2 * c₀⁻¹) ^ 2 + R ^ 2))
  have hCm : 0 < Cm := by dsimp only [Cm]; positivity
  let co := 4 * D₀ ^ 2 * (R + 200) ^ 2 * R / continuumC4 ^ 2 * C₀ / c₀
  have hco : 0 < co := by dsimp only [co]; positivity
  let J := JA + JB + JC + JD + JR + 5
  let K₁ := KA + KB + KC + KD + max KR 0
  have hK0 : 0 ≤ max KR 0 := le_max_right _ _
  refine ⟨J, by dsimp only [J]; omega, K₁, by dsimp only [K₁]; positivity,
    (1 + Cm) * co + (↑(2 * k : ℕ) : ℝ) * Ct, by positivity,
    min (min (min jA jB) (min jC jD)) (min jR (1 / (C₀ + 1))),
    ⟨lt_min (lt_min (lt_min hjA.1 hjB.1) (lt_min hjC.1 hjD.1)) (lt_min hjR (by positivity)),
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hjA.2⟩,
    ?_⟩
  intro L hL a b j hab hj0 hjj htime Site S hblock hsmall βa hβa ha β hβ hK j' g root av hav hn
    hn' arc onPath hit labels jp l hjp hl h h'
  have hL' : 1 ≤ L := hL
  have hb : (β : ℝ≥0∞) < criticalIntensity L := hβ.1
  -- the history window: the five input instances and the scalar facts
  have hjA' : j < jA := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hjB' : j < jB := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hjC' : j < jC := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjD' : j < jD := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hjR' : j < jR := lt_of_lt_of_le hjj ((min_le_right _ _).trans (min_le_left _ _))
  have hjS : j < 1 / (C₀ + 1) := lt_of_lt_of_le hjj ((min_le_right _ _).trans (min_le_right _ _))
  have hj1 : j < 1 := hjA'.trans hjA.2
  have hsm : C₀ * j ≤ 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < C₀ + 1)).mp hjS
    nlinarith only [this, hj0]
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (one_le_one_div hj0 hj1.le)
  have hKle (Ki : ℝ) (hi : Ki ≤ K₁) : a + Ki * Real.log (1 / j) ≤ flowTime L β := by
    have := mul_le_mul_of_nonneg_right hi hlog
    linarith only [this, hK]
  have Hblk (J' : ℕ) (hJ' : J' ≤ J) := block_mono L a b j c₀ C₀ M Cmom Cpair Cpiv J J' hJ' hblock
  have HAβ := HA L hL a b j hab hj0 hjA' htime (Hblk JA (by dsimp only [J]; omega)) hsmall βa hβa ha β hβ
    (hKle KA (by dsimp only [K₁]; linarith only [hKA, hKB, hKC, hKD, hK0]))
  have HBβ := HB L hL a b j hab hj0 hjB' htime (Hblk JB (by dsimp only [J]; omega)) hsmall βa hβa ha β hβ
    (hKle KB (by dsimp only [K₁]; linarith only [hKA, hKB, hKC, hKD, hK0]))
  have HCβ := HC L hL a b j hab hj0 hjC' htime (Hblk JC (by dsimp only [J]; omega)) hsmall βa hβa ha β hβ
    (hKle KC (by dsimp only [K₁]; linarith only [hKA, hKB, hKC, hKD, hK0]))
  have HDβ := HD L hL a b j hab hj0 hjD' htime (Hblk JD (by dsimp only [J]; omega)) hsmall βa hβa ha β hβ
    (hKle KD (by dsimp only [K₁]; linarith only [hKA, hKB, hKC, hKD, hK0]))
  have runH (t : Jt) := hs t L hL a b j hab hj0 (hjR'.trans_le (hjRle t)) htime
    (Hblk (Jn t) ((hJR (Set.mem_range_self t)).trans (by dsimp only [J]; omega))) hsmall βa hβa ha β hβ
    (hKle (Kn t) (by
      have := hKR (Set.mem_range_self t)
      dsimp only [K₁]
      linarith only [this, le_max_left KR 0, hKA, hKB, hKC, hKD]))
  have hbβ := hblock β hβ
  dsimp only at hbβ
  obtain ⟨hl1, hl2, hGlo, -, hVlo, -, -, hrate, heta, -, -, hhalf, -, -, -, hmom, -⟩ := hbβ
  clear hblock hsmall Hblk hs hRun HA HB HC HD hs0 h_alternating_volume_block_hilbert_schmidt_on_history
    h_long_alternating_run_row_bounds_on_history
  obtain ⟨hx, -, hGj, hvj, hv, hη, hη1, hη2, -⟩ :=
    hist_facts hL' hb hc₀ hj0 hj1 hsm hl1 hl2 hGlo hrate heta
  obtain ⟨hχ, -, hξ, he⟩ := stopped_facts hL' hb hhalf
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hG0 : 0 < flowG L β := hc₀.trans_le hGlo
  have hmom5 : (volumeMoment L β 5).toReal / (chiReal L β * zetaReal L β ^ 4) ≤ Cm5 :=
    (hmom 5 (by norm_num) (by dsimp only [J]; omega)).2.1.trans (le_max_left _ _)
  have hrow : (∑' A, prob L β A * row L β A ^ 2) ≤ ENNReal.ofReal R := (runH t₀).2.2.1
  let Sx := D₀ / corrLength L β ^ 6
  have hsp (n : ℕ) (h1 : 448 ≤ n + 1) (h2 : n + 1 ≤ k) : spatial L β n (ENNReal.ofReal Sx) := by
    let t : Jt := ⟨⟨n + 1, by omega⟩, h1⟩
    have hr := runH t
    unfold Sx; rw [ENNReal.ofReal_div_of_pos (pow_pos hξ 6)]
    refine space_bound hL' hb hξ hr.1 hr.2.1 n D₀ fun A C z => ?_
    exact (hr.2.2.2.2 A C z).2.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hD (Set.mem_range_self t))) _) _)
  have hvol : Auxiliary1034.vol (m := 448) L β 0 0 ≤ ENNReal.ofReal (D₀ * R / continuumC4) := by
    refine (vol_bound hL' hb 447 (hsp _ le_rfl (by omega)) hrow).trans_eq ?_
    have hu : chiReal L β * flowLambda L β * zetaReal L β ^ (-(2 : ℤ)) =
        continuumC4 / corrLength L β ^ 6 := unit_eq he hχ hz hξ
    have hSx : 0 ≤ Sx := div_nonneg hd₀.le (pow_nonneg hξ.le 6)
    unfold Auxiliary1294.unit; rw [hu, ← ENNReal.ofReal_mul hSx,
      ← ENNReal.ofReal_div_of_pos (div_pos h4 (pow_pos hξ 6))]
    exact congrArg ENNReal.ofReal (ratio_eq hξ)
  have ht' (p : Fin (2 * k)) :
      (ENNReal.ofReal (j ^ (-γ)) ^ Q)⁻¹ *
          Auxiliary1034.normalizedMass L β (fun A => volumeMark L β q (A p)) ≤
        ENNReal.ofReal (Ct * j) := by
    have hD' : 0 ≤ E * j ^ (-2 : ℝ) := mul_nonneg hE (Real.rpow_nonneg hj0.le _)
    have bounds (u v : ℕ) (C' : ℝ) (hC' : 0 ≤ C') (hC'' : C' ≤ CA + CB + CC)
        (h : ∀ θ, (∀ A P, Summable (Auxiliary1034.term L β θ v (fun _ => 1) A P)) ∧
          Auxiliary1034.energy L β (Auxiliary1034.kernel L β u v (fun _ => 1) θ) ≤
            ENNReal.ofReal (C' * flowG L β ^ (-(3 : ℤ)))) :
        Auxiliary1034.Bounds L β u v (E * j ^ (-2 : ℝ)) :=
      ⟨(h 0).1, fun θ => (h θ).2.trans
        (ENNReal.ofReal_le_ofReal (energy_scale hC' hC'' hc₀ hj0 hj1.le hGj))⟩
    have h0 : Auxiliary1034.Bounds L β 0 0 (E * j ^ (-2 : ℝ)) := by
      apply bounds 0 0 CA hCA.le (by linarith only [hCB, hCC]); intro θ
      have m := HAβ.2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by
        simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term, pow_zero, mul_one] using
          m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    have h1 : Auxiliary1034.Bounds L β q 0 (E * j ^ (-2 : ℝ)) := by
      apply bounds q 0 CB hCB.le (by linarith only [hCA, hCC]); intro θ
      have m := HBβ.2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by
        simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term, pow_zero, mul_one] using
          m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    have h2 : Auxiliary1034.Bounds L β 0 q (E * j ^ (-2 : ℝ)) := by
      apply bounds 0 q CC hCC.le (by linarith only [hCA, hCB]); intro θ
      have m := HCβ.2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by
        simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term, pow_zero, mul_one, one_mul] using
          m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    refine (mul_le_mul_right ((bound_site_moment (k := 224) (by omega) hL' hb hD' h0 h1 h2 p).trans
      (mul_le_mul_right hvol _)) _).trans ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hj0.le _),
      ← ENNReal.ofReal_inv_of_pos (pow_pos (Real.rpow_pos_of_pos hj0 _) _),
      ← Real.rpow_mul_natCast hj0.le, ← Real.rpow_neg hj0.le, neg_mul, neg_neg,
      ← ENNReal.ofReal_mul (pow_nonneg hD' _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hj0.le _)]
    refine ENNReal.ofReal_le_ofReal (tail_scale hj0 hj1.le hE (by positivity) ?_)
    have hq := (div_le_iff₀ hγ).mp hQ
    have hle : ((k - (224 + 224) : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k _
    linarith only [hq, hle]
  obtain ⟨i, rfl⟩ : ∃ i : Fin k, jp = odd i := ⟨half jp, (Auxiliary1034.site_parity jp).resolve_left
    fun eq => by rw [eq] at hjp; simp [g, ContactGraph.cycle, even] at hjp⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin k, l = even u := ⟨half l, (Auxiliary1034.site_parity l).resolve_right
    fun eq => by rw [eq] at hl; simp [g, ContactGraph.cycle, odd] at hl⟩
  obtain ⟨h₁, h₂⟩ := arcs i u h h'
  let Z := ENNReal.ofReal (zetaReal L β)
  let bw := j ^ (-γ)
  let Λ := ENNReal.ofReal bw
  have hb1 : 1 ≤ bw := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj0 hj1.le (by linarith only [hγ])
  have hb0 := zero_lt_one.trans_le hb1
  have hΛ : 1 ≤ Λ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb1
  -- the middle estimates and the averaged marked endpoint
  have hpavg := middle_avg_h hL' hb _ hc₀ hR hCm5 (mul_pos hC₀ hj0) hsm hGlo hvj hη1 hη2 hη
    hmom5 (runH t₀)
  have hpsum := (runH t₀).2.1
  have hrowfin : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A * row L β A ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrow
  have hmD := HDβ
  have hwfin : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A *
      (attachmentRow L β (fun _ C => ENNReal.ofReal (normalizedVolume L β C ^ 2)) A.val) ^ 2) ≠
        ⊤ := by
    have h1 := first_fin (L := L) (β := β) hb (flowG L β) CD hG0 _
      ((hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.1.trans
        (hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.2)
    simpa only [mul_zero, pow_zero, ENNReal.ofReal_one, mul_one] using h1
  have hbd := fun A H : Auxiliary1208.Shape => marked_of_HS hL' hb
    (fun A => attachmentRow L β (fun _ C => ENNReal.ofReal (normalizedVolume L β C ^ 2)) A.val)
    (fun A C => ((hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).1 A C).1)
    (fun A C => hmD.1 A C) A H
  have havg := avg_marked (L := L) (β := β) hb
    (fun A : Finset (Fin 6 → ℤ) => Real.sqrt (volumeBiasedReal L β fun D =>
      ‖((markedBlock L β (fun _ _ _ _ => 1))^[47]) (finLift fun C : Finset (Fin 6 → ℤ) =>
        (((∑' z : Fin 6 → ℤ, (markedContactKernel L β (fun _ _ _ _ => 1) A (z +ᵥ C)).re) /
          (flowG L β ^ 2 * chiReal L β * A.card * C.card) : ℝ) : ℂ)) D‖ ^ 2))
    (fun A H : Finset (Fin 6 → ℤ) => ∑' s, Auxiliary1294.trans L β true A H s)
    (zetaReal L β * (flowG L β)⁻¹) Cm (fun _ => Real.sqrt_nonneg _)
    (fun A => fd_eq_row hb hpsum A)
    (fun A H => tsum_nonneg fun s => by rw [Auxiliary1294.trans, kr_eq hL' hb]; positivity)
    _ hwfin (fun A H => (hbd A H).2) hrowfin hpavg
  let X := Λ * Z * ENNReal.ofReal (chiReal L β)
  have htrace := trace_est i u h₁ h₂ (middle L β Z (Λ * Z)) (middle_shift _ _) (ENNReal.ofReal R)
    (ENNReal.ofReal Sx) X (Λ * Z * ENNReal.ofReal (Cm * chiReal L β))
    (fun A C => Λ * Z * ymark L β A C) hsp hrow (rate_bound hL' hb hv hη hrow)
    (fun A C B => by
      obtain ⟨h₀, h₁, h₂, _⟩ := Auxiliary2983.AlternatingMiddlePathVertexEstimates.pointwise_estimates hb hG0
        A.val C.val A.property C.property
      exact middle_sum hL' hb _ A C B (fun t => by cases t; exact h₀; exact h₁) h₂)
    (scale_avg (Λ * Z) _ (fun A C => ymark L β A C) havg)
  have htrace' := htrace.trans (combine_alt (Λ * Z) (ENNReal.ofReal Sx) (ENNReal.ofReal R)
    (chiReal L β) Cm hCm.le)
  let p := 2 / 5 - 22 * γ
  have hmain : 4 * Λ ^ 6 * (Auxiliary1294.trace L β 0 (mid L β i u (middle L β Z (Λ * Z))) /
      Auxiliary1294.unit L β) ≤ ENNReal.ofReal ((1 + Cm) * co * j ^ p) := by
    have hbase : 4 * Λ ^ 6 * ((Λ * Z * ENNReal.ofReal (chiReal L β) * ENNReal.ofReal Sx ^ 2 *
          (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) / Auxiliary1294.unit L β) ≤
        ENNReal.ofReal (co * j ^ p) := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal
        (scale_h hx hj0 hj1.le hl2 hC₀ hγ hz hξ hχ hc₀ hd₀ hR he hVlo))
      have hs : 0 < Sx := by unfold Sx; positivity
      have ef : ENNReal.ofReal (R + 200) = ENNReal.ofReal R + 200 := by
        rw [ENNReal.ofReal_add hR.le (by norm_num)]; norm_num
      change _ ≤ ENNReal.ofReal (4 * bw ^ 6 * (bw * zetaReal L β * chiReal L β * Sx ^ 2 *
        (R + 200) ^ 2 * R / _))
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb0.le, ENNReal.ofReal_pow hs.le,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ef,
        ENNReal.ofReal_ofNat]
    calc _ ≤ 4 * Λ ^ 6 * (ENNReal.ofReal (1 + Cm) * ((Λ * Z * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal Sx ^ 2 * (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) /
            Auxiliary1294.unit L β)) := by
          refine mul_le_mul_right (le_trans (ENNReal.div_le_div_right htrace' _) ?_) _
          exact le_of_eq (mul_div_assoc _ _ _)
      _ = ENNReal.ofReal (1 + Cm) * (4 * Λ ^ 6 * ((Λ * Z * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal Sx ^ 2 * (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) /
            Auxiliary1294.unit L β)) := by ring
      _ ≤ ENNReal.ofReal (1 + Cm) * ENNReal.ofReal (co * j ^ p) := mul_le_mul_right hbase _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hp : j ≤ j ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hj0 hj1.le (show p ≤ 1 by unfold p; linarith only [hγ])
  have result (t : Bool) : exposureIe L β (G k) (even 0) av (event t av i u (Λ / Z)) ≤
      ((1 + Cm) * co + (↑(2 * k : ℕ) : ℝ) * Ct) * j ^ p := by
    have hlp : 0 < j ^ p := Real.rpow_pos_of_pos hj0 _
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    refine (estimate hL' hb hx av hav hn hn' i u t Q Λ hΛ ENNReal.ofReal_ne_top).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), Finset.mul_sum]
    refine add_le_add hmain ((Finset.sum_le_sum (fun p _ => ht' p)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_assoc (↑(2 * k : ℕ) : ℝ) Ct, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hCt)) _
  have hpred := (finRotate _).symm_apply_eq.mpr (rotate_even i).symm
  simp only [labels, hpred, ENNReal.ofReal_div_of_pos hz]
  exact ⟨result false, result true⟩

end Auxiliary2702
end Z6
end
