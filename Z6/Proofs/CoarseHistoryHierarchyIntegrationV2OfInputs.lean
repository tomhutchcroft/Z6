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
import Z6.Proofs.CoarseHistoryHierarchyIntegrationV2OfInputsAux3
import Z6.Assembly.NormalizedScalarPathDeficitEquationsOnHistory
import Z6.Proofs.NormalizedSpatialPathDeficitEquationOnHistory
import Z6.Assembly.NormalizedCycleHierarchyAndCrudeBoundsOnHistory
import Z6.Assembly.FiniteRankPathDeficitCrudeBoundsOnHistory
import Z6.Proofs.PathDescentStationaryIdentities
/-! # Coarse-history normalized hierarchy integration -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- Conditional on `fixed_rank_scalar_cycle_laws_on_history_v3` and
`fixed_rank_spatial_cycle_laws_on_history_v3` (both used at rank r = R = N + 3). -/
theorem coarse_history_normalized_hierarchy_integration_v2_of_inputs
    (h_fixed_rank_scalar_cycle_laws_on_history_v3 : (∀ (r : ℕ) (_inst_r : NeZero r) (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (K₀ c₀ C₀ A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ → 1 + b ≤ j ^ (-K₀) →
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
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) / ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) / (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧ c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧ |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧ lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧ (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧ twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧ (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| + |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧ markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧ (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧ (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧ volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧ boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧ P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞, (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤ ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧ (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q) ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧ (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧ (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a → (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → (∀ i : Fin r, i ≠ 0 → cycleSum L βa r (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector [0, i])| ≤ j ^ (-A₀)) ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card → cycleSum L βa r (markVector (List.ofFn m)) < ⊤ ∧ |normalizedCycleSum L βa r (markVector (List.ofFn m))| ≤ j ^ (-A₀)) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) => normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) => normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) => if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card → |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * j ^ c) ∧ (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * j ^ c) :))
    (h_fixed_rank_spatial_cycle_laws_on_history_v3 : (∀ (K₀ c₀ C₀ A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∀ (r : ℕ) (_inst : NeZero r), 2 ≤ r → ∀ (R : ℕ) (_inst_1 : NeZero R), max r 2700 ≤ R → Even R →
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ M : ℝ, (∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ → 1 + b ≤ j ^ (-K₀) →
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
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) / ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) / (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧ c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧ |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧ lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧ (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧ twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧ (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| + |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧ markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧ (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧ (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧ volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧ boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧ P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞, (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤ ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧ (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q) ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧ (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧ (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a → (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → (∀ i : Fin r, i ≠ 0 → cycleSum L βa r (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector [0, i])| + |spatialCycleCoeff L βa r i| ≤ j ^ (-A₀)) ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card → cycleSum L βa r (markVector (List.ofFn m)) < ⊤ ∧ |normalizedCycleSum L βa r (markVector (List.ofFn m))| ≤ j ^ (-A₀)) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        ∀ i : Fin r, i ≠ 0 → |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * j ^ c₁) ∧ (∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ → 1 + b ≤ j ^ (-K₀) →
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
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) / ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) / (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧ c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧ |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧ lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧ (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧ twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧ (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| + |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧ markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧ (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧ (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧ volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧ boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧ P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞, (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤ ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧ (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q) ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧ (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧ (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) => profilePsi w ^ 2 * ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 → Integrable (fun p => profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) - (profile R i.val w : ℂ)‖ ≤ C * j ^ c₂) :))
    (N : ℕ) (hN : 2701 ≤ N) (hNodd : Odd N) (ν : ℝ) (hν : 0 < ν) (hν₁ : ν < 1)
    (K₀ c₀ C₀ A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ, ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ Csrc > (0 : ℝ),
    ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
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
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 ≤ q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ (U : Finset Site) (u : Site), u ∉ U → ∀ next : List (Bond × Bool) → Option Bond,
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
        let disc : List (Bond × Bool) → Set Site := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let cap := ⌊R⌋₊ + 1
        let queries := rangeCount L * cap
        (∀ ω m e, next (run ω m) = some e →
          e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
            (∀ x ∈ e.1, x ∉ U) ∧
            ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
        (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
        (∀ ω, next (run ω queries) = none) →
        (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
          (disc (run ω queries)).ncard < cap → disc (run ω queries) = clusterOff U ω u) →
        let p := fun β : ℝ≥0 => 1 - Real.exp (-((β : ℝ) * entryJ L))
        let ratio := fun T : List (Bond × Bool) =>
          (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ((clusterOff U ω u).encard : ℝ≥0∞) * ENNReal.ofReal (ratio (run ω queries) ^ q)
          ∂percolationMeasure L βy) ≤ ENNReal.ofReal (Csmall q) * offMoment L βy U 1 u) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
        (∀ i : Fin r, i ≠ 0 → cycleSum L βa r (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector [0, i])| + |spatialCycleCoeff L βa r i| ≤ j ^ (-A₀)) ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          cycleSum L βa r (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector (List.ofFn m))| ≤ j ^ (-A₀)) →
      (∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
        |normalizedPathDeficit L βa n| + |normalizedMarkedPathDeficit L βa n i| +
          |normalizedSecondMomentPathDeficit L βa n| + |spatialPathDeficitCoeff L βa n| ≤ j ^ (-A₀)) →
      ∀ β : ℝ≥0, S β →
        let aStar := a + K₁ * Real.log (1 / j)
        aStar ≤ flowTime L β →
        let h (x : ℝ) (n : ℕ) [NeZero n] := normalizedPathDeficit L x.toNNReal n
        let hA (x : ℝ) (n : ℕ) [NeZero n] := normalizedMarkedPathDeficit L x.toNNReal n
        let hK (x : ℝ) (n : ℕ) [NeZero n] := normalizedSecondMomentPathDeficit L x.toNNReal n
        let hξ (x : ℝ) (n : ℕ) [NeZero n] := spatialPathDeficitCoeff L x.toNNReal n
        let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector [0, i])
        let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
        let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
        let lam := flowLambda L β
        let θ (r : ℕ) := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        (∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
          |θ (n + 1)| + |vRate L β| + |uRate L β| ≤ C * j ∧
          ∀ i : Fin n,
            let next := (n : ℝ) + 2
            let splitA := ((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc
            let e := timeDeriv L (fun x => h x n) β + (n : ℝ) * h β n -
              (next * h β (n + 1) + c₂ β (n + 2) 1)
            let eA := timeDeriv L (fun x => hA x n i) β + ((n : ℝ) + 1) * hA β n i -
              (splitA + c₃ β (n + 2) ![0, 1, i.succ.succ])
            let eK := timeDeriv L (fun x => hK x n) β + ((n : ℝ) + 1) * hK β n -
              (next * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) + c₃ β (n + 2) ![0, 1, 1] + h β n)
            let eξ := timeDeriv L (fun x => hξ x n) β + ((n : ℝ) + 1) * hξ β n -
              (next * hξ β (n + 1) + cξ β (n + 2) 1 + 2 * h β n)
            DifferentiableAt ℝ (fun x => h x n) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hA x n i) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hK x n) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hξ x n) (β : ℝ) ∧
            |h β n| + |hA β n i| + |hK β n| + |hξ β n| ≤ Csrc * j ^ (-ν) ∧
            |e| + |eA| + |eK| + |eξ| ≤ Csrc * j ^ c) ∧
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
            |c₃ β r m| ≤ Csrc * j ^ (-ν) ∧ |e| ≤ Csrc * j ^ c) ∧
        let error := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
          (∀ i : Fin r, i ≠ 0 →
            |c₂ β r i - cycleConst r| + |cξ β r i - spatialCycleConst r i.val| ≤ error) ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let target := if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
            |c₃ β r m - target| ≤ error) ∧
        letI : NeZero N := ⟨by omega⟩
        let eH (x : ℝ) (n : ℕ) [NeZero n] := h x n - cycleConst (n + 1)
        let eA (x : ℝ) (n : ℕ) [NeZero n] (i : Fin n) := hA x n i - cycleConst (n + 2)
        let eK (x : ℝ) (n : ℕ) [NeZero n] :=
          hK x n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eSpatial (x : ℝ) (n : ℕ) [NeZero n] :=
          hξ x n - (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        let QH (n : ℕ) := (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))
        let QA (n : ℕ) :=
          ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        let QK (n : ℕ) := ((N : ℝ) + 1) / ((n : ℝ) + 1)
        ∀ B ≥ (0 : ℝ),
          (∀ β' : ℝ≥0, S β' → aStar ≤ flowTime L β' → flowTime L β' ≤ flowTime L β →
            ∀ i : Fin N,
              max (max |eH β' N| |eA β' N i|) (max |eK β' N| |eSpatial β' N|) ≤ B) →
          ∀ (n : ℕ) [NeZero n], n ≤ N →
            |eH β n| ≤ QH n * B + error ∧
            (∀ i : Fin n, |eA β n i| ≤ QA n * B + error) ∧
            |eK β n| ≤ QK n * B +
              (∑ r ∈ Finset.Ico n N, (2 * QA (r + 1) + QH r) * B) / ((n : ℝ) + 1) + error ∧
            |eSpatial β n| ≤ QK n * B +
              (∑ r ∈ Finset.Ico n N, 2 * QH r * B) / ((n : ℝ) + 1) + error := by
  have hN3 : 2 ≤ N + 3 := by omega
  have hR3 : max (N + 3) 2700 ≤ N + 3 := by omega
  have hEv : Even (N + 3) := by
    obtain ⟨k, hk⟩ := hNodd
    exact ⟨k + 2, by omega⟩
  obtain ⟨c₁, hc₁, H₁⟩ := normalized_scalar_path_deficit_equations_on_history (N + 2) K₀ c₀ C₀
    hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  obtain ⟨c₂, hc₂, H₂⟩ := normalized_spatial_path_deficit_equation_on_history (N + 2) K₀ c₀ C₀
    hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  have H₃ := finite_rank_path_deficit_crude_bounds_on_history N ν hν K₀ c₀ C₀ hK₀ hc₀ hC₀
    Cmom Cpair Csmall Cpiv
  obtain ⟨c₄, hc₄, H₄⟩ := normalized_cycle_hierarchy_and_crude_bounds_on_history N ν hν K₀ c₀ C₀
    hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  -- the scalar cycle laws at r = R = N + 3 (used for the two- and three-mark boundary laws)
  obtain ⟨c₅, hc₅, H₅⟩ := h_fixed_rank_scalar_cycle_laws_on_history_v3 (N + 3) inferInstance hN3
    (N + 3) hR3 hEv K₀ c₀ C₀ A₀ hK₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv
  -- the spatial cycle laws at r = R = N + 3 (used for the spatial boundary law)
  obtain ⟨c₆, hc₆, _c₇, _hc₇, H₆⟩ := h_fixed_rank_spatial_cycle_laws_on_history_v3 K₀ c₀ C₀ A₀ hK₀ hc₀
    hC₀ hA₀ Cmom Cpair Csmall Cpiv (N + 3) inferInstance hN3 (N + 3) inferInstance hR3 hEv
  have hν' : 0 < 1 - ν := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (min c₁ c₂) (1 - ν)) (min c₄ (min c₅ c₆)) := ⟨_, rfl⟩
  have hcpos : 0 < c := hc ▸ lt_min (lt_min (lt_min hc₁ hc₂) hν') (lt_min hc₄ (lt_min hc₅ hc₆))
  have hcr : c ≤ min (min c₁ c₂) (1 - ν) := hc ▸ min_le_left _ _
  have hc4 : c ≤ c₄ := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc5 : c ≤ c₅ := hc ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc6 : c ≤ c₆ := hc ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hcpos, fun M => ?_⟩
  obtain ⟨J₁, hJ₁, K₁, hK₁, C₁, hC₁, j₁, hj₁, H₁⟩ := H₁ M
  obtain ⟨J₂, hJ₂, K₂, hK₂, C₂, hC₂, j₂, hj₂, H₂⟩ := H₂ M
  obtain ⟨J₃, hJ₃, K₃, hK₃, C₃, hC₃, j₃, hj₃, H₃⟩ := H₃ M
  obtain ⟨J₄, hJ₄, K₄, hK₄, S₄, hS₄, C₄, hC₄, j₄, hj₄, H₄⟩ := H₄ M
  obtain ⟨J₅, hJ₅, K₅, hK₅, C₅, hC₅, j₅, hj₅, H₅⟩ := H₅ M
  obtain ⟨J₆, hJ₆, K₆, hK₆, C₆, hC₆, j₆, hj₆, H₆⟩ := (H₆ M).1
  obtain ⟨Cr, hCr⟩ : ∃ x : ℝ, x = ((N : ℝ) + 3) * C₀ := ⟨_, rfl⟩
  have hCrpos : 0 < Cr := hCr ▸ by positivity
  obtain ⟨Dp, hDp⟩ : ∃ x : ℝ, x = 4 * C₃ + (C₁ + C₂) := ⟨_, rfl⟩
  have hDppos : 0 < Dp := hDp ▸ by positivity
  have hA : 0 < 4 * Dp + 16 * Cr * Dp := by positivity
  obtain ⟨Csrc, hCsrc⟩ : ∃ x : ℝ, x = 4 * C₃ + (4 * Dp + 16 * Cr * Dp) + S₄ + C₅ + C₆ := ⟨_, rfl⟩
  have hCsrcpos : 0 < Csrc := hCsrc ▸ by positivity
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = Cr + |Auxiliary2843.cycleScale N Csrc ν| + 1 := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸ by positivity
  have hCD : ((N : ℝ) + 3) * C₀ ≤ D := by
    rw [← hCr, hD]
    linarith only [abs_nonneg (Auxiliary2843.cycleScale N Csrc ν)]
  have hDs : Auxiliary2843.cycleScale N Csrc ν ≤ D := by
    rw [hD]
    linarith only [le_abs_self (Auxiliary2843.cycleScale N Csrc ν), hCrpos]
  have htot : 0 < Auxiliary2843.total N Csrc D ν :=
    hDpos.trans_le (Auxiliary2843.total_le N hCsrcpos.le hDpos.le hν.le)
  have hj₀ : min (min (min j₁ j₂) (min j₃ j₄)) (min j₅ j₆) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (lt_min (lt_min hj₁.1 hj₂.1) (lt_min hj₃.1 hj₄.1)) (lt_min hj₅.1 hj₆.1),
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt hj₆.2)⟩
  refine ⟨J₁ + J₂ + J₃ + J₄ + J₅ + J₆, by omega, K₁ + K₂ + K₃ + K₄ + K₅ + K₆, by positivity,
    Csrc, hCsrcpos, Auxiliary2843.total N Csrc D ν, htot, _, hj₀, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hhist hsm1 hsm2 βa hβa hta hst _hpath β hβ aStar hβs
  have hF : Auxiliary2843.Full L a b j M (J₁ + J₂ + J₃ + J₄ + J₅ + J₆) c₀ C₀ Cmom Cpair Cpiv := hhist
  have hj1 : j < 1 := hjj.trans hj₀.2
  have hjm1 : j < j₁ := hjj.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hjm2 : j < j₂ := hjj.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hjm3 : j < j₃ := hjj.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjm4 : j < j₄ := hjj.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hjm5 : j < j₅ := hjj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hjm6 : j < j₆ := hjj.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : 0 < Real.log (1 / j) := Real.log_pos (one_lt_one_div hj hj1)
  have hK (k : ℝ) (hk : k ≤ K₁ + K₂ + K₃ + K₄ + K₅ + K₆) (y : ℝ≥0) (hy : aStar ≤ flowTime L y) :
      a + k * Real.log (1 / j) ≤ flowTime L y :=
    le_trans (show a + k * Real.log (1 / j) ≤ a + (K₁ + K₂ + K₃ + K₄ + K₅ + K₆) * Real.log (1 / j) by
      linarith only [mul_le_mul_of_nonneg_right hk hlog.le]) hy
  have hstart : a < aStar := lt_add_of_pos_right a (mul_pos (by positivity) hlog)
  have hst5 : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
      (∀ i : Fin r, i ≠ 0 → cycleSum L βa r (markVector [0, i]) < ⊤ ∧
        |normalizedCycleSum L βa r (markVector [0, i])| ≤ j ^ (-A₀)) ∧
      ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        cycleSum L βa r (markVector (List.ofFn m)) < ⊤ ∧
        |normalizedCycleSum L βa r (markVector (List.ofFn m))| ≤ j ^ (-A₀) := by
    intro r _ h1 h2
    obtain ⟨p, q⟩ := hst r h1 h2
    exact ⟨fun i hi => ⟨(p i hi).1, (le_add_of_nonneg_right (abs_nonneg _)).trans (p i hi).2⟩, q⟩
  have hdata : ∀ y : ℝ≥0, Auxiliary2843.OnHistory L a b y → aStar ≤ flowTime L y →
      Auxiliary2843.Raw L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      Auxiliary2843.CycleRows L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      Auxiliary2843.AtRank L (N + 3) y (Csrc * j ^ c) (Csrc * j ^ c) := by
    intro y hy hyt
    have r1 := H₁ L hL a b j hab hj hjm1 hb (hF.mono (J' := J₁) (by omega)) hsm1 hsm2 y hy
      (hK K₁ (by linarith) y hyt)
    have r2 := H₂ L hL a b j hab hj hjm2 hb (hF.mono (J' := J₂) (by omega)) hsm1 hsm2 y hy
      (hK K₂ (by linarith) y hyt)
    have r3 := H₃ L hL a b j hab hj hjm3 hb (hF.mono (J' := J₃) (by omega)) hsm1 hsm2 y hy
      (hK K₃ (by linarith) y hyt)
    have r4 := H₄ L hL a b j hab hj hjm4 hb (hF.small (J' := J₄) (by omega)) hsm1 βa hβa hta y hy
      (hK K₄ (by linarith) y hyt)
    have r5 := H₅ L hL a b j hab hj hjm5 hb (hF.small (J' := J₅) (by omega)) hsm1 βa hβa hta
      hst5 y hy (hK K₅ (by linarith) y hyt)
    have r6 := H₆ L hL a b j hab hj hjm6 hb (hF.small (J' := J₆) (by omega)) hsm1 βa hβa hta
      hst y hy (hK K₆ (by linarith) y hyt)
    have hrate := fun (r : ℕ) (hr : r ≤ N + 3) =>
      Auxiliary2843.rate_bound (L := L) (x := (y : ℝ)) hr hj hCr.ge (hF.pos hc₀ y hy).2
    have hpw := Real.rpow_nonneg hj.le (-ν)
    refine ⟨Auxiliary2843.raw_of_inputs hj hj1.le hCrpos hDppos hC₁.le hC₂.le hrate
      (by linarith only [hDp, hC₁, hC₂]) (by linarith only [hDp, hC₃])
      (mul_le_mul_of_nonneg_right (by linarith only [hCsrc, hA, hS₄, hC₅, hC₆]) hpw)
      (Auxiliary2843.pow_scale hj hj1.le hA.le (by linarith only [hCsrc, hC₃, hS₄, hC₅, hC₆]) hcr)
      r1 r2 r3, ?_, ?_⟩
    · exact Auxiliary2843.cycleRows_of_input
        (mul_le_mul_of_nonneg_right (by linarith only [hCsrc, hA, hC₃, hC₅, hC₆]) hpw)
        (Auxiliary2843.pow_scale hj hj1.le hS₄.le (by linarith only [hCsrc, hA, hC₃, hC₅, hC₆]) hc4) r4
    · have h5 := Auxiliary2843.pow_scale hj hj1.le hC₅.le
        (show C₅ ≤ Csrc by linarith only [hCsrc, hA, hC₃, hS₄, hC₆]) hc5
      have h6 := Auxiliary2843.pow_scale hj hj1.le hC₆.le
        (show C₆ ≤ Csrc by linarith only [hCsrc, hA, hC₃, hS₄, hC₅]) hc6
      exact Auxiliary2843.atRank_of_inputs hN3 (fun i hi m hm => (r5.1 i hi m hm).trans h5)
        (fun i hi => (r6 i hi).trans h6)
  exact Auxiliary2843.integrate hN hν hj hj1.le hCsrcpos hDpos hCD hDs
    (fun n hn => path_descent_stationary_identities n hn) βa hβa hta hstart
    (fun y hy => (hF.pos hc₀ y hy).1) (fun y hy => (hF.pos hc₀ y hy).2) hdata β hβ hβs

end Z6
