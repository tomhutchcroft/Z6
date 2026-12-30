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
import Z6.Proofs.CatalogueHistoryDeletionAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux5
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux6

/-! # Deletion error of the catalogue on a coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2841

set_option linter.unusedVariables false in

theorem deletion_hist
    (h_individual_open_path_laws_on_history : (by
      exact
        ∀
            (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
            (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
            (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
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
                let lam := flowLambda L β
                ∀ oddStart : Bool,
                let g := ContactGraph.path n oddStart
                let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
                let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
                let marks : Option (Fin g.n) → Fin g.n → ℕ :=
                  fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
                let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
                let c := min (Γ / 32) (2e-5 / 4)
                let cut := Γ * Real.log j / Real.log lam
                let mass := fun jp => exposureG L β g root (marks jp) (fun _ _ _ _ => 1)
                let cutoffMass := fun jp =>
                  exposureG L β g root (marks jp) (withCutoff L β g (marks jp) cut (fun _ _ _ _ => 1))
                let loss := fun jp => exposureIe L β g root (marks jp) (fun _ _ _ _ => 1) -
                    exposureIall L β g root (marks jp) (fun _ _ _ _ => 1)
                (∀ jp : Fin g.n, |mass none - 1| + |mass (some jp) - 1| ≤ C * j ^ c ∧
                  |cutoffMass none - 1| + |cutoffMass (some jp) - 1| ≤ C * j ^ c) ∧
                (∀ jp : Option (Fin g.n), (∀ i, jp = some i → g.odd i = true) →
                  0 ≤ loss jp ∧ loss jp ≤ C * j ^ c) : Prop))
    (h_alternating_cycle_local_path_test_bound_on_history : (by
      exact
        ∀
            (k q : ℕ) (hq : Even q) (hk : max 1424 (q + 896) ≤ 2 * k) (ν : ℝ) (hν : 0 < ν)
            (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
            (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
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
                ∀ start : Fin g.n, g.odd start = false →
                let p := ContactGraph.path q false
                let pRoot : Fin p.n := ⟨0, Nat.zero_lt_succ q⟩
                let embed := fun (i : Fin p.n) =>
                  (⟨(start.val + i.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.n)
                let edge := fun (e : Fin p.m) =>
                  (⟨(start.val + e.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.m)
                ∀ F : ((i : {i : Fin p.n // p.odd i = true}) → Bond → Bool) →
                    (Fin p.n → Finset (Fin 6 → ℤ)) → (Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞,
                  (∀ η A ℓ, F η A ℓ ≤ 1) →
                  (∀ A ℓ, Measurable fun η => F η A ℓ) →
                  (∀ (z : Fin 6 → ℤ) η A ℓ, F η A ℓ =
                    F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
                      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))) →
                let internal := fun (A : Finset (Fin 6 → ℤ)) (η : Bond → Bool) (e : Bond) =>
                  if ∀ x ∈ e.val, x ∈ A then η e else false
                let aF := exposureIe L β p pRoot (markVector [pRoot, Fin.last q])
                  (fun η A ℓ _ => F (fun i => internal (A i) (η i)) A ℓ)
                exposureIe L β g root a (fun η A ℓ _ =>
                  F (fun i => internal (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) ≤
                  C * (j + j ^ (-4 * ν) * (Real.sqrt aF + j ^ (2e-6 : ℝ))) : Prop))
    (h_alternating_cycle_separated_path_intersection_on_history : (by
      exact
        ∀
            (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 0 < γ) (hγmax : γ ≤ 1 / 100)
            (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
            (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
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
                  C * j ^ (2 / 5 - 22 * γ)) : Prop))
    (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (h_alt : ∃ γ₁ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (k : ℕ) (hk : k ∈ ranks),
      let g := ContactGraph.cycle k
      let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
      ∀ (mk : Fin g.n → ℕ), (∀ i, mk i ≤ 2) → 2 ≤ ∑ i, mk i → (∑ i, mk i) ≤ 4 →
      ∃ c > (0 : ℝ), ∀ M : ℝ,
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
            let u := γ * Real.log j / Real.log (flowLambda L β)
            let small : LabelledTest g mk :=
              fun _ A _ _ => if cutoffWeight L β g u A = 0 then 1 else 0
            exposureIe L β g root mk small ≤ C * j ^ c) :
    ∃ γ₁ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (k : ℕ) (hk : k ∈ ranks),
      let g := ContactGraph.cycle k
      let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
      ∀ (mk : Fin g.n → ℕ), (∀ i, mk i ≤ 2) → 2 ≤ ∑ i, mk i → (∑ i, mk i) ≤ 4 →
      ∃ c > (0 : ℝ), ∀ M : ℝ,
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
            let u := γ * Real.log j / Real.log (flowLambda L β)
            let small : LabelledTest g mk :=
              fun _ A _ _ => if cutoffWeight L β g u A = 0 then 1 else 0
            deletionError L β g root mk u ≤ C * j ^ c := by
  obtain ⟨γa, hγa, hA⟩ := h_alt
  have hcP : (0 : ℝ) < min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4) / 2 := by norm_num
  refine ⟨min (9 * γa / 8) (min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4) / 2),
    lt_min (by positivity) hcP, ?_⟩
  intro γ hγ hγ₁ k hk g root mk hm1 hm2 hm4
  have hγc : γ ≤ min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4) / 2 :=
    hγ₁.trans (min_le_right _ _)
  have hγ' : γ ≤ 2e-6 := hγc.trans (by norm_num)
  have hγ100 : γ ≤ 1 / 100 := by linarith
  have h89 : 8 * γ / 9 ≤ γa := by
    have := hγ₁.trans (min_le_left _ _)
    linarith
  have hk27 : 2700 ≤ 2 * k := hranks k hk
  obtain ⟨ca, hca, hAM⟩ := hA (8 * γ / 9) (by positivity) h89 k hk mk hm1 hm2 hm4
  obtain ⟨j₄, hj₄, h4⟩ := small_scale hγ
  refine ⟨min ca (γ / 9), lt_min hca (by positivity), ?_⟩
  intro M
  obtain ⟨J₁, hJ₁, K₁₁, hK₁₁, C₁, hC₁, j₁, hj₁, hP₁⟩ := hAM M
  obtain ⟨J₂, hJ₂, K₁₂, hK₁₂, C₂, hC₂, j₂, hj₂, hP₂⟩ := Auxiliary2712.near_charge_on_history
    h_individual_open_path_laws_on_history h_alternating_cycle_local_path_test_bound_on_history
    K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv k hk27 γ hγ hγc M
  obtain ⟨J₃, hJ₃, K₁₃, hK₁₃, C₃, hC₃, j₃, hj₃, hP₃⟩ := Auxiliary2712.far_charge_on_history
    h_alternating_cycle_separated_path_intersection_on_history
    K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv k hk27 γ hγ hγ100 M
  refine ⟨max J₁ (max J₂ J₃), hJ₁.trans (le_max_left _ _), max K₁₁ (max K₁₂ K₁₃),
    hK₁₁.trans_le (le_max_left _ _),
    Fintype.card (Option (Fin (2 * k) × Bool)) * (C₁ + C₂ + ((2 * k : ℕ) : ℝ) * C₃),
    by positivity, min (min j₁ j₂) (min j₃ (min j₄ (1 / (C₀ + 1)))),
    ⟨lt_min (lt_min hj₁.1 hj₂.1) (lt_min hj₃.1 (lt_min hj₄.1 (by positivity))),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hj₁.2⟩, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK u small
  have hjm1 : j < j₁ := hjj.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hjm2 : j < j₂ := hjj.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hjm3 : j < j₃ := hjj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hjm4 : j < j₄ :=
    hjj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjC : j < 1 / (C₀ + 1) :=
    hjj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hj1 : j < 1 := hjm1.trans hj₁.2
  rw [lt_div_iff₀ (by positivity)] at hjC
  have hlog : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj]; linarith)
  have hKt (Ki : ℝ) (hKi : Ki ≤ max K₁₁ (max K₁₂ K₁₃)) :
      a + Ki * Real.log (1 / j) ≤ flowTime L β :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hKi hlog.le) a).trans hK
  obtain ⟨hlo, hhi, -⟩ := hblock β hSβ
  have hl0 : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have hl1 : flowLambda L β < 1 := by
    have : C₀ * j < 1 := by nlinarith
    exact hhi.trans_lt this
  have hs := hP₁ L hL a b j hab hj hjm1 hb (Auxiliary2712.block_mono (le_max_left _ _) hblock) hsmall
    βa hSa hfa β hSβ (hKt K₁₁ (le_max_left _ _))
  have hn := hP₂ L hL a b j hab hj hjm2 hb
    (Auxiliary2712.block_mono ((le_max_left _ _).trans (le_max_right _ _)) hblock) hsmall βa hSa hfa
    β hSβ (hKt K₁₂ ((le_max_left _ _).trans (le_max_right _ _))) mk hm1 hm2 hm4
  have hf := hP₃ L hL a b j hab hj hjm3 hb
    (Auxiliary2712.block_mono ((le_max_right _ _).trans (le_max_right _ _)) hblock) hsmall βa hSa hfa
    β hSβ (hKt K₁₃ ((le_max_right _ _).trans (le_max_right _ _))) mk hm1 hm2 hm4
  exact point (by omega) mk hSβ.1 hj hj1 hl0 hl1 hγ hγ' (h4 j hj hjm4) hC₁.le hC₂.le hC₃ hs
    (fun jp hjp => (hn.2.2 jp hjp).1.trans (hn.2.2 jp hjp).2)
    (fun jp hjp => ⟨_, _, hf jp hjp⟩)

end Auxiliary2841

end Z6
