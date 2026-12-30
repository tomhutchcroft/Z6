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
import Z6.Proofs.CatalogueHistoryUnseededAux2
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux

/-!
# Genuine small clusters on a coarse history, double mark

For two or three marks a placement either has two distinct marked positions (the second disjunct,
the seeded case) or both marks at one position; the latter is cyc:small-unseeded at the history
cutoff `γ log j / log λ`, whose threshold `λ ^ cutoff` is `j ^ γ`. The hypothesis on cluster graph
truncation is not used.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2836

set_option linter.unusedVariables false in
theorem unseeded_hist
    (h_small_cluster_seeded_cycle_and_path_on_history : (by
      exact
        ∀
            (r n : ℕ) (_ : NeZero r) (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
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
                let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
                      rootBracket L β (fun ω K =>
                        ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                          (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ a jp) * test q.val) /
                        ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ jp, a jp : ℕ) : ℤ) - 2))
                let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                        (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
                      ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                        (fun _ A _ _ => test (fun jp => A jp)))
                let rawPath := fun (a : Fin (n + 1) → ℕ) =>
                  exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
                    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
                    (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
                let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
                  if ∃ i, normalizedVolume L β (q i) < j ^ γ then 1 else 0
                let bound (d : ℕ) := ENNReal.ofReal (C * j ^ (γ / (if d = 2 then 16 else 32)))
                (∀ a : Fin r → ℕ, let d := ∑ jp, a jp
                  (d = 2 ∨ d = 3) → (∃ jp k, jp ≠ k ∧ 0 < a jp ∧ 0 < a k) →
                    cycle a small ≤ bound d) ∧
                (∀ a : Fin (n + 1) → ℕ, let d := ∑ jp, a jp
                  (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
                  rawPath a < ⊤ ∧ path n a small ≤ bound d) : Prop))
    (h_joining_pair_moments_and_power_tails_on_history_v2 : (by
      exact
        ∀ (q : ℝ) (hq : 0 ≤ q)
            (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
            (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ),
            ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
            ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
            ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
              1 + b ≤ j ^ (-K₀) →
              let Site := Fin 6 → ℤ
              let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
              (∀ β : ℝ≥0, S β →
                let G := flowG L β
                let χ := chiReal L β
                let ζ := zetaReal L β
                let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
                let ξ := corrLength L β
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
                let loss (m : ℕ) (A D : Set Site) :=
                  finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
                c₀ ≤ G ∧ flowB L β ≤ M ∧
                eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
                1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
                (∀ k : ℕ, 1 ≤ k → k ≤ J →
                  volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
                (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
                  (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                      (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
                    ∂percolationMeasure L β) ≤
                  ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
                    (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
                c₀ * j ≤ lam ∧
                lam ≤ C₀ * j ∧
                G ≤ C₀ ∧
                c₀ ≤ flowV L β ∧
                flowV L β ≤ C₀ ∧
                |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
                lossP L β < ⊤ ∧
                ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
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
              ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
                let G := flowG L β
                let χ := chiReal L β
                let d := j
                let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
                  rootBracket L β (fun ω A =>
                    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                        mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
                let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
                let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
                let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
                let nχ := G * χ / a
                let single (F : ℝ≥0∞ → ℝ≥0∞) :=
                  rootBracket L β (fun ω A =>
                    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                      (A.encard : ℝ≥0∞) *
                        ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                          ENNReal.ofReal (interaction L (x.1 - u.1)) *
                            ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
                      ENNReal.ofReal (G * χ ^ 2)
                pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
                pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
                single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
                (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
                  (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
                    Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
                    (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
                  (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
                    (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
                  let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
                    1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
                  (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
                    Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)) : Prop))
    (h_cluster_graph_truncation_bounds_on_history : (by
      exact
        ∀
            (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ jp, u jp ≠ w jp)
            (connected : ∀ i jp, Relation.ReflTransGen
              (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp)
            (deg : Fin v → ℕ) (hd : 2 ≤ ∑ i, deg i) (hd' : (∑ i, deg i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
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
                let graph := fun odd : Fin v → Bool => (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
                let lam := flowLambda L β
                let Gχ := flowG L β * chiReal L β
                let cut := γ * Real.log j / Real.log lam
                let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
                let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
                  (∃ i, j ^ (-γ) < Z (A i)) ∨
                  (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
                  ∃ jp, ENNReal.ofReal (Gχ * j ^ (-γ)) < mergeRate L (A (u jp)) (A (w jp))
                let event := fun odd => withCutoff L β (graph odd) deg cut
                  (fun _ A _ _ => if bad A then 1 else 0)
                let degree := fun i => (Finset.univ.filter fun jp => u jp = i ∨ w jp = i).card
                let onCycle := fun jp => Relation.ReflTransGen
                  (fun deg b => ∃ k, k ≠ jp ∧ ((u k = deg ∧ w k = b) ∨ (u k = b ∧ w k = deg))) (u jp) (w jp)
                let full := exposureG L β (graph (fun _ => false)) root deg
                  (withCutoff L β (graph (fun _ => false)) deg cut fun _ _ _ _ => 1)
                let rawG := exposureSum L β (graph (fun _ => false)) root
                  (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
                  (fun ω _ _ => ω none) deg (fun _ _ _ _ => 1)
                let rawJo := fun odd => exposureSum L β (graph odd) root
                  (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                    Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
                    ∀ i ∈ (graph odd).parityClass false,
                      (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
                  (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) deg
                  (fun _ _ _ _ => 1)
                rawG < ⊤ ∧
                exposureG L β (graph (fun _ => false)) root deg (event (fun _ => false)) ≤ C * j ^ P ∧
                (∀ odd, (∀ jp, odd (u jp) ≠ odd (w jp)) → (∀ i, degree i ≤ 2) →
                  rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root deg (event odd) ≤ C * j ^ P) ∧
                ((∃ jp, onCycle jp) → full ≤ C * j ^ (1 - 30 * s * γ)) ∧
                ((∀ jp, onCycle jp) → v + 1 ≤ s → full ≤ C * j ^ (1 + 1 / 2000 - 30 * s * γ)) : Prop))
    (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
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
            ((∑ i, mk i) = 4 ∨
              (((∑ i, mk i) = 2 ∨ (∑ i, mk i) = 3) ∧ ∃ i i', i ≠ i' ∧ 0 < mk i ∧ 0 < mk i') ∨
              exposureG L β g root mk small ≤ C * j ^ c) := by
  refine ⟨1, one_pos, ?_⟩
  intro γ hγ hγ₁ k hk g root mk hmk h2 h4
  refine ⟨γ / 320, by positivity, ?_⟩
  intro M
  rcases Auxiliary457.seeded_or_double mk hmk h2 with hsd | ⟨i, rfl⟩
  · refine ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK u small
    by_cases h4' : ∑ i, mk i = 4
    · exact Or.inl h4'
    · exact Or.inr (Or.inl ⟨by omega, hsd⟩)
  have hk1 : 1350 ≤ k := by have := hranks k hk; omega
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  let m := ⌈4 * (128 / γ)⌉₊
  obtain ⟨J7, hJ7, K7, hK7, C7, hC7, j7, hj7, H7⟩ :=
    h_small_cluster_seeded_cycle_and_path_on_history (2 * k) 1 inferInstance (by omega) le_rfl
      γ hγ hγ₁ K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨Cq, hCq, H9a⟩ := h_joining_pair_moments_and_power_tails_on_history_v2 (m : ℝ)
    (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨Ja, hJa, Ka, hKa, Ca, hCa, ja, hja, Ha⟩ :=
    H9a 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨Cq', hCq', H9b⟩ := h_joining_pair_moments_and_power_tails_on_history_v2
    (((2 * k - 2 + 1 : ℕ)) : ℝ) (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨Jb, hJb, Kb, hKb, Ct, hCt, jb, hjb, Hb⟩ :=
    H9b 2 (γ / 64) 1 0 two_pos (by positivity) zero_le_one le_rfl 1
  obtain ⟨Cd, hCd, Hd⟩ := double_point (2 * k) (by omega) γ hγ hγ₁ C₀ M c₀ C₀ Cq C7 Ct m
    (Nat.le_ceil _) hC₀.le hc₀ hC₀.le hCq.le hC7.le hCt.le
  refine ⟨max J7 (max Ja Jb), le_max_of_le_left hJ7, max K7 (max Ka Kb),
    lt_max_of_lt_left hK7, Cd, hCd, min j7 (min ja (min jb (1 / (C₀ + 1)))),
    ⟨lt_min hj7.1 (lt_min hja.1 (lt_min hjb.1 (by positivity))),
      (min_le_left _ _).trans_lt hj7.2⟩, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK u small
  refine Or.inr (Or.inr ?_)
  have hj7' : j < j7 := hjj.trans_le (min_le_left _ _)
  have hja' : j < ja := hjj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hjb' : j < jb :=
    hjj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjC : j < 1 / (C₀ + 1) :=
    hjj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hj1 : j < 1 := hjj.trans_le ((min_le_left _ _).trans hj7.2.le)
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hKle (K' : ℝ) (hK' : K' ≤ max K7 (max Ka Kb)) : a + K' * Real.log (1 / j) ≤ flowTime L β :=
    le_trans (by gcongr) hK
  obtain ⟨hlo, hhi, hG0, -, -, -, hM, -, -, hP, hQ, hb1, -, -, -, -, -, -, -, -, -, -, hY2, -⟩ :=
    hblock β hSβ
  have hl0 : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have hl1 : flowLambda L β < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hjC
    have : C₀ * j < 1 := by nlinarith
    exact hhi.trans_lt this
  have hthr : flowLambda L β ^ u = j ^ γ := by
    rw [Real.rpow_def_of_pos hl0, Real.rpow_def_of_pos hj]
    congr 1
    calc
      _ = (γ * Real.log j) * (Real.log (flowLambda L β) / Real.log (flowLambda L β)) := by
        ring
      _ = _ := by rw [div_self (Real.log_neg hl0 hl1).ne, mul_one, mul_comm]
  have H7' := (H7 L hL a b j hab hj hj7' hb (Auxiliary2712.block_mono (le_max_left _ _) hblock) hsmall βa
    hSa hfa β hSβ (hKle K7 (le_max_left _ _))).1
  have Ha' := Ha L hL a b j hab hj hja' hb
    (fun β' hβ' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ :=
        Auxiliary2712.block_mono ((le_max_left _ _).trans (le_max_right _ _)) hblock β' hβ'
      exact ⟨h3, h7, h9, h12, h13, fun k hk hkJ => ⟨(h16 k hk hkJ).1, (h16 k hk hkJ).2.1⟩, h25,
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
        h24, h26, h27⟩) hsmall β hSβ
    (hKle Ka ((le_max_left _ _).trans (le_max_right _ _)))
  have Hb' := Hb L hL a b j hab hj hjb' hb
    (fun β' hβ' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ :=
        Auxiliary2712.block_mono ((le_max_right _ _).trans (le_max_right _ _)) hblock β' hβ'
      exact ⟨h3, h7, h9, h12, h13, fun k hk hkJ => ⟨(h16 k hk hkJ).1, (h16 k hk hkJ).2.1⟩, h25,
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
        h24, h26, h27⟩) hsmall β hSβ
    (hKle Kb ((le_max_right _ _).trans (le_max_right _ _)))
  have hpow : j ^ (1 + 1 / 250 : ℝ) ≤ 1 := Real.rpow_le_one hj.le hj1.le (by norm_num)
  have hD := Hd L hL β hSβ.1 j hj hj1.le hb1 hlo hG0 hM hP hQ
    (hY2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₀.le hpow)))
    Ha'.1
    (fun jj hjj => by
      have hd2 : (∑ jp, markVector [0, jj] jp) = 2 := by simp [sum_markVector]
      have h := H7' (markVector [0, jj]) (Or.inl hd2)
        ⟨0, jj, Ne.symm hjj, by simp [markVector], by simp [markVector]⟩
      simpa only [hd2, ite_true] using h)
    (Hb'.2.2.2 (by positivity)) i
  refine Auxiliary457.small_genuine hSβ.1 _ (markVector [i, i])
    (mul_nonneg hCd.le (Real.rpow_nonneg hj.le _)) ?_
  rw [hthr]
  exact hD

end Auxiliary2836

end Z6
