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
import Z6.Proofs.CatalogueHistoryBoundary
import Z6.Proofs.CatalogueHistoryDeletion
import Z6.Proofs.CatalogueHistoryAlternating
import Z6.Proofs.CatalogueHistoryFourMark
import Z6.Proofs.CatalogueHistorySeedScale
import Z6.Proofs.CatalogueHistoryUnseeded
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux2
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux3
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux4
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsV2Aux

/-! # Finite decorated-cycle catalogue on a coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in

theorem finite_decorated_cycle_catalogue_bounds_on_history_v2_of_inputs_v2
    (h_alternating_marked_trace_profiles_on_history_v2 : (by
      exact
        ∀ (m : ℕ) (_ : NeZero m)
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
                let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
                let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
                  percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
                let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
                let graph := ContactGraph.cycle m
                let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
                let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
                let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
                  if graph.odd i then b (half i) else a (half i)
                let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
                  alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
                let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
                  exposureSum L β graph root
                    (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
                      clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
                      else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
                    (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
                      else ω (some i)) (fun _ => 0)
                    (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
                      (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
                      else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
                let w := fun θ : UnitAddTorus (Fin 6) =>
                  WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
                    ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
                let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
                  (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
                    UnitAddTorus (Fin 6))
                let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
                  normalizedMark L β θ A.val
                let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
                  (fun η _ x y => (test (pivotalDist η x y) : ℂ))
                let me := fun θ test => clusterInner L β (normalizedMark L β θ)
                  (tested test (normalizedMark L β θ))
                let integrand := fun θ test (ω : Bond → Bool) =>
                  let A := cluster ω 0
                  ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
                    tested test (normalizedMark L β θ) A
                let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
                let Ω₀ := j ^ (-0.000001 : ℝ)
                let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
                let err := fun (ε : ℝ) => C * (ε + j ^ (0.000002 : ℝ))
                (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
                  let n := ∑ j, (a j + b j)
                  (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
                  (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
                  (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
                  ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
                    0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
                    (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
                      ‖me θ (test j) -
                        ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
                    let model := fun z => profilePsi z ^ (2 * m) *
                      (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
                      ∏ j ∈ J, profile j z
                    let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
                    (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
                    Integrable model omegaMeasure ∧ I < ⊤ ∧
                    |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
                    ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
                      (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
                      let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
                      let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                        (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                        (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
                      let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
                      IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
                      |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
                      ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
                (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
                  (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
                  let test := fun j => if j = l then f else fun _ => 1
                  let bound := ENNReal.ofReal C * ((∑' A, prob A * f A) + ENNReal.ofReal
                    (j ^ (0.000002 : ℝ)))
                  mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
                    mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound) : Prop))
    (h_alternating_volume_block_hilbert_schmidt_on_history : (by
      exact
        ∀
            (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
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
                  first ≤ second ∧ second ≤ ENNReal.ofReal (C * G ^ (-(3 : ℤ))) : Prop))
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
    (h_odd_first_path_shared_boundary_bound_on_history : (by
      exact
        ∀
            (n : ℕ) (hn : 2 ≤ n) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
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
                let G := flowG L β
                let cut := Γ * Real.log j / Real.log lam
                ∀ oddStart : Bool,
                let g := ContactGraph.path n oddStart
                let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
                let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
                let marks : Option (Fin g.n) → Fin g.n → ℕ :=
                  fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
                ∀ jp : Option (Fin g.n),
                  boundaryError L β g root (marks jp) cut ≤
                    C * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G : Prop))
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
    (h_scale_window_comparisons_on_history : (by
      exact
        ∀
            (W : ℝ) (hW : 0 ≤ W)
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
                (∀ βs : ℝ≥0, βs ≤ β →
                  flowTime L β - flowTime L βs ≤ W * Real.log (1 / j) →
                  let ε := C * j * Real.log (1 / j)
                  let h := flowTime L β - flowTime L βs
                  S βs ∧
                  flowLambda L βs ≤ 2 * flowLambda L β ∧
                  |flowG L βs / flowG L β - 1| ≤ ε ∧
                  |xiSqReal L βs / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε ∧
                  |zetaReal L βs / (zetaReal L β * Real.exp (-2 * h)) - 1| ≤ ε) ∧
                (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
                (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j ∧
                lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j : Prop))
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
    (h_odd_first_path_subpath_bound_on_history : (

        ∀
            (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (Γ P : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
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
                let cut := Γ * Real.log j / Real.log lam
                ∀ oddStart : Bool,
                let g := ContactGraph.path n oddStart
                let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
                let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
                  have hi := i.isLt
                  change i.val < s + 1 at hi
                  change u + i.val < n + 1
                  omega⟩
                let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
                  have he := e.isLt
                  change e.val < s at he
                  change u + e.val < n
                  omega⟩
                ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
                  2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
                  (∀ i, i ∉ Set.range embed → a i = 0) →
                ∀ ha : (∀ jp, a (embed jp) = aQ jp),
                ∀ Φ : LabelledTest q aQ,
                  (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
                  (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
                  (∀ η A A' ℓ v,
                    (∀ jp, q.odd jp = true → A jp = A' jp) →
                    (∀ jp, q.odd jp = false → A jp ⊆ A' jp) →
                    Φ η A ℓ v ≤ Φ η A' ℓ v) →
                let test : LabelledTest q aQ := fun η A ℓ v =>
                  Φ (fun jp e => if q.odd jp = true ∧ (∀ x ∈ e.val, x ∈ A jp) then η jp e else false) A ℓ v
                let lifted : LabelledTest g a := fun η A ℓ v =>
                  test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
                    (fun jp t => v (embed jp) (Fin.cast (ha jp).symm t))
                let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
                    (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
                    (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
                  H η A ℓ v = H (fun jp => shiftConfig z (η jp)) (fun jp => (A jp).image (· + z))
                    (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun jp k => v jp k + z)
                (q.odd root = true ∨ Inv test) →
                exposureJo L β g (embed root) a (withCutoff L β g a cut lifted) ≤
                  j ^ (-5 * Γ * ((n : ℝ) - s)) *
                    exposureJo L β q root aQ (withCutoff L β q aQ cut test) + C * j ^ P : Prop))
    (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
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
        let lam := flowLambda L β
        let cutoff := γ * Real.log j / Real.log lam
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g cutoff A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * j ^ c ∧
        exposureIe L β g root a small ≤ C * j ^ c ∧
        identificationError L β g root a cutoff ≤ C * j ^ c ∧
        boundaryError L β g root a cutoff ≤ C * j ^ c ∧
        deletionError L β g root a cutoff ≤ C * j ^ c ∧
        exposureIe L β g root a one - C * j ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * j ^ c := by
  have h_seed := Auxiliary2837.seed_scale_hist h_scale_window_comparisons_on_history ranks hranks K₀ c₀
    C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  have h_alt := Auxiliary2838.alternating_hist h_alternating_marked_trace_profiles_on_history_v2
    h_alternating_volume_block_hilbert_schmidt_on_history ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom
    Cpair Csmall Cpiv h_seed
  have h_del := Auxiliary2841.deletion_hist h_individual_open_path_laws_on_history
    h_alternating_cycle_local_path_test_bound_on_history
    h_alternating_cycle_separated_path_intersection_on_history ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀
    Cmom Cpair Csmall Cpiv h_alt
  have h_un := Auxiliary2836.unseeded_hist h_small_cluster_seeded_cycle_and_path_on_history
    h_joining_pair_moments_and_power_tails_on_history_v2
    h_cluster_graph_truncation_bounds_on_history ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair
    Csmall Cpiv
  have h_bd := Auxiliary2840.boundary_hist h_odd_first_path_shared_boundary_bound_on_history
    h_scale_window_comparisons_on_history h_cluster_graph_truncation_bounds_on_history
    h_odd_first_path_subpath_bound_on_history ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall
    Cpiv
  have h_four := Auxiliary2839.four_mark_hist h_joining_pair_moments_and_power_tails_on_history_v2
    h_cluster_graph_truncation_bounds_on_history ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair
    Csmall Cpiv (by
      obtain ⟨γB, hγB, hB⟩ := h_bd
      obtain ⟨γ₂, hγ₂, hγ₂s, hγ₂k⟩ := Auxiliary457.cutoff_range ranks hranks 1 one_pos
      refine ⟨min γB γ₂, lt_min hγB hγ₂, ?_⟩
      intro γ hγ hγ₀ k hk g root mk hm1 hm2 hm3
      have hγ1 : γ ≤ γB := hγ₀.trans (min_le_left _ _)
      have hγ2 : γ ≤ γ₂ := hγ₀.trans (min_le_right _ _)
      have hNZ : NeZero k := ⟨by have := hranks k hk; omega⟩
      obtain ⟨cB, hcB, hBk⟩ := hB γ hγ hγ1 k hk mk hm1 hm2 hm3
      refine ⟨min cB (min (1 / 4000) (γ / 32)),
        lt_min hcB (lt_min (by norm_num) (by positivity)), ?_⟩
      intro M
      obtain ⟨J, hJ, K, hKp, C, hCp, j₀, hj₀,
        witness0, witness1, witness2⟩ :=
        Auxiliary2961.comb3 (hBk M)
          (Auxiliary2712.identification_on_history h_cluster_graph_truncation_bounds_on_history K₀ c₀ C₀
            hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv k γ hγ (hγ2.trans (hγ₂k k hk).1) M)
          (Auxiliary2712.seeded_small_on_history h_small_cluster_seeded_cycle_and_path_on_history K₀ c₀ C₀
            hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv k (by have := hranks k hk; omega) γ hγ
            (hγ2.trans hγ₂s) M)
      obtain ⟨Jb, hJb, Kb, hKb0, hKb, Cb, hCb0, hCb, jb, hjb, hPb⟩ := witness0
      obtain ⟨Ji, hJi, Ki, hKi0, hKi, Ci, hCi0, hCi, ji, hji, hPi⟩ := witness1
      obtain ⟨Js, hJs, Ks, hKs0, hKs, Cs, hCs0, hCs, js, hjs, hPs⟩ := witness2
      refine ⟨J, hJ, K, hKp, C, hCp, j₀, hj₀, ?_⟩
      intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hKt u small
      have hj1 : j < 1 := hjj.trans hj₀.2
      have HB := hPb L hL a b j hab hj (hjj.trans_le hjb) hb (Auxiliary2712.block_mono hJb hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKb hKt)
      by_cases h3 : (∑ i, mk i) = 3
      · right
        have h23 : (∑ i, mk i) = 2 ∨ (∑ i, mk i) = 3 := Or.inr h3
        have HI := hPi L hL a b j hab hj (hjj.trans_le hji) hb (Auxiliary2712.block_mono hJi hblock)
          hsmall βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKi hKt)
        have HS := hPs L hL a b j hab hj (hjj.trans_le hjs) hb (Auxiliary2712.block_mono hJs hblock)
          hsmall βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKs hKt)
        refine ⟨?_, ?_, ?_⟩
        · exact Auxiliary2961.lift hj hj1 hCs hCs0.le ((min_le_right _ _).trans (min_le_right _ _))
            (HS mk h23 (Auxiliary2961.two_positions mk hm1 h3))
        · exact Auxiliary2961.lift hj hj1 hCi hCi0.le ((min_le_right _ _).trans (min_le_left _ _))
            (HI mk root h23)
        · rcases HB with h4 | hbd
          · have h4' : (∑ i, mk i) = 4 := h4
            omega
          · exact Auxiliary2961.lift hj hj1 hCb hCb0.le (min_le_left _ _) hbd
      · exact Or.inl h3)
  exact Auxiliary2712.catalogue_of_parts ranks hranks K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
    (fun k _ γ hγ hγ' => Auxiliary2712.identification_on_history
      h_cluster_graph_truncation_bounds_on_history K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
      k γ hγ hγ')
    (fun k _ hk2 γ hγ hγ₁ => Auxiliary2712.seeded_small_on_history
      h_small_cluster_seeded_cycle_and_path_on_history K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall
      Cpiv k hk2 γ hγ hγ₁)
    (by
      obtain ⟨γU, hγU, hU⟩ := h_un
      obtain ⟨γA, hγA, hA⟩ := h_alt
      obtain ⟨γF, hγF, hF⟩ := h_four
      obtain ⟨γB, hγB, hB⟩ := h_bd
      obtain ⟨γD, hγD, hD⟩ := h_del
      refine ⟨min (min γU γA) (min γF (min γB γD)),
        lt_min (lt_min hγU hγA) (lt_min hγF (lt_min hγB hγD)), ?_⟩
      intro γ hγ hγ₀ k hk g root mk hm1 hm2 hm3
      have hγU' : γ ≤ γU := (hγ₀.trans (min_le_left _ _)).trans (min_le_left _ _)
      have hγA' : γ ≤ γA := (hγ₀.trans (min_le_left _ _)).trans (min_le_right _ _)
      have hγF' : γ ≤ γF := (hγ₀.trans (min_le_right _ _)).trans (min_le_left _ _)
      have hγB' : γ ≤ γB :=
        ((hγ₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hγD' : γ ≤ γD :=
        ((hγ₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
      obtain ⟨cU, hcU, hUk⟩ := hU γ hγ hγU' k hk mk hm1 hm2 hm3
      obtain ⟨cA, hcA, hAk⟩ := hA γ hγ hγA' k hk mk hm1 hm2 hm3
      obtain ⟨cF, hcF, hFk⟩ := hF γ hγ hγF' k hk mk hm1 hm2 hm3
      obtain ⟨cB, hcB, hBk⟩ := hB γ hγ hγB' k hk mk hm1 hm2 hm3
      obtain ⟨cD, hcD, hDk⟩ := hD γ hγ hγD' k hk mk hm1 hm2 hm3
      refine ⟨min cU (min cA (min cF (min cB cD))),
        lt_min hcU (lt_min hcA (lt_min hcF (lt_min hcB hcD))), ?_⟩
      intro M
      obtain ⟨J, hJ, K, hKp, C, hCp, j₀, hj₀,
        witness0, witness1, witness2, witness3, witness4⟩ :=
        Auxiliary2961.comb5 (hUk M) (hAk M) (hFk M) (hBk M) (hDk M)
      obtain ⟨JU, hJU, KU, hKU0, hKU, CU, hCU0, hCU, jU, hjU, hPU⟩ := witness0
      obtain ⟨JA, hJA, KA, hKA0, hKA, CA, hCA0, hCA, jA, hjA, hPA⟩ := witness1
      obtain ⟨JF, hJF, KF, hKF0, hKF, CF, hCF0, hCF, jF, hjF, hPF⟩ := witness2
      obtain ⟨JB, hJB, KB, hKB0, hKB, CB, hCB0, hCB, jB, hjB, hPB⟩ := witness3
      obtain ⟨JD, hJD, KD, hKD0, hKD, CD, hCD0, hCD, jD, hjD, hPD⟩ := witness4
      refine ⟨J, hJ, K, hKp, C, hCp, j₀, hj₀, ?_⟩
      intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hKt u small
      have hj1 : j < 1 := hjj.trans hj₀.2
      have HU := hPU L hL a b j hab hj (hjj.trans_le hjU) hb (Auxiliary2712.block_mono hJU hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKU hKt)
      have HA := hPA L hL a b j hab hj (hjj.trans_le hjA) hb (Auxiliary2712.block_mono hJA hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKA hKt)
      have HF := hPF L hL a b j hab hj (hjj.trans_le hjF) hb (Auxiliary2712.block_mono hJF hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKF hKt)
      have HB := hPB L hL a b j hab hj (hjj.trans_le hjB) hb (Auxiliary2712.block_mono hJB hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKB hKt)
      have HD := hPD L hL a b j hab hj (hjj.trans_le hjD) hb (Auxiliary2712.block_mono hJD hblock) hsmall
        βa hSa hfa β hSβ (Auxiliary2961.time_mono hj1 hj hKD hKt)
      have eU : min cU (min cA (min cF (min cB cD))) ≤ cU := min_le_left _ _
      have eA : min cU (min cA (min cF (min cB cD))) ≤ cA :=
        (min_le_right _ _).trans (min_le_left _ _)
      have eF : min cU (min cA (min cF (min cB cD))) ≤ cF :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have eB : min cU (min cA (min cF (min cB cD))) ≤ cB :=
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_left _ _)
      have eD : min cU (min cA (min cF (min cB cD))) ≤ cD :=
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_right _ _)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases HU with h4 | hd | hG
        · have h4' : (∑ i, mk i) = 4 := h4
          rcases HF with h3 | ⟨hG, -, -⟩
          · have h3' : (∑ i, mk i) ≤ 3 := h3
            omega
          · exact Or.inr (Auxiliary2961.lift hj hj1 hCF hCF0.le eF hG)
        · exact Or.inl hd
        · exact Or.inr (Auxiliary2961.lift hj hj1 hCU hCU0.le eU hG)
      · exact Auxiliary2961.lift hj hj1 hCA hCA0.le eA HA
      · rcases HF with h3 | ⟨-, hid, -⟩
        · exact Or.inl h3
        · exact Or.inr (Auxiliary2961.lift hj hj1 hCF hCF0.le eF hid)
      · rcases HB with h4 | hbd
        · have h4' : (∑ i, mk i) = 4 := h4
          rcases HF with h3 | ⟨-, -, hbd⟩
          · have h3' : (∑ i, mk i) ≤ 3 := h3
            omega
          · exact Auxiliary2961.lift hj hj1 hCF hCF0.le eF hbd
        · exact Auxiliary2961.lift hj hj1 hCB hCB0.le eB hbd
      · exact Auxiliary2961.lift hj hj1 hCD hCD0.le eD HD)

end Z6
