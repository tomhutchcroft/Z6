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
import Z6.Proofs.CatalogueHistoryFourMarkAux2
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux
import all Z6.Proofs.GenuineParityIdentificationMass
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3

/-!
# Four-mark reduction on a coarse history

The final level `λ ^ c` is converted back by `λ ≤ C₀ j`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2839

set_option linter.unusedVariables false in
/-- The four-mark errors at the history cutoff from the three-mark errors (`h_three`) and the history
graph truncation bounds. -/
theorem four_mark_core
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
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (h_three : ∃ γ₁ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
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
            ((∑ i, mk i) ≠ 3 ∨
              (exposureG L β g root mk small ≤ C * j ^ c ∧
                identificationError L β g root mk u ≤ C * j ^ c ∧
                boundaryError L β g root mk u ≤ C * j ^ c))) :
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
            ((∑ i, mk i) ≤ 3 ∨
              (exposureG L β g root mk small ≤ C * j ^ c ∧
                identificationError L β g root mk u ≤ C * j ^ c ∧
                boundaryError L β g root mk u ≤ C * j ^ c)) := by
  obtain ⟨γ₁, hγ₁, h3⟩ := h_three
  refine ⟨γ₁, hγ₁, ?_⟩
  intro γ hγ hγ₁' k hk g root mk hmk2 hlo hhi
  by_cases hf : (∑ i, mk i) = 4
  swap
  · refine ⟨1, one_pos, fun M => ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2,
      ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    intro L hL a₁ b₁ j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK u small
    exact Or.inl (by omega)
  have hk0 : 0 < k := by have := hranks k hk; omega
  have hm2 : 0 < 2 * k := by omega
  obtain ⟨b, jm, hbs, hba, hbj, hadd⟩ := Auxiliary457.remove_mark mk hmk2 hf
  obtain ⟨c3, hc3, h3b⟩ := h3 γ hγ hγ₁' k hk b hba ((by decide : 2 ≤ 3).trans hbs.ge)
    (hbs.le.trans (by decide))
  refine ⟨c3 / 2, by positivity, fun M => ?_⟩
  have hc : 0 < c3 / 2 := by positivity
  obtain ⟨J3, hJ3, K3, hK3, C3, hC3, j3, hj3, H3⟩ := h3b M
  obtain ⟨Jt, hJt, Bt, hBt, Ht⟩ :=
    tail_hist (2 * k) (by omega) (c3 / 2) (1 + c3 / 2) hc (by positivity) c₀ M hc₀ Cmom Cpiv
  obtain ⟨n, hn⟩ := exists_nat_ge
    ((2 + c3 / 2 + 4 * (k : ℝ) + 14 * γ + (4 + 4 * (k : ℝ)) * (2 * γ)) / (c3 / 2))
  have hnR : 2 + c3 / 2 + 4 * (k : ℝ) + 14 * γ + (4 + 4 * (k : ℝ)) * (2 * γ) ≤ c3 / 2 * n := by
    have := (div_le_iff₀ hc).mp hn
    linarith
  have hkγ : 0 ≤ (4 + 4 * (k : ℝ)) * (2 * γ) := by positivity
  let b4 : Fin g.n → ℕ := Auxiliary1457.insertMark (g := g) b jm
  have hb4 : ∑ i, b4 i = 4 := by
    simp only [b4, Auxiliary1457.sum_insertMark, hbs]
  have hloop0 (i : Fin (2 * k)) : id i ≠ finRotate (2 * k) i :=
    fun h => Auxiliary1033.cycle_bipartite k i (congrArg g.odd h)
  obtain ⟨Jo, hJo, Ko, hKo, Co, hCo, jo, hjo, Ho⟩ :=
    h_cluster_graph_truncation_bounds_on_history (2 * k) (2 * k) hm2 id (finRotate _) root hloop0
      (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) b4 ((by decide : 2 ≤ 4).trans hb4.ge) hb4.le γ (c3 / 2 + 1) hγ
      (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  let X := Finpartition (g.parityClass false) × Finpartition (g.parityClass true)
  have hloopq (x : X) (e : Fin (2 * k)) :
      Auxiliary167.qmap x.1 x.2 e ≠ Auxiliary167.qmap x.1 x.2 (finRotate (2 * k) e) :=
    fun h => Auxiliary1033.cycle_bipartite k e
      (Auxiliary167.rel_odd x.1 x.2 ((Auxiliary167.qmap_eq_iff x.1 x.2 _ _).1 h))
  have hsumq (x : X) : ∑ i, Auxiliary167.marks g (Auxiliary167.qmap x.1 x.2) b4 i = 4 :=
    (Finset.sum_fiberwise Finset.univ _ _).trans hb4
  have per := fun x : X => h_cluster_graph_truncation_bounds_on_history
      (Nat.card (Quotient (Auxiliary167.relSetoid x.1 x.2))) (2 * k) hm2
      (fun e => Auxiliary167.qmap x.1 x.2 e) (fun e => Auxiliary167.qmap x.1 x.2 (finRotate (2 * k) e))
      (Auxiliary167.qmap x.1 x.2 root) (hloopq x)
      (Auxiliary167.connected_cycle hm2 _ _ (Auxiliary167.qmap x.1 x.2) (fun _ => rfl) (fun _ => rfl)
        (Auxiliary167.qmap_surj x.1 x.2))
      (Auxiliary167.marks g (Auxiliary167.qmap x.1 x.2) b4) ((by decide : 2 ≤ 4).trans (hsumq x).ge) (hsumq x).le γ
      (c3 / 2 + 1) hγ (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨Ji, hJi, Ki, hKi, Ci, hCi, ji, hji, hall⟩ := Auxiliary2712.collect per
  let Cv : ℝ := max (Cmom (n + 1)) 1
  have hCv : 0 < Cv := one_pos.trans_le (le_max_right _ _)
  let W : ℝ := max (Co / c₀ ^ (c3 / 2 + 1) + Cv / c₀ ^ (2 * k - 1))
    (Ci / c₀ ^ (c3 / 2 + 1) + Cv / c₀ ^ (2 * k))
  let C' : ℝ := max (max Bt W) 1
  have hC' : 0 < C' := one_pos.trans_le (le_max_right _ _)
  let E : ℝ := C3 / c₀ ^ c3 + C' * C' + C' + (Auxiliary457.parts g).card * C'
  have hE : 0 < E := add_pos_of_pos_of_nonneg
    (add_pos (add_pos (div_pos hC3 (Real.rpow_pos_of_pos hc₀ _)) (mul_pos hC' hC')) hC')
    (mul_nonneg (Nat.cast_nonneg _) hC'.le)
  let Jf := max (max (max J3 Jt) (max Jo Ji)) (n + 1)
  have hJ3f : J3 ≤ Jf := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hJtf : Jt ≤ Jf := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hJof : Jo ≤ Jf := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hJif : Ji ≤ Jf := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hJnf : n + 1 ≤ Jf := le_max_right _ _
  let Kf := max (max K3 Ko) Ki
  have hK3f : K3 ≤ Kf := le_max_of_le_left (le_max_left _ _)
  have hKof : Ko ≤ Kf := le_max_of_le_left (le_max_right _ _)
  have hKif : Ki ≤ Kf := le_max_right _ _
  have hC₀2 : 0 < C₀⁻¹ ^ 2 := by positivity
  refine ⟨Jf, hJ3.trans hJ3f, Kf, hK3.trans_le hK3f, E * C₀ ^ (c3 / 2),
    mul_pos hE (Real.rpow_pos_of_pos hC₀ _),
    min (min (min j3 jo) ji) (min (min (c₀ ^ 2) (C₀⁻¹ ^ 2 / 2)) (1 / 2)),
    ⟨lt_min (lt_min (lt_min hj3.1 hjo.1) hji.1)
      (lt_min (lt_min (by positivity) (by positivity)) (by norm_num)),
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩, ?_⟩
  intro L hL a₁ b₁ j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK u small
  refine Or.inr ?_
  have hj3' : j < j3 :=
    hjj.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hjo' : j < jo :=
    hjj.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hji' : j < ji := hjj.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hjc : j ≤ c₀ ^ 2 :=
    hjj.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hjC : j < C₀⁻¹ ^ 2 := hjj.trans_le
    (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans
      (by linarith))
  have hj1 : j < 1 :=
    hjj.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num))
  have hlog : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj]; linarith)
  have hKK {K' : ℝ} (hK' : K' ≤ Kf) : a₁ + K' * Real.log (1 / j) ≤ flowTime L β :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hK' hlog.le) a₁).trans hK
  obtain ⟨hb1, hb2, hb3, -, -, -, hb7, -, -, -, -, hb12, -, -, -, hb16,
    -, -, -, -, -, -, -, -, hb25, -, -⟩ := hblock β hSβ
  obtain ⟨hl, hl1, hu1, hu2⟩ := cutoff_range hj hj1 hc₀ hC₀ hjc hjC hb1 hb2 hγ
  have hpow : flowLambda L β ^ (γ * Real.log j / Real.log (flowLambda L β)) = j ^ γ :=
    cutoff_pow hj hl hl1
  have hupos : 0 < γ * Real.log j / Real.log (flowLambda L β) := by linarith
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := hSβ.1
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith)
  have hjl : j ≤ flowLambda L β / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  have hjpow {p : ℝ} (hp : 0 ≤ p) : j ^ p ≤ flowLambda L β ^ p / c₀ ^ p :=
    (Real.rpow_le_rpow hj.le hjl hp).trans_eq (Real.div_rpow hl.le hc₀.le _)
  have hThree : Auxiliary457.Three L β g root b (γ * Real.log j / Real.log (flowLambda L β))
      (C3 / c₀ ^ c3 * flowLambda L β ^ (c3 / 2 + c3 / 2)) := by
    rcases H3 L hL a₁ b₁ j hab hj hj3' hb (Auxiliary2712.block_mono hJ3f hblock) hsmall βa hSa hfa β hSβ
      (hKK hK3f) with hne | ⟨e1, e2, e3⟩
    · exact absurd hbs hne
    have hconv (x : ℝ) (hx : x ≤ C3 * j ^ c3) :
        x ≤ C3 / c₀ ^ c3 * flowLambda L β ^ (c3 / 2 + c3 / 2) := by
      rw [show c3 / 2 + c3 / 2 = c3 by ring]
      calc x ≤ C3 * j ^ c3 := hx
        _ ≤ C3 * (flowLambda L β ^ c3 / c₀ ^ c3) :=
          mul_le_mul_of_nonneg_left (hjpow hc3.le) hC3.le
        _ = _ := by ring
    exact ⟨hconv _ e1, hconv _ e2, hconv _ e3⟩
  have htail := Ht hL hβ hb12 hb3 hb7 hl hl1.le
    (fun q hq hqJ => (hb16 q hq (hqJ.trans hJtf)).2.1)
    (fun q hq hqJ => hb25 q hq (hqJ.trans hJtf))
  have hvol : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
      ENNReal.ofReal Cv := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ n]
    exact ENNReal.ofReal_le_ofReal ((hb16 (n + 1) (by omega) hJnf).2.1.trans (le_max_left _ _))
  have hodd : exposureJo L β g root b4
      (withCutoff L β g b4 (γ * Real.log j / Real.log (flowLambda L β)) fun _ A _ _ =>
        if flowLambda L β ^ (-(c3 / 2)) < normalizedVolume L β (A jm) then 1 else 0) ≤
        W * flowLambda L β ^ (c3 / 2) := by
    obtain ⟨-, -, hJoB, -, -⟩ := Ho L hL a₁ b₁ j hab hj hjo' hb (Auxiliary2712.block_mono hJof hblock)
      hsmall βa hSa hfa β hSβ (hKK hKof)
    have hJo' := (hJoB g.odd (Auxiliary1033.cycle_bipartite k) (Auxiliary1033.cycle_degree k)).2
    have hbad := (J_eq id (finRotate (2 * k)) g.odd root b4 hj hl hpow).trans_le hJo'
    have hbound : Co * j ^ (c3 / 2 + 1) ≤ Co / c₀ ^ (c3 / 2 + 1) * flowLambda L β ^ (c3 / 2 + 1) :=
      calc Co * j ^ (c3 / 2 + 1) ≤ Co * (flowLambda L β ^ (c3 / 2 + 1) / c₀ ^ (c3 / 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hjpow (by positivity)) hCo.le
        _ = _ := by ring
    have hcast : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * k := by
      have h' : ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      push_cast at h'
      exact h'
    refine (odd_point (P := c3 / 2) (D := Co / c₀ ^ (c3 / 2 + 1)) hL hβ hk0 b4 hb4 jm hupos hc
      hc₀ hCv n (by linarith) hb3 hl hl1.le hvol (hbad.trans hbound)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl.le _)
  have hid : ∀ (πe : Finpartition (g.parityClass false))
      (πo : Finpartition (g.parityClass true)),
      partitionIdentifies πe ∨ partitionIdentifies πo →
      exposureG L β (Auxiliary167.quotGraph g (Auxiliary167.qmap πe πo)) (Auxiliary167.qmap πe πo root)
        (Auxiliary167.marks g (Auxiliary167.qmap πe πo) b4)
        (withCutoff L β (Auxiliary167.quotGraph g (Auxiliary167.qmap πe πo)) (Auxiliary167.marks g (Auxiliary167.qmap πe πo) b4)
          (γ * Real.log j / Real.log (flowLambda L β)) fun _ A _ _ =>
          if flowLambda L β ^ (-(c3 / 2)) < normalizedVolume L β (A (Auxiliary167.qmap πe πo jm))
            then 1 else 0) ≤
        W * flowLambda L β ^ (1 + c3 / 2) := by
    intro πe πo _
    obtain ⟨Jx, hJx, Kx, hKx0, hKx, Cx, hCx0, hCx, jx, hjx, Hx⟩ := hall (πe, πo)
    obtain ⟨hraw, hGx, -, -, -⟩ := Hx L hL a₁ b₁ j hab hj (hji'.trans_le hjx) hb
      (Auxiliary2712.block_mono (hJx.trans hJif) hblock) hsmall βa hSa hfa β hSβ (hKK (hKx.trans hKif))
    have hbadx := (G_eq (fun e => Auxiliary167.qmap πe πo e)
      (fun e => Auxiliary167.qmap πe πo (finRotate (2 * k) e)) (Auxiliary167.qmap πe πo root)
      (Auxiliary167.marks g (Auxiliary167.qmap πe πo) b4) hj hl hpow).trans_le hGx
    have hbound : Cx * j ^ (c3 / 2 + 1) ≤
        Ci / c₀ ^ (c3 / 2 + 1) * flowLambda L β ^ (1 + c3 / 2) := by
      rw [show (1 + c3 / 2) = c3 / 2 + 1 by ring]
      calc Cx * j ^ (c3 / 2 + 1) ≤ Ci * (flowLambda L β ^ (c3 / 2 + 1) / c₀ ^ (c3 / 2 + 1)) :=
            mul_le_mul hCx (hjpow (by positivity)) (Real.rpow_nonneg hj.le _) (hCx0.le.trans hCx)
        _ = _ := by ring
    have hprod := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 4 + 4 * (k : ℝ))
    have hnid : (1 + c3 / 2) + ((2 * k : ℕ) : ℝ) ≤
        (4 + 2 * ((2 * k : ℕ) : ℝ)) * (-(γ * Real.log j / Real.log (flowLambda L β))) +
          c3 / 2 * n := by
      have e1 : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
      rw [e1]
      have h' : (4 + 2 * (2 * (k : ℝ))) * (-(γ * Real.log j / Real.log (flowLambda L β))) +
          c3 / 2 * n = c3 / 2 * n - (4 + 4 * (k : ℝ)) *
            (γ * Real.log j / Real.log (flowLambda L β)) := by ring
      rw [h']
      linarith [hprod, hnR, hkγ]
    refine (id_point (P := 1 + c3 / 2) (D := Ci / c₀ ^ (c3 / 2 + 1)) hL hβ
      (fun e => Auxiliary167.qmap πe πo e) (fun e => Auxiliary167.qmap πe πo (finRotate (2 * k) e))
      (Auxiliary167.qmap πe πo root) (Auxiliary167.qmap πe πo jm) (Auxiliary167.marks g (Auxiliary167.qmap πe πo) b4)
      (hsumq (πe, πo)) (hloopq (πe, πo))
      (Auxiliary167.connected_cycle hm2 _ _ (Auxiliary167.qmap πe πo) (fun _ => rfl) (fun _ => rfl)
        (Auxiliary167.qmap_surj πe πo))
      hupos hc hc₀ hCv n hnid hb3 hl hl1.le hvol hraw
      (hbadx.trans hbound)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl.le _)
  obtain ⟨f1, f2, f3⟩ := four_point (u := γ * Real.log j / Real.log (flowLambda L β))
    (c := c3 / 2) (D := C3 / c₀ ^ c3) (W := W) hL hβ₀ hβ hk0 hBt hl mk b jm hf hbs hbj hadd
    hThree htail hodd hid
  have hlc : flowLambda L β ^ (c3 / 2) ≤ C₀ ^ (c3 / 2) * j ^ (c3 / 2) :=
    (Real.rpow_le_rpow hl.le hb2 hc.le).trans_eq (Real.mul_rpow hC₀.le hj.le)
  have hfinal (x : ℝ) (hx : x ≤ E * flowLambda L β ^ (c3 / 2)) :
      x ≤ E * C₀ ^ (c3 / 2) * j ^ (c3 / 2) :=
    calc x ≤ _ := hx
      _ ≤ E * (C₀ ^ (c3 / 2) * j ^ (c3 / 2)) := mul_le_mul_of_nonneg_left hlc hE.le
      _ = _ := by ring
  exact ⟨hfinal _ f1, hfinal _ f2, hfinal _ f3⟩

end Auxiliary2839

end Z6
