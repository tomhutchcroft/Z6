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
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux
import all Z6.Proofs.GenuineParityIdentificationMass

/-!
# Identification error on a coarse history

Each identification of the closed walk of the even cycle is a quotient graph with fewer vertices
than contacts, all on a cycle; its genuine measure is the quotient's divided by `λ`, and `λ ≥ c₀
j` turns `j ^ (1 + 1/2000 - 30 s γ) / λ` into `j ^ (1/4000)`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2712

/-- An implication into the constant prefix moves inside it. -/
theorem imp_exists {p : Prop} {Q : ℕ → ℝ → ℝ → ℝ → Prop}
    (h : p → ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      Q J K₁ C j₀) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      (p → Q J K₁ C j₀) := by
  by_cases hp : p
  · obtain ⟨J, hJ, K₁, hK₁, C, hC, j₀, hj₀, hQ⟩ := h hp
    exact ⟨J, hJ, K₁, hK₁, C, hC, j₀, hj₀, fun _ => hQ⟩
  · exact ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun h' => absurd h' hp⟩

set_option linter.unusedVariables false in
/-- The identification error of the even cycle at the history cutoff, two and three marks. -/
theorem identification_on_history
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
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (m : ℕ) [NeZero m] (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ (1 / 2000 : ℝ) / (60 * (2 * m))) :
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
        let g := ContactGraph.cycle m
        ∀ (mk : Fin g.n → ℕ) (root : Fin g.n), (∑ i, mk i) = 2 ∨ (∑ i, mk i) = 3 →
          identificationError L β g root mk (γ * Real.log j / Real.log (flowLambda L β)) ≤
            C * j ^ (1 / 4000 : ℝ) := by
  intro M
  have hm : 0 < 2 * m := by have := NeZero.pos m; omega
  let X := (Finpartition ((ContactGraph.cycle m).parityClass false) ×
      Finpartition ((ContactGraph.cycle m).parityClass true)) ×
      (Fin (ContactGraph.cycle m).n → Fin 4) × Fin (ContactGraph.cycle m).n
  have hloop (x : X) (e : Fin (2 * m)) :
      Auxiliary167.qmap x.1.1 x.1.2 e ≠ Auxiliary167.qmap x.1.1 x.1.2 (finRotate (2 * m) e) := by
    intro h
    have hr := Auxiliary167.rel_odd x.1.1 x.1.2 ((Auxiliary167.qmap_eq_iff x.1.1 x.1.2 _ _).1 h)
    have e' := Auxiliary167.rot_val (2 * m) hm e
    have hj := e.isLt
    change (e.val % 2 == 1) = ((finRotate (2 * m) e).val % 2 == 1) at hr
    rw [e'] at hr
    split_ifs at hr <;> simp at hr <;> omega
  have hsum (x : X) : ∑ b, Auxiliary167.marks (ContactGraph.cycle m) (Auxiliary167.qmap x.1.1 x.1.2)
      (fun i => ((x.2.1 i : Fin 4) : ℕ)) b = ∑ i, ((x.2.1 i : Fin 4) : ℕ) :=
    Finset.sum_fiberwise Finset.univ _ _
  have per0 := fun (x : X) (hc : (partitionIdentifies x.1.1 ∨ partitionIdentifies x.1.2) ∧
      ((∑ i, ((x.2.1 i : Fin 4) : ℕ)) = 2 ∨ (∑ i, ((x.2.1 i : Fin 4) : ℕ)) = 3)) =>
    h_cluster_graph_truncation_bounds_on_history
      (Nat.card (Quotient (Auxiliary167.relSetoid x.1.1 x.1.2))) (2 * m) hm
      (fun e => Auxiliary167.qmap x.1.1 x.1.2 e)
      (fun e => Auxiliary167.qmap x.1.1 x.1.2 (finRotate (2 * m) e))
      (Auxiliary167.qmap x.1.1 x.1.2 x.2.2) (hloop x)
      (Auxiliary167.connected_cycle hm _ _ (Auxiliary167.qmap x.1.1 x.1.2) (fun _ => rfl) (fun _ => rfl)
        (Auxiliary167.qmap_surj x.1.1 x.1.2))
      (Auxiliary167.marks (ContactGraph.cycle m) (Auxiliary167.qmap x.1.1 x.1.2)
        (fun i => ((x.2.1 i : Fin 4) : ℕ)))
      (by rw [hsum x]; rcases hc.2 with h | h <;> omega)
      (by rw [hsum x]; rcases hc.2 with h | h <;> omega)
      γ 1 hγ one_pos K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  have per := fun x : X => imp_exists (per0 x)
  obtain ⟨J, hJ, K₁, hK₁, C, hC, j₀, hj₀, hall⟩ := collect per
  let NP := Fintype.card (Finpartition ((ContactGraph.cycle m).parityClass false) ×
      Finpartition ((ContactGraph.cycle m).parityClass true))
  refine ⟨J, hJ, K₁, hK₁, (NP + 1) * (C / c₀), by positivity, min j₀ (1 / (C₀ + 1)),
    ⟨lt_min hj₀.1 (by positivity), (min_le_left _ _).trans_lt hj₀.2⟩, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hSa hfa β hSβ hK g mk root hsum23
  have hj1 : j < 1 := hjj.trans_le ((min_le_left _ _).trans hj₀.2.le)
  have hlog : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj]; linarith)
  obtain ⟨hlo, -⟩ := hblock β hSβ
  have hl0 : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have ha3 : ∀ i, mk i ≤ 3 := fun i => by
    have := Finset.single_le_sum (f := mk) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases hsum23 with h | h <;> omega
  let a4 : Fin (ContactGraph.cycle m).n → Fin 4 := fun i => ⟨mk i, by have := ha3 i; omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hexp : (1 / 4000 : ℝ) ≤ 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ := by
    have h1 : γ * (60 * (2 * m)) ≤ 1 / 2000 := (le_div_iff₀ (by positivity)).1 hγ'
    push_cast
    nlinarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hexp
  have hjl : j ≤ flowLambda L β / c₀ := by
    rw [le_div_iff₀ hc₀]
    linarith
  have hbound : ∀ π : Finpartition ((ContactGraph.cycle m).parityClass false) ×
      Finpartition ((ContactGraph.cycle m).parityClass true),
      (partitionIdentifies π.1 ∨ partitionIdentifies π.2) →
      identifiedG L β g root mk (γ * Real.log j / Real.log (flowLambda L β)) π.1 π.2 ≤
        C / c₀ * j ^ (1 / 4000 : ℝ) := by
    intro π hid
    obtain ⟨Ji, hJi, Ki, hKi0, hKi, Ci, hCi0, hCi, ji, hji, hQ⟩ := hall (π, a4, root)
    have hKK : a + Ki * Real.log (1 / j) ≤ flowTime L β :=
      (add_le_add_right (mul_le_mul_of_nonneg_right hKi hlog.le) a).trans hK
    have H := hQ ⟨hid, hsum23⟩ L hL a b j hab hj (hjj.trans_le ((min_le_left _ _).trans hji))
      hb (block_mono hJi hblock) hsmall βa hSa hfa β hSβ hKK
    obtain ⟨-, -, -, -, hfull⟩ := H
    let q := Auxiliary167.qmap π.1 π.2
    have hon : ∀ jp : Fin (2 * m), Relation.ReflTransGen
        (fun x y => ∃ k, k ≠ jp ∧ ((q k = x ∧ q (finRotate (2 * m) k) = y) ∨
          (q k = y ∧ q (finRotate (2 * m) k) = x))) (q jp) (q (finRotate (2 * m) jp)) := by
      intro jp
      have hle : Auxiliary167.Adj (2 * m) (fun e => q e) (fun e => q (finRotate (2 * m) e)) jp.val ≤
          (fun x y => ∃ k, k ≠ jp ∧ ((q k = x ∧ q (finRotate (2 * m) k) = y) ∨
            (q k = y ∧ q (finRotate (2 * m) k) = x))) :=
        fun x y ⟨k, hk, h⟩ => ⟨k, fun e => hk (congrArg Fin.val e), h⟩
      exact Relation.ReflTransGen.mono hle _ _
        (Auxiliary167.on_cycle hm _ _ q (fun _ => rfl) (fun _ => rfl) jp)
    have hv : Nat.card (Quotient (Auxiliary167.relSetoid π.1 π.2)) + 1 ≤ 2 * m := by
      have := Auxiliary167.card_lt π.1 π.2 hid
      change _ < 2 * m at this
      omega
    have hb' := hfull hon hv
    rw [Auxiliary167.identifiedG_eq L β (ContactGraph.cycle m) rfl π.1 π.2 q (Auxiliary167.qmap_surj π.1 π.2)
      (fun i j => Auxiliary167.qmap_eq_iff π.1 π.2 i j) root mk _]
    rw [div_le_iff₀ hl0]
    have hsplit : j ^ (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) =
        j * j ^ (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) := by
      rw [show (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) =
        1 + (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) by ring, Real.rpow_add hj, Real.rpow_one]
    have hp0 : 0 ≤ j ^ (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) := Real.rpow_nonneg hj.le _
    calc _ ≤ Ci * j ^ (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) := hb'
      _ = Ci * (j * j ^ (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ)) := by rw [hsplit]
      _ ≤ C * (flowLambda L β / c₀ * j ^ (1 / 4000 : ℝ)) := by
          gcongr
      _ = C / c₀ * j ^ (1 / 4000 : ℝ) * flowLambda L β := by ring
  unfold identificationError
  have hpos : 0 ≤ C / c₀ * j ^ (1 / 4000 : ℝ) := by positivity
  calc _ ≤ ∑ π ∈ (Finset.univ.filter fun π :
        Finpartition ((ContactGraph.cycle m).parityClass false) ×
          Finpartition ((ContactGraph.cycle m).parityClass true) =>
            partitionIdentifies π.1 ∨ partitionIdentifies π.2), C / c₀ * j ^ (1 / 4000 : ℝ) :=
        Finset.sum_le_sum fun π hπ => hbound π (Finset.mem_filter.1 hπ).2
    _ ≤ ∑ _π : Finpartition ((ContactGraph.cycle m).parityClass false) ×
          Finpartition ((ContactGraph.cycle m).parityClass true), C / c₀ * j ^ (1 / 4000 : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => hpos
    _ = NP * (C / c₀ * j ^ (1 / 4000 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (NP + 1) * (C / c₀) * j ^ (1 / 4000 : ℝ) := by nlinarith

end Auxiliary2712

end Z6
