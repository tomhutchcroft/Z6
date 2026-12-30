module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Statements.IsISELaw
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.AlternatingOpenPathAllEvenLossBoundAux
import Z6.Proofs.AlternatingOpenPathAllEvenLossBoundAux2
import all Z6.Proofs.IndividualOpenPathLaws

/-! # The deletion loss of the individual open paths on a history window -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2788
noncomputable section

set_option linter.unusedVariables false in

abbrev BoundaryPrem : Prop :=
    ∀ (n : ℕ) (hn : 2 ≤ n) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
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
              C * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G

set_option linter.unusedVariables false in

abbrev ParityPrem : Prop :=
    ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
      (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v),
      let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
      exposureI L β g root a F = exposureJo L β g root a tilted ∧
        (exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
            (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
            Set.InjOn A (g.parityClass true : Set (Fin g.n)))
          (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
        exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
            ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
          (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted)

set_option linter.unusedVariables false in

abbrev OddFirstPrem : Prop :=
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ),
      let Shape := Finset (Fin 6 → ℤ) × Set Bond
      let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
      let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
        (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
      let cut := withCutoff L β g a γ
      let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
          (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
          (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
        H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
      ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
      ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
        (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
        let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
        exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) ∧
        ((g.odd root = true ∨ Inv F) →
          exposureJo L β g root a (cut F) ≤
            exposureG L β g root a (cut F) +
            ∑ π ∈ (Finset.univ.filter fun π :
                Finpartition (g.parityClass false) ×
                Finpartition (g.parityClass true) =>
                  partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
              identifiedG L β g root a γ π.1 π.2) ∧
        ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
          (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
          let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
            (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
              h (ℓ, v) (fun j => state η A j.val)
          exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint)

set_option linter.unusedVariables false in

abbrev ChainPrem : Prop :=
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ),
      let Shape := Finset (Fin 6 → ℤ) × Set Bond
      let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
      let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
        (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
      let cut := withCutoff L β g a γ
      let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
          (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
          (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
        H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
      ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
      ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
        (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
        let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
        let I := exposureI L β g root a (cut F)
        let Iall := exposureIall L β g root a (cut F)
        I ≤ Iall ∧
        ((g.odd root = false ∨ Inv F) → Iall ≤ exposureIe L β g root a (cut F)) ∧
        (Inv F → Iall ≤ I +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) => partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2) ∧
        ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
          (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
          let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
            (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
              h (ℓ, v) (fun j => state η A j.val)
          (g.odd root = false ∨ Inv joint) →
          exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint)

/-- The upper bounds of the alternating open-path masses at a window point, with `j` in place of
`lam`. -/
abbrev AltQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  exposureIe L β g root baseMarks (fun _ _ _ _ => 1) ≤ 1 + C * j ^ (2e-5 / 4 : ℝ) ∧
  ∀ jp : Fin g.n, g.odd jp = true →
    exposureIe L β g root (markVector [root, Fin.last n, jp]) (fun _ _ _ _ => 1) ≤
      1 + C * j ^ (2e-5 / 4 : ℝ)

open Auxiliary2982.AlternatingOpenPathAllEvenLossBound

/-- The mark vectors of the statement: the two endpoints, and one more mark at `i`. -/
abbrev marksOf (n : ℕ) (jp : Option (Fin (n + 1))) : Fin (n + 1) → ℕ :=
  jp.elim (markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n])
    (fun i => markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n, i])

/-- The cutoff lower bounds of the plain and the marked genuine paths at one window point, from the
coefficient bounds, the marked upper bounds and the small-piece bound. -/
theorem cut_lower (n : ℕ) (hn : 2 ≤ n) {L : ℕ} {j : ℝ} {β : ℝ≥0} {C₁ C₂ C₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hj : 0 < j) (hj1 : j < 1) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1)
    (hG : 0 < flowG L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcoef : Auxiliary2762.CoefQ n C₁ L j β) (hup : Auxiliary2762.UpQ n C₂ L j β)
    (hsmall : Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n) C₄ L j β) (jp : Option (Fin (n + 1))) :
    1 - (C₁ + n * C₂ + C₄) * j ^ Auxiliary2762.expo n ≤
      exposureG L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩ (marksOf n jp)
        (withCutoff L β (ContactGraph.path n false) (marksOf n jp)
          (Auxiliary2762.gam n * Real.log j / Real.log (flowLambda L β)) fun _ _ _ _ => 1) := by
  classical
  let Γ : ℝ := Auxiliary2762.gam n
  let c : ℝ := Auxiliary2762.expo n
  let cut : ℝ := Γ * Real.log j / Real.log (flowLambda L β)
  have hlamcut : flowLambda L β ^ cut = j ^ Γ := Auxiliary2762.lam_pow_cut hl hl1 hj
  let p := j ^ c
  have hp : 0 ≤ p := Real.rpow_nonneg hj.le _
  have hcoefPow : j ^ (1 / (2 * ((n : ℝ) + 1))) ≤ p :=
    Auxiliary2762.pow_le_expo n hj hj1 (Auxiliary2762.expo_le_coef n 2 (by norm_num) (by norm_num))
  have hcoefPow6 : j ^ (1 / (6 * ((n : ℝ) + 1))) ≤ p :=
    Auxiliary2762.pow_le_expo n hj hj1 (Auxiliary2762.expo_le_coef n 6 (by norm_num) (by norm_num))
  have hsmallPow16 : j ^ (Γ / 16) ≤ p :=
    Auxiliary2762.pow_le_expo n hj hj1 ((Auxiliary2762.expo_le_gam n).trans (by
      have := Auxiliary2762.gam_pos n
      change Auxiliary2762.gam n / 32 ≤ Auxiliary2762.gam n / 16
      linarith))
  have hsmallPow32 : j ^ (Γ / 32) ≤ p := Auxiliary2762.pow_le_expo n hj hj1 (Auxiliary2762.expo_le_gam n)
  let root : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let g := ContactGraph.path n false
  obtain ⟨hcoef1, hcoef2⟩ := hcoef
  have hunit (a : Fin (n + 1) → ℕ) : 0 < exposureUnit L β g a := by
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hζ := Auxiliary214.zetaReal_pos' hβ
    change 0 < cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  have hsplitPart (a : Fin (n + 1) → ℕ) (hd : (∑ i, a i = 2) ∨ (∑ i, a i = 3))
      (hfirst : 0 < a 0) (hlast : 0 < a (Fin.last n)) :
      exposureG L β g root a (fun _ _ _ _ => 1) =
        exposureG L β g root a (withCutoff L β g a cut (fun _ _ _ _ => 1)) +
          exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ∧
      0 ≤ exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ∧
      exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ≤
        C₄ * j ^ (Γ / (if (∑ i, a i) = 2 then 16 else 32)) := by
    obtain ⟨hfinite, hsmallENN⟩ := hsmall.2 a hd hfirst hlast
    have hsplit := aux23_genuine_path_cutoff_split L n β a cut hfinite
    simp only [hlamcut] at hsplit
    have hnn : 0 ≤ exposureG L β g root a (fun _ A _ _ =>
        if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) :=
      div_nonneg ENNReal.toReal_nonneg (hunit a).le
    refine ⟨hsplit, hnn, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmallENN
    rw [ENNReal.toReal_ofReal (mul_nonneg hC₄.le (Real.rpow_nonneg hj.le _))] at hreal
    exact le_trans (ENNReal.toReal_ofReal hnn).symm.le hreal
  have hdeg2 : ∑ i, markVector [root, Fin.last n] i = 2 := by simp [sum_markVector]
  have hdeg3 (jp : Fin (n + 1)) : ∑ i, markVector [root, Fin.last n, jp] i = 3 := by
    simp [sum_markVector]
  have hfirst2 : 0 < markVector [root, Fin.last n] 0 := by simp [root, markVector]
  have hlast2 : 0 < markVector [root, Fin.last n] (Fin.last n) := by simp [root, markVector]
  have hfirst3 (jp : Fin (n + 1)) : 0 < markVector [root, Fin.last n, jp] 0 := by
    simp [root, markVector]
  have hlast3 (jp : Fin (n + 1)) : 0 < markVector [root, Fin.last n, jp] (Fin.last n) := by
    simp [root, markVector]
  let plain := exposureG L β g root (markVector [root, Fin.last n]) (fun _ _ _ _ => 1)
  let mk := fun jp : Fin (n + 1) =>
    exposureG L β g root (markVector [root, Fin.last n, jp]) (fun _ _ _ _ => 1)
  have hplain : |plain - 1| ≤ C₁ * p := hcoef1.trans (mul_le_mul_of_nonneg_left hcoefPow hC₁.le)
  have hsum : |(∑ jp, mk jp) - ((n : ℝ) + 1)| ≤ C₁ * p :=
    hcoef2.trans (mul_le_mul_of_nonneg_left hcoefPow6 hC₁.le)
  have hupP (jp : Fin (n + 1)) : mk jp ≤ 1 + C₂ * p := hup jp
  have hmarked (jp : Fin (n + 1)) : |mk jp - 1| ≤ (C₁ + n * C₂) * p := by
    have hrest : ∑ k ∈ Finset.univ.erase jp, mk k ≤ n * (1 + C₂ * p) := by
      have h := Finset.sum_le_card_nsmul (Finset.univ.erase jp) mk (1 + C₂ * p)
        (fun k _ => hupP k)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      simpa using h
    have hsplit : mk jp + ∑ k ∈ Finset.univ.erase jp, mk k = ∑ k, mk k :=
      Finset.add_sum_erase _ _ (Finset.mem_univ jp)
    obtain ⟨hlo, -⟩ := abs_le.mp hsum
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : C₂ * p ≤ n * (C₂ * p) := le_mul_of_one_le_left (mul_nonneg hC₂.le hp) hn1
    have h2 : 0 ≤ C₁ * p := mul_nonneg hC₁.le hp
    have hexp : (C₁ + n * C₂) * p = C₁ * p + n * (C₂ * p) := by ring
    have hexp' : (n : ℝ) * (1 + C₂ * p) = n + n * (C₂ * p) := by ring
    rw [abs_le, hexp]
    rw [hexp'] at hrest
    constructor
    · linarith only [hsplit, hlo, hrest]
    · linarith only [hupP jp, h1, h2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC₂p : 0 ≤ n * C₂ * p := mul_nonneg (mul_nonneg hn0 hC₂.le) hp
  cases jp with
  | none =>
    obtain ⟨hsp2, hsn2, hsb2⟩ := hsplitPart _ (Or.inl hdeg2) hfirst2 hlast2
    rw [hdeg2, ite_eq_left rfl] at hsb2
    have hcutPlain : |exposureG L β g root (markVector [root, Fin.last n])
        (withCutoff L β g (markVector [root, Fin.last n]) cut (fun _ _ _ _ => 1)) - 1| ≤
        (C₁ + C₄) * p := by
      have hs := hsb2.trans (mul_le_mul_of_nonneg_left hsmallPow16 hC₄.le)
      rw [add_mul]
      exact Auxiliary2762.abs_split hsp2 hplain hsn2 hs
    have h := (abs_le.mp hcutPlain).1
    change 1 - (C₁ + n * C₂ + C₄) * p ≤ exposureG L β g root (markVector [root, Fin.last n])
        (withCutoff L β g (markVector [root, Fin.last n]) cut (fun _ _ _ _ => 1))
    have hexp : (C₁ + n * C₂ + C₄) * p = (C₁ + C₄) * p + n * C₂ * p := by ring
    rw [hexp]
    linarith only [h, hC₂p]
  | some i =>
    obtain ⟨hsp, hsn, hsb⟩ := hsplitPart _ (Or.inr (hdeg3 i)) (hfirst3 i) (hlast3 i)
    rw [hdeg3, ite_eq_right (by norm_num)] at hsb
    have hcutMarked : |exposureG L β g root (markVector [root, Fin.last n, i])
        (withCutoff L β g (markVector [root, Fin.last n, i]) cut (fun _ _ _ _ => 1)) - 1| ≤
        (C₁ + n * C₂ + C₄) * p := by
      have hs := hsb.trans (mul_le_mul_of_nonneg_left hsmallPow32 hC₄.le)
      rw [add_mul]
      exact Auxiliary2762.abs_split hsp (hmarked i) hsn hs
    have h := (abs_le.mp hcutMarked).1
    change 1 - (C₁ + n * C₂ + C₄) * p ≤ exposureG L β g root (markVector [root, Fin.last n, i])
        (withCutoff L β g (markVector [root, Fin.last n, i]) cut (fun _ _ _ _ => 1))
    linarith only [h]

/-- The boundary bound of the premise, in the power `j ^ expo n` (as in `boundary_rpow_le`, with the
lower bound `c₀ ≤ G` of the history block). -/
theorem bd_le (n : ℕ) {j G c₀ B : ℝ} (hj : 0 < j) (hj1 : j < 1) (hc₀ : 0 < c₀) (hG : c₀ ≤ G)
    (hB : 0 ≤ B) :
    B * j ^ (1 - (30 * (n : ℝ) + 35) * Auxiliary2762.gam n) / Real.sqrt G ≤
      B / Real.sqrt c₀ * j ^ Auxiliary2762.expo n := by
  have hΓ : (30 * (n : ℝ) + 35) * Auxiliary2762.gam n ≤ 35 / 1000 := by
    unfold Auxiliary2762.gam
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : Auxiliary2762.expo n ≤ 1 - (30 * (n : ℝ) + 35) * Auxiliary2762.gam n := by
    have : Auxiliary2762.expo n ≤ 2e-5 / 4 := min_le_right _ _
    linarith
  have hpow : j ^ (1 - (30 * (n : ℝ) + 35) * Auxiliary2762.gam n) ≤ j ^ Auxiliary2762.expo n :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1.le hc
  have hs0 : 0 < Real.sqrt c₀ := Real.sqrt_pos.2 hc₀
  have hsG : Real.sqrt c₀ ≤ Real.sqrt G := Real.sqrt_le_sqrt hG
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (hs0.trans_le hsG) hs0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hB) hsG hs0.le
    (mul_nonneg hB (Real.rpow_nonneg hj.le _))

/-- The deletion loss at one window point: the body of
`alternating_open_path_all_even_loss_bound_alt_of_inputs` with the cutoff `gam n * log j / log
lam`, the alternating upper bounds `AltQ`, the boundary bound of the premise `BoundaryPrem` and
the cutoff lower bounds `cut_lower`. -/
theorem loss_point (h_labelled_parity_exchange : ParityPrem)
    (h_odd_first_distinct_graph_comparison : OddFirstPrem)
    (h_conditional_alternating_exposure_chain : ChainPrem)
    (n : ℕ) (hn : 2 ≤ n) {L : ℕ} (hL : 1 ≤ L) {j : ℝ} {β : ℝ≥0} {C₁ C₂ C₄ Cu Cb c₀ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hCu : 0 < Cu) (hCb : 0 < Cb) (hc₀ : 0 < c₀)
    (hj : 0 < j) (hj1 : j < 1) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1)
    (hG : c₀ ≤ flowG L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcoef : Auxiliary2762.CoefQ n C₁ L j β) (hup : Auxiliary2762.UpQ n C₂ L j β)
    (halt : AltQ n Cu L j β) (hsmall : Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n) C₄ L j β)
    (hbd : Auxiliary2721.TgtQ n (Auxiliary2762.gam n) Cb L j β) :
    Auxiliary2762.LossQ n (Cu + (C₁ + n * C₂ + C₄) + Cb / Real.sqrt c₀) L j β := by
  classical
  intro oddStart
  dsimp only
  intro jp hjp
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let a : Fin g.n → ℕ := marksOf n jp
  let one : LabelledTest g a := fun _ _ _ _ => 1
  let Γ : ℝ := Auxiliary2762.gam n
  let c : ℝ := Auxiliary2762.expo n
  let Cg : ℝ := C₁ + n * C₂ + C₄
  let lam := flowLambda L β
  let cut : ℝ := Γ * Real.log j / Real.log lam
  have hcut : 0 < cut :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Auxiliary2762.gam_pos n) (Real.log_neg hj hj1))
      (Real.log_neg hl hl1)
  change 0 ≤ exposureIe L β g root a one - exposureIall L β g root a one ∧
    exposureIe L β g root a one - exposureIall L β g root a one ≤
      (Cu + Cg + Cb / Real.sqrt c₀) * j ^ c
  have hgraph : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n b, g = ContactGraph.path n b) :=
    Or.inr ⟨n, oddStart, rfl⟩
  have hchain (γ : ℝ) (hγ : 0 < γ) :=
    h_conditional_alternating_exposure_chain L hL β hβ γ hγ g hgraph root a
      (fun _ => 1) (fun _ => le_rfl) (fun _ _ _ => 1)
      (fun _ _ => monotone_const) (fun _ _ _ => le_rfl)
  have hcompare : exposureG L β g root a (withCutoff L β g a cut one) ≤
      exposureJo L β g root a (withCutoff L β g a cut one) := by
    simpa [one] using (h_odd_first_distinct_graph_comparison L hL β hβ cut hcut g hgraph root a
      (fun _ => 1) (fun _ => le_rfl) (fun _ _ _ => 1)
      (fun _ _ => monotone_const) (fun _ _ _ => le_rfl)).1
  have htilt := (h_labelled_parity_exchange L β hβ g hgraph root a (withCutoff L β g a cut one)
    (by
      intro η η' A ℓ v _
      rfl)).1
  have hboundary : boundaryError L β g root a cut ≤ Cb / Real.sqrt c₀ * j ^ c :=
    (hbd oddStart jp).trans (bd_le n hj hj1 hc₀ hG hCb.le)
  have hunit : 0 ≤ exposureUnit L β g a := by
    have hGpos : 0 < flowG L β := hc₀.trans_le hG
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hζ := Auxiliary214.zetaReal_pos' hβ
    change 0 ≤ cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  have hcut_lower : exposureG L β g root a (withCutoff L β g a cut one) ≤
      exposureIall L β g root a (withCutoff L β g a cut one) + Cb / Real.sqrt c₀ * j ^ c := by
    have hr := boundary_split (a := a) L β root cut hunit
    change exposureJo L β g root a (withCutoff L β g a cut one) ≤ exposureJo L β g root a
      (fun η A ℓ v => withCutoff L β g a cut one η A ℓ v *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) +
      boundaryError L β g root a cut at hr
    rw [← htilt] at hr
    have hc : exposureI L β g root a (withCutoff L β g a cut one) ≤
        exposureIall L β g root a (withCutoff L β g a cut one) := by
      simpa [one] using (hchain cut hcut).1
    exact hcompare.trans (hr.trans (add_le_add hc hboundary))
  have hupper : exposureIe L β g root a one ≤ 1 + Cu * j ^ c := by
    have hu' := halt oddStart
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj hj1.le (min_le_right (Γ / 32) (2e-5 / 4 : ℝ))) hCu.le
    refine le_trans ?_ (add_le_add (le_refl (1 : ℝ)) hp)
    cases jp with
    | none => exact hu'.1
    | some i => exact hu'.2 i (hjp i rfl)
  have hζ : 0 < zetaReal L β := Auxiliary214.zetaReal_pos' hβ
  have hnonneg : 0 ≤ exposureIe L β g root a one - exposureIall L β g root a one := by
    have htend := tendsto_rpow_atTop_of_base_lt_one lam (by linarith) hl1
    have hevent : ∀ᶠ γ : ℝ in atTop, lam ^ γ < (zetaReal L β)⁻¹ :=
      htend.eventually (gt_mem_nhds (inv_pos.mpr hζ))
    obtain ⟨γ, hγpos, hγ⟩ := ((eventually_gt_atTop (0 : ℝ)).and hevent).exists
    have hle : exposureIall L β g root a (withCutoff L β g a γ one) ≤
        exposureIe L β g root a (withCutoff L β g a γ one) := by
      simpa [one] using (hchain γ hγpos).2.1 (Or.inr (by
        intro z η A ℓ v
        simp))
    rw [show withCutoff L β g a γ one = withCutoff L β g a γ (fun _ _ _ _ => 1) from rfl,
      uncut_Iall hζ hγ.le, uncut_Ie hζ hγ.le] at hle
    exact sub_nonneg.mpr hle
  refine ⟨hnonneg, ?_⟩
  have hcut_le : exposureIall L β g root a (withCutoff L β g a cut one) ≤
      exposureIall L β g root a one :=
    cutoff_Iall_le hβ oddStart a cut hunit
  have hlower : 1 - Cg * j ^ c ≤ exposureG L β g root a (withCutoff L β g a cut one) := by
    rw [path_genuine_cut_colour L β n oddStart root a cut]
    exact cut_lower n hn hC₁ hC₂ hC₄ hj hj1 hl hl1 (hc₀.trans_le hG) hβ hcoef hup hsmall jp
  rw [add_mul, add_mul]
  linarith only [hupper, hlower, hcut_lower, hcut_le]

/-- The five input families of the loss, indexed by `Option (Bool × Bool)`: the boundary bound
of the premise, the coefficient bounds, the marked upper bounds, the alternating upper bounds
and the small-piece bound. -/
abbrev parts (n : ℕ) : Option (Bool × Bool) → ℝ → ℕ → ℝ → ℝ≥0 → Prop
  | none => Auxiliary2721.TgtQ n (Auxiliary2762.gam n)
  | some (false, false) => Auxiliary2762.CoefQ n
  | some (false, true) => Auxiliary2762.UpQ n
  | some (true, false) => AltQ n
  | some (true, true) => Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n)

theorem bd_fam (h : BoundaryPrem) (n : ℕ) (hn : 2 ≤ n) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ}
    {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2721.TgtQ n (Auxiliary2762.gam n)) :=
  Auxiliary2721.fam_to_fam' (h n hn (Auxiliary2762.gam n) (Auxiliary2762.gam_pos n) le_rfl K₀ c₀ C₀ hK₀ hc₀ hC₀
    Cmom Cpair Csmall Cpiv)

end
end Auxiliary2788
end Z6
