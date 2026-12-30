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
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import all Z6.Proofs.EndpointMarkedPathPivotalCutsOnHistoryOfInputsAux

/-! # Endpoint-marked paths and cuts of pivotal bonds on a history window -/

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

@[expose] public section

namespace Z6

set_option linter.unusedVariables false in
/-- cyc:small-genuine -/
theorem endpoint_marked_path_pivotal_cuts_on_history_of_inputs
  (h_cycle_long_stretch_small_piece_mass_on_history :
    ∀ (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P)
      (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
      (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
      ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d ≥ (0 : ℝ), ∀ M : ℝ,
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
          let contacts := fun
                  (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                    (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                    ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                      (∏ jp, ENNReal.ofReal (interaction L ((y jp).val - (x jp).val))) *
                        f ω A C v w (fun jp => x jp) (fun jp => y jp)) /
                  ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
          let nχ := flowG L β * chiReal L β /
                (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
          let m := ⌊nχ * j ^ (γ / 8)⌋₊
          let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
            {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
          let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
            cluster (fun e => if e ∈ b then false else ω e) x
          let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
            {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
          let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
            {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
              normalizedVolume L β (piece ω b x) < j ^ γ ∧
                4 * m + 8 ≤ length ω u v (piece ω b x)}.ncard
          let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
            (count ω (y 0) (y 1) : ℝ≥0∞) *
              ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
            ENNReal.ofReal (j * nχ ^ (r - 2))
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let taper := Real.exp (-c * aβ * m / Real.sqrt (j ^ γ * zetaReal L β))
          taper ≤ Real.exp (-c' * M⁻¹ * j ^ (-3 * γ / 8)) ∧
          ∀ k : ℕ, k ≤ 1 →
            mass k ≤ ENNReal.ofReal (C * j ^ (-d) * taper) ∧
            mass k ≤ ENNReal.ofReal (C * j ^ P) )
  (h_scale_window_comparisons_on_history :
    ∀ (W : ℝ) (hW : 0 ≤ W)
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
          lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j )
  (h_switching_lemma :
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ )
  (h_pivotal_volume_moment_bound :
    ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ) )
    (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P)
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
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun jp => A jp)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let m := ⌊nχ * j ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ jp ∈ a, i < jp ∧ jp - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ jp ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (j ^ γ * zetaReal L β)
        let a := fun jp : Fin (n + 1) => if jp = 0 ∨ jp = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun jp => a jp + (if jp = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < j ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (C * j ^ (γ / 8)) ∧
        bullet (fun ω z => if j ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (C * j ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ jp, normalizedVolume L β (q jp) < j ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (C * j ^ (γ / 16)) ∧
         ∀ i, path n (fun jp => a jp + (if jp = i then 1 else 0)) small ≤
           ENNReal.ofReal (C * j ^ (γ / 32))) := by
  intro M
  set M₂ := max M 2 with hM₂
  have hM₂2 : 2 ≤ M₂ := le_max_right _ _
  obtain ⟨K, F, hF, HP⟩ := Auxiliary2760.cuts_mass n hn hγ hγ₁ hP hM₂2 hc₀ Cmom
    h_pivotal_volume_moment_bound
  refine ⟨max 1 K, le_max_left _ _, 1, one_pos, F, hF, 1 / 16, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro L hL a b j hab hj hjj hbj Site S hblock hsmall βa hSa hta β hSβ hK
  obtain ⟨hl1, -, hGc, -, -, -, hBM, -, -, hlossP, -, hβh, -, -, h15, h16, -⟩ := hblock β hSβ
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := hSβ.1
  have hβpos : (0 : ℝ) < β := by linarith only [hβh]
  have hb' : 0 < β := NNReal.coe_pos.mp hβpos
  have hj1 : j ≤ 1 := by linarith only [hjj]
  have hjs : j ≤ (16 * 1)⁻¹ := by norm_num; linarith only [hjj]
  have hjc : (clockScale L β)⁻¹ ≤ j ^ (20 : ℕ) := by
    have h0 : 0 ≤ ((entryJ L)⁻¹ * flowG L β * chiReal L β)⁻¹ := by
      have hG : 0 < flowG L β := lt_of_lt_of_le hc₀ hGc
      have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
      have hJ : 0 < entryJ L := entryJ_pos hL
      positivity
    linarith only [h0, h15]
  have hj20 : j ^ (20 : ℕ) ≤ j ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hinv : (flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤ 1 * j ^ (2 : ℝ) := by
    rw [one_mul]
    exact hjc.trans hj20
  have hsw : Auxiliary159.Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hb' hβc).1 R hR G hG).2
  exact HP L β j hL hβc hsw hβh hj hj1 hjs hGc (hBM.trans (le_max_left _ _)) hinv
    (fun i hi1 hi2 => (h16 i hi1 (hi2.trans (le_max_right _ _))).2.1)

end Z6

end
