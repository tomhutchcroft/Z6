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

/-! # Calibration from a coarse history, conditional on the parameter choice -/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem loss_calibration_on_coarse_history_v2_of_inputs
  (h_coarse_history_calibration_parameter_choice_v3 :
    ∀ (K₀ : ℝ) (hK₀ : 1 ≤ K₀)
      (c₀ C₀ M A₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
      (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
      (Cpiv : ℕ → ℝ),
      ∃ CM > (0 : ℝ), ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ ε > (0 : ℝ),
      ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧ CM / (N : ℝ) ≤ ε / 3 ∧
      ∀ c : ℝ, 0 < c → ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∃ K₂ > 2 * (C + 1), ∃ K : ℝ, K = K₁ + K₂ ∧ ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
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
        (∀ β : ℝ≥0, S β → a + K * Real.log (1 / j) ≤ flowTime L β →
          C * Real.exp (-(flowTime L β - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C) ≤ C * j ∧
          C * j + C * j ^ c ≤ 2 * ε / 3) ∧
        ∀ β : ℝ≥0, S β → a + K * Real.log (1 / j) ≤ flowTime L β →
          (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ n₀ + 2 →
            (∀ i : Fin r, i ≠ 0 →
              cycleSum L β r (markVector [0, i]) < ⊤ ∧
              |normalizedCycleSum L β r (markVector [0, i]) - cycleConst r| ≤ ε ∧
              |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ ε) ∧
            (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
              let c := if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
              cycleSum L β r (markVector (List.ofFn m)) < ⊤ ∧
              |normalizedCycleSum L β r (markVector (List.ofFn m)) - c| ≤ ε) ∧
            (2700 ≤ r → Even r →
              cycleSum L β r (markVector [0, 0]) < ⊤ ∧
              |normalizedCycleSum L β r (markVector [0, 0]) -
                (cycleConst (r - 1) + 2 * cycleConst r)| ≤ ε ∧
              ∀ i : Fin r, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
                let f := fun p => profilePsi p ^ (r - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
                Integrable f omegaMeasure ∧
                ‖phasedCycleSum L β r i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β r : ℂ) -
                  (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
          (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
            |normalizedPathDeficit L β n - cycleConst (n + 1)| +
            |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
            |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
            |spatialPathDeficitCoeff L β n -
              (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
          let U := cycleUnitU L β 2
          let ζ := zetaReal L β
          lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
          |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
            |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
            |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
            |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| < ε ∧
          |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε )
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (ε : ℝ) (hε : 0 < ε)
    (K₀ c₀ C₀ M A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) :
    ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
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
      ∀ β : ℝ≥0, S β → a + K * Real.log (1 / j) ≤ flowTime L β →
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ n₀ + 2 →
          (∀ i : Fin r, i ≠ 0 →
            cycleSum L β r (markVector [0, i]) < ⊤ ∧
            |normalizedCycleSum L β r (markVector [0, i]) - cycleConst r| ≤ ε ∧
            |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ ε) ∧
          (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let c := if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
            cycleSum L β r (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β r (markVector (List.ofFn m)) - c| ≤ ε) ∧
          (2700 ≤ r → Even r →
            cycleSum L β r (markVector [0, 0]) < ⊤ ∧
            |normalizedCycleSum L β r (markVector [0, 0]) -
              (cycleConst (r - 1) + 2 * cycleConst r)| ≤ ε ∧
            ∀ i : Fin r, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
              let f := fun p => profilePsi p ^ (r - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
              Integrable f omegaMeasure ∧
              ‖phasedCycleSum L β r i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β r : ℂ) -
                (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          |normalizedPathDeficit L β n - cycleConst (n + 1)| +
          |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
          |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
          |spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
        let U := cycleUnitU L β 2
        let ζ := zetaReal L β
        lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
        |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
          |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
          |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
          |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| < ε ∧
        |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε := by
  obtain ⟨CM, _, hRank⟩ := h_coarse_history_calibration_parameter_choice_v3
    K₀ hK₀ c₀ C₀ M A₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv
  obtain ⟨N, hN, hOdd, _, hChoice⟩ := hRank n₀ hn₀ ε hε
  obtain ⟨J, hJ, K₁, hK₁, C, hC, K₂, hK₂, K, hK, j₀, hj₀, hCal⟩ :=
    hChoice 1 one_pos
  have hKpos : 0 < K := by
    rw [hK]
    exact add_pos hK₁ (lt_trans (mul_pos zero_lt_two (add_pos hC one_pos)) hK₂)
  refine ⟨N, hN, hOdd, J, hJ, K, hKpos, j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hjlt hb Site S hHistory hSmall hExplore βa hβa ha hCycles hPaths
  exact (hCal L hL a b j hab hj hjlt hb hHistory hSmall hExplore βa hβa ha hCycles hPaths).2

end Z6
