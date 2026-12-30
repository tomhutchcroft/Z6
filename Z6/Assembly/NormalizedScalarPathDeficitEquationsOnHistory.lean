module

public import Mathlib
public import Z6.Proofs.NormalizedScalarPathDeficitEquationsOnHistoryOfInputs
public import Z6.Assembly.UniformDeficitPathErrorReductionOnHistoryV2

/-! # Normalized scalar path equations on a history -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- The residuals are the stopped ones (left sides minus right sides, third cycle mark i.succ.succ);
power-small means C j^c with c before M and before the window constants. The error bound comes
from loss:path-errors#on-history. -/
theorem normalized_scalar_path_deficit_equations_on_history (nMax : ℕ)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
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
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        ∀ (n : ℕ) [NeZero n], n ≤ nMax →
        let aₙ := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hK (b : ℝ) (r : ℕ) [NeZero r] := normalizedSecondMomentPathDeficit L b.toNNReal r
        let hA (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedMarkedPathDeficit L b.toNNReal r i
        let v := vRate L β
        let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
        let c₃ (l : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, l])
        let eH := timeDeriv L (fun b => h b n) β + aₙ * h β n -
          (((n : ℝ) + 2) * h β (n + 1) + c₂)
        let eK := timeDeriv L (fun b => hK b n) β + (aₙ + 1 + v) * hK β n -
          (((n : ℝ) + 2) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
            c₃ 1 + (1 + v / 3) * h β n)
        DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
        DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
        cycleSum L β (n + 2) (markVector [0, 1]) < ⊤ ∧
        cycleSum L β (n + 2) (markVector [0, 1, 1]) < ⊤ ∧
        ∀ i : Fin n,
          let eA := timeDeriv L (fun b => hA b n i) β + (aₙ + 1 + v) * hA β n i -
            (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
          DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
          cycleSum L β (n + 2) (markVector [0, 1, i.succ.succ]) < ⊤ ∧
          |eH| + |eK| + |eA| ≤ C * j ^ c := by
  exact normalized_scalar_path_deficit_equations_on_history_of_inputs
    uniform_deficit_path_error_reduction_on_history_v2 nMax K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv

end Z6
