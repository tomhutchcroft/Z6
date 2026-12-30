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
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.FiniteRankPathDeficitCrudeBoundsOnHistoryAux2
import Z6.Assembly.NormalizedRemovalPivotalMomentsOnHistory
import Z6.Assembly.PathSwitchingCollapseIdentity
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

/-! Crude finite-rank path deficit bounds for
`loss:descent#crude-bounds#on-history`. -/

public section
open Classical Filter MeasureTheory UnitAddTorus
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
open Auxiliary2696

theorem finite_rank_path_deficit_crude_bounds_on_history (N : ℕ) (ν : ℝ) (hν : 0 < ν)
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
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
            (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
            C * j ^ (-ν) := by
  intro M
  let νc := min ν 1
  have hνc : 0 < νc := lt_min hν zero_lt_one
  have hνcν : νc ≤ ν := min_le_left _ _
  have hνc1 : νc ≤ 1 := min_le_right _ _
  obtain ⟨r, hr⟩ := exists_nat_ge (2 / (νc / 2))
  have hr' : 2 ≤ (r : ℝ) * (νc / 2) := (div_le_iff₀ (by positivity : 0 < νc / 2)).mp hr
  have hrem (m : ℕ) := normalized_removal_pivotal_moments_on_history m (νc / 2)
    (by positivity) (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpiv M
  choose Jw hJw Kw hKw Cw jw hjw hw using hrem
  let u : Finset (Fin (N + 2)) := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let J := max (4 * N + 6) (max (2 * r + 4) (u.sup' hu (fun m : Fin (N + 2) => Jw m)))
  let K₁ := u.sup' hu (fun m : Fin (N + 2) => Kw m)
  let jr := u.inf' hu (fun m => jw m)
  have hK₁ : 0 < K₁ := by
    dsimp [K₁]
    let m : Fin (N + 2) := ⟨0, by omega⟩
    exact (hKw m).trans_le (Finset.le_sup' (fun m : Fin (N + 2) => Kw m) (Finset.mem_univ m))
  have hjr0 : 0 < jr := by
    dsimp [jr]
    exact (Finset.lt_inf'_iff hu (f := fun m : Fin (N + 2) => jw m) (a := (0 : ℝ))).mpr (fun m _ => (hjw m).1)
  have hKle (m : Fin (N + 2)) : Kw m ≤ K₁ := by
    dsimp [K₁]
    exact Finset.le_sup' (fun m : Fin (N + 2) => Kw m) (Finset.mem_univ m)
  have hjrle (m : Fin (N + 2)) : jr ≤ jw m := Finset.inf'_le _ (Finset.mem_univ m)
  have hjr1 : jr < 1 := by
    let m : Fin (N + 2) := ⟨0, by omega⟩
    exact (hjrle m).trans_lt (hjw m).2
  have hJwJ (m : Fin (N + 2)) : Jw m ≤ J := by
    have hs : u.sup' hu (fun m : Fin (N + 2) => Jw m) ≤ J :=
      (le_max_right (2 * r + 4) _).trans (le_max_right (4 * N + 6) _)
    exact (Finset.le_sup' (fun m : Fin (N + 2) => Jw m) (Finset.mem_univ m)).trans hs
  let scale := (c₀⁻¹ : ℝ) ^ (1 - νc / 2)
  let SR := ∑ m ∈ Finset.range (N + 2), |Cw m| * scale
  let SS := ∑ m ∈ Finset.range (2 * (N + 1) + 1), ∑ a ∈ Finset.range (r + 3),
    pivotalSpatialConstant Cmom Cpiv m a
  let SV := ∑ k ∈ Finset.range (2 * r + 3), |Cmom (k + 1)|
  let C := 1 + 4 ^ (2 * (N + 2)) + 4 ^ (2 * (r + 2)) +
    (max M 1) ^ (2 * (N + 2)) + SR + SS + SV
  have hscale : 0 ≤ scale := Real.rpow_nonneg (inv_nonneg.mpr hc₀.le) _
  have hSR : 0 ≤ SR := by dsimp [SR]; positivity
  have hSS : 0 ≤ SS := by
    dsimp [SS]
    apply Finset.sum_nonneg
    intro m hm
    apply Finset.sum_nonneg
    intro a ha
    exact pivotalSpatialConstant_nonneg _ _ _ _
  have hSV : 0 ≤ SV := by dsimp [SV]; positivity
  have h4N : 0 ≤ (4 : ℝ) ^ (2 * (N + 2)) := by positivity
  have h4r : 0 ≤ (4 : ℝ) ^ (2 * (r + 2)) := by positivity
  have hM0 : 0 ≤ (max M 1) ^ (2 * (N + 2)) := by positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hCSR : SR ≤ C := by dsimp [C]; linarith
  have hCSS : SS ≤ C := by dsimp [C]; linarith
  have hCSV : SV ≤ C := by dsimp [C]; linarith
  have hd : (4 : ℝ) ^ (2 * (1 + r + 1)) ≤ C := by
    dsimp [C]
    have he : 2 * (1 + r + 1) = 2 * (r + 2) := by omega
    rw [he]
    linarith
  have hMpow : (max M 1) ^ (2 * (N + 2)) ≤ C := by
    dsimp [C]
    linarith
  have hCr (m : ℕ) (hm : m < N + 2) : |Cw m| * scale ≤ C := by
    have hs : |Cw m| * scale ≤ SR := Finset.single_le_sum
      (fun i _ => mul_nonneg (abs_nonneg _) hscale) (Finset.mem_range.mpr hm)
    exact hs.trans hCSR
  have hCs (m a : ℕ) (hm : m < 2 * (N + 1) + 1) (ha : a < r + 3) :
      pivotalSpatialConstant Cmom Cpiv m a ≤ C := by
    have hs : pivotalSpatialConstant Cmom Cpiv m a ≤ SS := by
      apply (Finset.single_le_sum (fun i _ => by
        exact pivotalSpatialConstant_nonneg _ _ _ _) (Finset.mem_range.mpr ha)).trans
      exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => by
        exact pivotalSpatialConstant_nonneg _ _ _ _)) (Finset.mem_range.mpr hm)
    exact hs.trans hCSS
  have hCv (k : ℕ) (hk : k < 2 * r + 3) : |Cmom (k + 1)| ≤ C :=
    (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hk)).trans hCSV
  let yg := min 1 (2 * c₀)
  let jGrowth := (yg ^ ((7 : ℝ) / 2)) / (C₀ + 1)
  let j₀ := min jr jGrowth
  have hyg0 : 0 < yg := lt_min zero_lt_one (by positivity)
  have hyg1 : yg ≤ 1 := min_le_left _ _
  have hjG : 0 < jGrowth := div_pos (Real.rpow_pos_of_pos hyg0 _) (by positivity)
  have hj₀0 : 0 < j₀ := lt_min hjr0 hjG
  have hj₀1 : j₀ < 1 := (min_le_left _ _).trans_lt hjr1
  refine ⟨J, by omega, K₁, hK₁, crudeConstant C * (c₀⁻¹ : ℝ) ^ νc,
    mul_pos (crudeConstant_pos hC0) (Real.rpow_pos_of_pos (inv_pos.mpr hc₀) _), j₀,
    ⟨hj₀0, hj₀1⟩, ?_⟩
  intro L hL a b j hab hj hjj htime Site S hpack hsmall hsmall' β hβ hstart n _ hn i
  have hβcrit : (β : ℝ≥0∞) < criticalIntensity L := hβ.1
  have H := hpack β hβ
  dsimp only at H
  rcases H with ⟨hlam0, hlam1, hG0, hG1, hV0, hV1, hBM, hrate, heta, hlossP,
    hloss, hbeta0, hbeta1, hrange, hclock, hmom, hsquare, hdelta, hlow, hthree,
    hop, hhs, hH, hboundary, hY2, hYk, hpair, hpairbase, hpiv, hdouble, hexp⟩
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβcrit)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβcrit))
  have hξ : 0 < corrLength L β := (Auxiliary269.stopped_facts hL hβcrit hbeta0).2.2.1
  have hG : 0 < flowG L β := hc₀.trans_le hG0
  have hb0 : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith [hbeta0])
  have hB : 0 < flowB L β := by
    change 0 < Real.sqrt (zetaReal L β / chiReal L β ^ 2) / flowG L β
    exact div_pos (Real.sqrt_pos.mpr (div_pos hζ (pow_pos hχ _))) hG
  have hk : 0 < clockScale L β := div_pos (mul_pos hG hχ) (Auxiliary631.switchingFactor_pos hL hb0)
  have hl : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlam0
  have hj1 : j ≤ 1 := by have := hjj.trans_le (min_le_left _ _); linarith
  have hjG : j < jGrowth := hjj.trans_le (min_le_right _ _)
  have hjG' : (C₀ + 1) * j < yg ^ ((7 : ℝ) / 2) := by
    calc
      _ < (C₀ + 1) * jGrowth := mul_lt_mul_of_pos_left hjG (by positivity)
      _ = _ := by dsimp [jGrowth]; field_simp
  have hlamYG : flowLambda L β ≤ yg ^ ((7 : ℝ) / 2) := by
    calc
      _ ≤ C₀ * j := hlam1
      _ ≤ (C₀ + 1) * j := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hj.le
      _ ≤ _ := hjG'.le
  have hl1 : flowLambda L β ≤ 1 := hlamYG.trans (Real.rpow_le_one hyg0.le hyg1 (by norm_num))
  have hgr : flowLambda L β ^ (2 / 7 : ℝ) / 2 ≤ flowG L β := by
    have hp : flowLambda L β ^ (2 / 7 : ℝ) ≤ yg := by
      calc
        _ ≤ (yg ^ ((7 : ℝ) / 2)) ^ (2 / 7 : ℝ) :=
          Real.rpow_le_rpow hl.le hlamYG (by norm_num)
        _ = yg := by rw [← Real.rpow_mul hyg0.le]; norm_num
    have hc : flowLambda L β ^ (2 / 7 : ℝ) / 2 ≤ c₀ := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      calc
        _ ≤ yg := hp
        _ ≤ 2 * c₀ := min_le_right _ _
        _ = c₀ * 2 := by ring
    exact hc.trans hG0
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((one_le_div hj).mpr hj1)
  have hpow (k : ℕ) (hk' : k ≤ 2 * (N + 2)) : flowB L β ^ k ≤ C :=
    (pow_le_pow_left₀ hB.le (hBM.trans (le_max_left M 1)) k).trans
      ((pow_le_pow_right₀ (le_max_right M 1) hk').trans hMpow)
  have hremove (m : ℕ) (hm : m < N + 2) :
      Rm L β m ≤ ENNReal.ofReal (C * flowLambda L β ^ (1 - νc / 2)) := by
    let mi : Fin (N + 2) := ⟨m, hm⟩
    have hjrem : j < jw mi := (hjj.trans_le (min_le_left _ _)).trans_le (hjrle mi)
    have hs : a + Kw mi * Real.log (1 / j) ≤ flowTime L β :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (hKle mi) hlog) a).trans hstart
    have hi := hw m L hL a b j hab hj hjrem htime
    have hi' := hi (fun γ hγ => by
      have HH := hpack γ hγ
      dsimp only at HH
      rcases HH with ⟨hl0, hl1, hG0', hG1', hV0', hV1', hBM', hrate', heta',
        hlossP', hloss', hbeta0', hbeta1', hrange', hclock', hmom', hsquare',
        hdelta', hlow', hthree', hop', hhs', hH', hboundary', hY2', hYk', hpair',
        hpairbase', hpiv', hdouble', hexp'⟩
      refine ⟨hG0', hBM', heta', hlossP', hloss', hbeta0', hbeta1', ?_, ?_⟩
      · intro k hk1 hkJ
        exact ⟨(hmom' k hk1 (hkJ.trans (hJwJ ⟨m, hm⟩))).1,
          (hmom' k hk1 (hkJ.trans (hJwJ ⟨m, hm⟩))).2.1⟩
      · intro q hq1 hqJ U u
        exact hpiv' q hq1 (hqJ.trans (hJwJ ⟨m, hm⟩)) U u) β hβ hs
    have hr := hi'.2.2.1
    rw [Rm_eq]
    simp only [Auxiliary568.rInt, Auxiliary533.psiE, sub_zero, ENNReal.ofReal_pow
      ((show ∀ a : ℕ, 0 ≤ (a : ℝ) / clockScale L β from fun a => by positivity) _) _]
    simp only [ENNReal.rpow_natCast] at hr
    have he : 0 ≤ 1 - νc / 2 := by linarith
    have hcj : j ≤ c₀⁻¹ * flowLambda L β := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₀]
      simpa only [mul_comm] using hlam0
    have hpow' : j ^ (1 - νc / 2) ≤ (c₀⁻¹) ^ (1 - νc / 2) * flowLambda L β ^ (1 - νc / 2) := by
      calc
        _ ≤ (c₀⁻¹ * flowLambda L β) ^ (1 - νc / 2) := Real.rpow_le_rpow hj.le hcj he
        _ = _ := Real.mul_rpow (inv_nonneg.mpr hc₀.le) hl.le
    have hreal : Cw m * j ^ (1 - νc / 2) ≤ C * flowLambda L β ^ (1 - νc / 2) := by
      calc
        _ ≤ |Cw m| * j ^ (1 - νc / 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hj.le _)
        _ ≤ |Cw m| * ((c₀⁻¹) ^ (1 - νc / 2) * flowLambda L β ^ (1 - νc / 2)) :=
          mul_le_mul_of_nonneg_left hpow' (abs_nonneg _)
        _ = (|Cw m| * scale) * flowLambda L β ^ (1 - νc / 2) := by dsimp [scale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCr m hm) (Real.rpow_nonneg hl.le _)
    exact hr.trans (ENNReal.ofReal_le_ofReal hreal)
  have hvol (k : ℕ) (hk' : k ≤ 2 * (0 + r + 1)) :
      Vm L β k ≤ ENNReal.ofReal C ∧
      (volumeMoment L β (k + 1)).toReal ≤ C * (chiReal L β * zetaReal L β ^ k) := by
    have hkJ : k + 1 ≤ J := by
      have hreq : 2 * r + 4 ≤ J := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hz := (hmom (k + 1) (by omega) hkJ).2.1
    simp only [Nat.add_sub_cancel] at hz
    have hle : Cmom (k + 1) ≤ C := (le_abs_self _).trans (hCv k (by omega))
    rw [Vm_eq, Auxiliary2967.volumeBiased_normalizedVolume_pow hβcrit]
    exact ⟨ENNReal.ofReal_le_ofReal (hz.trans hle),
      (div_le_iff₀ (by positivity)).mp (hz.trans hle)⟩
  have hpm (m : ℕ) (hm : m ≤ 2 * (n - 1)) (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 1 + r + 1) :
      Pm L β m a ≤ ENNReal.ofReal (C * chiReal L β * flowB L β ^ m) := by
    have hsp := (hmom (2 * a) (by omega) (by
      have hreq : 2 * r + 4 ≤ J := (le_max_left _ _).trans (le_max_right _ _)
      omega)).2.2.1
    have hv := (hmom (2 * m + 2) (by omega) (by
      have hreq : 4 * N + 6 ≤ J := le_max_left _ _
      omega)).2.1
    have hp : 0 < m → ∀ (U : Finset Site) (u : Site), _ := fun hm0 => by
      have hq : 2 * m ≤ J := by
        have hreq : 4 * N + 6 ≤ J := le_max_left _ _
        omega
      exact hpiv (2 * m) (by omega) hq
    have hb := pivotal_spatial_bound L hL β hβcrit hbeta0 hG hξ hB hk Cmom Cpiv m a ha
      (by simpa only [show 2 * m + 2 - 1 = 2 * m + 1 by omega] using hv) hp hsp
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCs m a (by omega) (by omega)) hχ.le) (pow_nonneg hB.le _)))
  have hcol : Auxiliary568.Coll L β n := by
    apply Auxiliary568.collapse hβcrit (Auxiliary631.switchingFactor_pos hL hb0) hk
    intro f hf
    have hs := ((path_switching_collapse_identity L hL β hb0 hβcrit n).1
      (fun A b c _ => f A b c) ⟨fun _ _ _ => measurable_const, by
        intro A b c ω x
        have he : A.map (Equiv.addLeft x).toEmbedding = A.image (· + x) := by ext; simp [add_comm]
        rw [he, add_comm x b, add_comm x c]
        exact hf A b c x⟩).1
    rw [← Auxiliary568.mass_eq]
    simpa only [mul_one, Auxiliary568.row] using hs
  have hmain := crude_bound νc hνc r 0 1 (by omega) hr' (2 / 7 : ℝ) (by norm_num) C hd
    (hpow _ (by omega)) hL hβcrit hC1 hχ hζ hξ hG hl hl1 hk hB.le hrange hcol
    (hpow _ (by omega)) hgr (hremove (n - 1) (by omega)) hvol hpm
  calc
    _ ≤ crudeConstant C * flowLambda L β ^ (-νc) := hmain i
    _ ≤ crudeConstant C * ((c₀⁻¹) ^ νc * j ^ (-νc)) := by
      apply mul_le_mul_of_nonneg_left _ (crudeConstant_pos hC0).le
      have hp := Real.rpow_le_rpow (mul_pos hc₀ hj).le hlam0 hνc.le
      rw [Real.mul_rpow hc₀.le hj.le] at hp
      rw [Real.rpow_neg hl.le, Real.inv_rpow hc₀.le, Real.rpow_neg hj.le]
      have hi : (flowLambda L β ^ νc)⁻¹ ≤ (c₀ ^ νc * j ^ νc)⁻¹ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hl _)
          (mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hj _))).mpr hp
      simpa only [mul_inv] using hi
    _ ≤ crudeConstant C * ((c₀⁻¹) ^ νc * j ^ (-ν)) := by
      apply mul_le_mul_of_nonneg_left _ (crudeConstant_pos hC0).le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hj hj1 (neg_le_neg hνcν))
        (Real.rpow_nonneg (inv_nonneg.mpr hc₀.le) _)
    _ = crudeConstant C * (c₀⁻¹) ^ νc * j ^ (-ν) := by ring

end Z6
