module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Foundations.FlowVariables
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.BetaDifferenceOnCommonBoundaryWindow
import Z6.Proofs.CommonBoundaryLargeMiddleMass
import Z6.Proofs.CommonBoundaryDyadicShellSumAux

/-! # Common-boundary dyadic shell sum -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Triple := Finset Site × Set Site × Set Site

private theorem volumeBiased_finLift_mono {L : ℕ} {β : ℝ≥0}
    {f g : Finset Site → ℝ≥0∞} (h : ∀ C, f C ≤ g C) :
    volumeBiased L β (finLift f) ≤ volumeBiased L β (finLift g) := by
  apply Auxiliary265.volumeBiased_mono'
  intro A
  unfold finLift
  split_ifs
  · exact h _
  · rfl

private theorem shell_partition {μ : Measure Triple} {P : Triple → ℝ≥0∞}
    (hP : ∀ q, P q ≤ 1) (E : Set (Finset Site))
    (D : Finset Site → ℝ) (Y : Finset Site → Set Site → ℝ≥0∞) (a : ℝ≥0∞) :
    (∫⁻ q in {q | q.1 ∈ E}, P q ∂μ) ≤
      (μ {q | 2 < D q.1} +
        μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ a < Y q.1 q.2.1 ∧ a < Y q.1 q.2.2}) +
        ((∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ a}, P q ∂μ) +
        (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ a}, P q ∂μ)) := by
  let B : Set Triple := {q | 2 < D q.1}
  let H : Set Triple := {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ a < Y q.1 q.2.1 ∧ a < Y q.1 q.2.2}
  let U : Set Triple := {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ a}
  let V : Set Triple := {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ a}
  have hcover : {q : Triple | q.1 ∈ E} ⊆ (B ∪ H) ∪ (U ∪ V) := by
    intro q hq
    rcases lt_or_ge 2 (D q.1) with hb | hb
    · exact Or.inl (Or.inl hb)
    rcases lt_or_ge a (Y q.1 q.2.1) with hl | hl
    · rcases lt_or_ge a (Y q.1 q.2.2) with hr | hr
      · exact Or.inl (Or.inr ⟨hq, hb, hl, hr⟩)
      · exact Or.inr (Or.inr ⟨hq, hr⟩)
    · exact Or.inr (Or.inl ⟨hq, hl⟩)
  have hrestrict (A : Set Triple) : (∫⁻ q in A, P q ∂μ) ≤ μ A :=
    (lintegral_mono hP).trans_eq (setLIntegral_one A)
  calc
    _ ≤ ∫⁻ q in (B ∪ H) ∪ (U ∪ V), P q ∂μ := lintegral_mono_set hcover
    _ ≤ (∫⁻ q in B ∪ H, P q ∂μ) + (∫⁻ q in U ∪ V, P q ∂μ) := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add ((lintegral_union_le _ _ _).trans
      (add_le_add (hrestrict B) (hrestrict H))) (lintegral_union_le _ _ _)

set_option linter.unusedVariables false in
/-- The sum covers the geometric shells above `r_*`. The displayed total bound includes the
contributions from both extremes. The comparison with `λ^(3/5)` is stated with its own absolute
multiplicative constant. -/
theorem common_boundary_dyadic_shell_sum_of_inputs
    (h_common_boundary_middle_cluster_marginal :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let μ := boundaryMeasure L β
            let D := attachRate L β 1
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → H Set.univ C = ENNReal.ofReal (D C)) ∧
            μ {q | 2 < D q.1} ≤ 4 * eta1 L β ∧
            ∀ E : Set (Finset (Fin 6 → ℤ)),
              μ {q | q.1 ∈ E} =
                volumeBiased L β (finLift fun C => if C ∈ E then ENNReal.ofReal (D C ^ 2) else 0) ∧
              μ {q | q.1 ∈ E ∧ D q.1 ≤ 2} ≤
                4 * volumeBiased L β (finLift fun C => if C ∈ E then 1 else 0) ∧
              ∀ ℓ : ℝ, 0 ≤ ℓ →
                μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ ENNReal.ofReal ℓ < Y q.1 q.2.1 ∧
                  ENNReal.ofReal ℓ < Y q.1 q.2.2} =
                  volumeBiased L β (finLift fun C =>
                    if C ∈ E ∧ D C ≤ 2 then H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 else 0))
    (h_common_boundary_small_rate_overlap :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let μ := boundaryMeasure L β
            let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
                (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
            ∀ (R ℓ : ℝ), 0 < R → 0 ≤ ℓ →
            ∀ E : Set (Finset (Fin 6 → ℤ)), (∀ C ∈ E, R < (C.card : ℝ)) →
            let g (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
              ∫⁻ ω, ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v)
                ∂percolationMeasure L β
            let gSmall (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
              ∫⁻ ω, if Y C (clusterOff C ω v) ≤ ENNReal.ofReal ℓ then
                ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v) else 0
                ∂percolationMeasure L β
            let gSum := clusterAverage L β (finLift fun C =>
              if R < (C.card : ℝ) then
                ∑' v : {v : Fin 6 → ℤ // v ∉ C}, ENNReal.ofReal (attachWeight L C v) * g C v else 0)
            let bound := ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2 / R) * p₂
            (∀ (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ), gSmall C v ≤ ENNReal.ofReal (ℓ * G * x ^ 2)) ∧
            gSum = clusterAverage L β (finLift fun C =>
              if R < (C.card : ℝ) then
                ∫⁻ ω, ∑' A : clustersOff C ω,
                  ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A ^ 2
                  ∂percolationMeasure L β else 0) ∧
            gSum ≤ ENNReal.ofReal (G ^ 2 * x ^ 3 / R) * p₂ ∧
            (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound ∧
            (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound)
    (h_common_boundary_shell_contact_rate_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            let D := attachRate L β 1
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            let R (r : ℝ) := (G * x * r) ^ 2
            let rstar := d ^ (3 / 5 : ℝ)
            let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
            let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
            let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
                  ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            ∀ j : ℕ, rstar ≤ r j →
            let ρ := r j
            ∀ β₁ β₂ : ℝ≥0,
              (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
              entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
              chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
              ∀ (C : Finset (Fin 6 → ℤ)), C.Nonempty → R ρ / 4 < (C.card : ℝ) → (C.card : ℝ) ≤ R ρ →
              let v₁ := (β : ℝ) - (β₁ : ℝ)
              let v₂ := (β : ℝ) - (β₂ : ℝ)
              let k₁ := v₁ * G * ρ * x
              let k₂ := v₂ * G * (2 * ρ) * x
              let S₁ := (S β₁ C).toReal
              let S₂ := (S β₂ C).toReal
              S β₁ C < ⊤ ∧ S β₂ C < ⊤ ∧
              seedSpatialMoment L β₁ β 0 C = ENNReal.ofReal (ρ + k₁ * S₁) ∧
              seedSpatialMoment L β₂ β 0 C = ENNReal.ofReal (2 * ρ + k₂ * S₂) ∧
              0 ≤ S₁ ∧ S₁ ≤ S₂ ∧ S₂ ≤ D C ∧
              1 / 2 ≤ k₁ ∧ 1 / 2 ≤ k₂ ∧
              |1 - ρ - k₁| ≤ C₁ * d * Real.log (1 / ρ) ∧
              |1 - 2 * ρ - k₂| ≤ C₁ * d * Real.log (1 / ρ) ∧
              (∀ y : ℝ, ρ < y → 1 / 5 ≤ 1 - c₀fun (v₁ * G * x * y)) ∧
              ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
                (∀ y : ℝ, ℓ < y → y ≤ ρ →
                  ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y ∧
                  v₁ * G * x * y ≤ 1 ∧ v₂ * G * x * y ≤ 1 ∧
                  ℓ / (8 * Real.exp 1 * ρ) ≤ c₀fun (v₂ * G * x * y) - c₀fun (v₁ * G * x * y)) ∧
                H (Set.Ioi (ENNReal.ofReal ℓ)) C ≤
                  ENNReal.ofReal (8 * Real.exp 1 * (ρ / ℓ) * (S₂ - S₁) + 5 * (D C - S₁)) ∧
                H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 ≤
                  ENNReal.ofReal (C₁ * (ρ / ℓ) ^ 2 * ((S₁ - 1) ^ 2 + (S₂ - 1) ^ 2) +
                    C₁ * (D C - 1) ^ 2))
    (h_common_boundary_shell_future_volume_moment :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            let D := attachRate L β 1
            let R (r : ℝ) := (G * x * r) ^ 2
            let rstar := d ^ (3 / 5 : ℝ)
            let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
            let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
            let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
                  ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            ∀ j : ℕ, rstar ≤ r j →
            let ρ := r j
            ∀ β₁ β₂ : ℝ≥0,
              (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
              entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
              chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
              ∀ b : ℝ≥0, b = β₁ ∨ b = β₂ →
                (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → S b C < ⊤) ∧
                volumeBiased L β (finLift fun C =>
                  if (C.card : ℝ) ≤ R ρ ∧ D C ≤ 2 then ENNReal.ofReal (((S b C).toReal - 1) ^ 2)
                  else 0) ≤ ENNReal.ofReal
                    (C₁ * ρ * (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ)))
    (h_scale_exponent_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (hδ : δ ≤ 1e-8),
        ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let μ := boundaryMeasure L β
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let shellMass (ρ : ℝ) :=
          ∫⁻ q in {q | R ρ / 4 < (q.1.card : ℝ) ∧ (q.1.card : ℝ) ≤ R ρ}, P q ∂μ
        let ℓ₀ (ρ : ℝ) := G ^ (1 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ)
        let logd := Real.log (1 / d)
        let tail := G ^ (-(2 / 3) : ℝ) * rstar ^ (-(1 / 3) : ℝ) *
          (d * logd ^ 2) ^ (399 / 400 : ℝ) * logd ^ 2
        let shellBound := ENNReal.ofReal C₁ * (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
        let totalBound := ENNReal.ofReal C₁ *
          (ENNReal.ofReal (rstar + d / G) + eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
        (∀ j : ℕ, rstar ≤ r j →
          0 < ℓ₀ (r j) ∧ ℓ₀ (r j) ≤ r j ∧
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ r j →
            shellMass (r j) ≤ ENNReal.ofReal C₁ *
              (ENNReal.ofReal ((r j / ℓ) ^ 2 * r j *
                (d * Real.log (2 / r j) ^ 2) ^ (399 / 400 : ℝ)) +
                  eta1 L β + ENNReal.ofReal (ℓ / (G * r j ^ 2)) * p₂)) ∧
        (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) ≤ shellBound ∧
        boundaryMass L β ≤ totalBound ∧
        shellBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
        totalBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
        (3 / 5 : ℝ) < 399 / 400 - 1 / 5 - (2 / 3) * (2 / 7 + 8 * δ) := by
  obtain ⟨Lm, hm⟩ := h_common_boundary_middle_cluster_marginal δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lo, ho⟩ := h_common_boundary_small_rate_overlap δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨A, Lc, hcontact⟩ := h_common_boundary_shell_contact_rate_comparison δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨F, Lf, hfuture⟩ := h_common_boundary_shell_future_volume_moment δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, Le, hexponent⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨_, _, Ct, hCt, _, _, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window (3 / 5) 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Clarge, Ll, hlarge⟩ := common_boundary_large_middle_mass_of_inputs
    h_common_boundary_middle_cluster_marginal h_common_boundary_small_rate_overlap δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lgap, hgap⟩ := beta_difference_on_common_boundary_window_of_inputs
    h_stopped_scale_window (3 / 5) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  clear h_common_boundary_middle_cluster_marginal h_common_boundary_small_rate_overlap
    h_common_boundary_shell_contact_rate_comparison h_common_boundary_shell_future_volume_moment
    h_scale_exponent_lower_bound h_stopped_scale_window
  let B := 20 + max A 0 * (2 * max F 0 + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Ld, hLd⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (2 * (Ct * Real.exp 1) + 1))
  let θ := 2 / 7 + 8 * δ
  have hslack : (3 / 5 : ℝ) < 399 / 400 - 1 / 5 - (2 / 3) * θ := by dsimp [θ]; linarith
  let q := (399 / 400 - 1 / 5 - (2 / 3) * θ - 3 / 5) / 4
  let Ct' := c ^ (-(2 / 3) : ℝ) * q⁻¹ ^ 4
  let Cext := 6 * (2 + max Clarge 0)
  let C := 30 * B + 4 * Real.exp 2 + Cext + 4
  have hCext : 0 ≤ Cext := by dsimp [Cext]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, C * (4 + c⁻¹ + Ct'), max 1 (max Lm (max Lo (max Lc (max Lf (max Le (max Lw (max Ll (max Lgap Ld)))))))),
    ?_⟩
  intro L hL T hist β hβ hentry hT G x d μ p₂ P R rstar r shellMass ℓ₀ logd tail shellBound totalBound
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLm, hLo, hLc, hLf, hLe, hLw, hLl, hLgap, hLsmall⟩ := hL
  obtain ⟨_, hlookback, hbounds⟩ := hwindow L hLw T hist
  have hs₀ : 0 ≤ entryS0 L := sq_nonneg _
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβlo, hβhi, htime, _, _, hloss, _⟩ := hbounds β hβ hhalf hT
  obtain ⟨hfinP, _, _, hp, _⟩ := hloss
  have hx : 0 < x := chiReal_pos hb
  have hd : 0 < d := flowLambda_pos hL1 (by linarith) hb
  have hscale : c * d ^ (2 / 7 + 8 * δ) ≤ G := hexponent L hLe T hist β hβ hentry hT
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hscale
  have hG1 : G ≤ 1 := Auxiliary103.flowG_le_one hL1 hβ hG (Auxiliary415.hmean_of hL1 hβ)
  have hlogD : 1 ≤ logd := by
    have hlogL := hLd L hLsmall
    have htime' : Ct * Real.exp 1 ≤ flowTime L β := by
      rw [entryS0_eq] at hentry
      nlinarith only [hentry, hlogL, sq_nonneg (Real.log (rangeCount L))]
    change flowTime L β ≤ Ct / d at htime
    have hexp : Real.exp 1 ≤ 1 / d := by
      apply (le_div_iff₀ hd).2
      have hh := (le_div_iff₀ hd).mp (htime'.trans htime)
      rw [mul_assoc] at hh
      exact (mul_le_mul_iff_of_pos_left hCt).mp (by simpa only [mul_one] using hh)
    exact (Real.le_log_iff_exp_le (by positivity : 0 < 1 / d)).2 hexp
  have hd1 : d ≤ 1 := by
    have he := Real.exp_le_exp.mpr ((show (0 : ℝ) ≤ 1 by norm_num).trans hlogD)
    rw [Real.exp_zero, Real.exp_log (show 0 < 1 / d by positivity)] at he
    exact (one_mul d) ▸ (le_div_iff₀ hd).mp he
  have hrstar : 0 < rstar := Real.rpow_pos_of_pos hd _
  have hp₂ : p₂ ≤ ENNReal.ofReal (6 * d) := by
    have hf : p₂ ≠ ⊤ := ENNReal.div_ne_top hfinP.ne (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    simpa only [p₂, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ G ^ 2 * x ^ 3)] using hp
  have hη : eta1 L β ≤ ENNReal.ofReal d := by
    have heap := (hist.1.2.2.2 β β.coe_nonneg hb hhalf hT).2.2.2.1
    simp only [Real.toNNReal_coe] at heap
    exact (le_self_add.trans le_self_add).trans heap
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrle (j : ℕ) : r j ≤ 1 / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have earlier (ρ : ℝ) (hρ : rstar ≤ ρ) (hρ1 : ρ < 1) :
      ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ T ∧ chiReal L b = ρ * x := by
    obtain ⟨b₀, hb₀le, hb₀s, hb₀t⟩ := (hlookback β hβ hentry hT).2.2.2.2
    have hpos := hrstar.trans_le hρ
    have hlogs : Real.log rstar ≤ Real.log ρ := Real.log_le_log hrstar hρ
    have hlogstar : Real.log rstar = -(3 / 5) * logd := by
      dsimp only [logd, rstar]
      rw [Real.log_rpow hd, one_div, Real.log_inv]
      ring
    have hs : entryS0 L / 2 ≤ flowTime L β + Real.log ρ := by
      rw [hlogstar] at hlogs
      linarith
    obtain ⟨b, hbcrit, hbt⟩ := Auxiliary415.exists_start hL1 ((show 0 ≤ entryS0 L / 2 by positivity).trans hs)
    refine ⟨b, hbcrit, hbt ▸ hs, ?_, ?_⟩
    · rw [hbt]
      linarith only [hT, Real.log_nonpos hpos.le hρ1.le]
    · rw [← exp_flowTime (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hbcrit),
        hbt, Real.exp_add, exp_flowTime hb, Real.exp_log hpos, mul_comm]
  let D := attachRate L β 1
  let Y (C : Finset Site) (A : Set Site) := mergeRate L C A / ENNReal.ofReal (G * x)
  obtain ⟨_, hbad, hmarg⟩ := hm L hLm T hist β hβ hentry hT
  have hP (q : Triple) : P q ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_nonneg _))
  have hηsquare : eta1 L β = volumeBiased L β (finLift fun C => ENNReal.ofReal ((D C - 1) ^ 2)) := by
    unfold eta1
    rw [Auxiliary415.hmean_of hL1 hβ]
  have hshell (j : ℕ) (hj : rstar ≤ r j) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓρ : ℓ ≤ r j) :
      shellMass (r j) ≤ ENNReal.ofReal B *
        (ENNReal.ofReal ((r j / ℓ) ^ 2 * r j * (d * Real.log (2 / r j) ^ 2) ^ (399 / 400 : ℝ)) +
          eta1 L β + ENNReal.ofReal (ℓ / (G * r j ^ 2)) * p₂) := by
    let ρ := r j
    have hρ : 0 < ρ := hr j
    let E := {C : Finset Site | R ρ / 4 < (C.card : ℝ) ∧ (C.card : ℝ) ≤ R ρ}
    have hR : 0 < R ρ / 4 := by dsimp [R]; positivity
    obtain ⟨β₁, hb₁, ht₁, _, hx₁⟩ := earlier ρ hj (by linarith [hrle j])
    obtain ⟨β₂, hb₂, ht₂, _, hx₂⟩ := earlier (2 * ρ) (by linarith) (by linarith [hrle j])
    let S (b : ℝ≥0) (C : Finset Site) :=
      (∫⁻ ω, ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A *
        ENNReal.ofReal ((fun u : ℝ => if u = 0 then 1 else (1 - Real.exp (-u)) / u)
          (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
        ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
    let cut (b : ℝ≥0) (C : Finset Site) :=
      if (C.card : ℝ) ≤ R ρ ∧ D C ≤ 2 then ENNReal.ofReal (((S b C).toReal - 1) ^ 2) else 0
    let w := ρ * (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ)
    let U := (ρ / ℓ) ^ 2
    let a := ENNReal.ofReal (max A 0)
    let f := ENNReal.ofReal (max F 0)
    have hcut (b : ℝ≥0) (hb' : b = β₁ ∨ b = β₂) :
        volumeBiased L β (finLift (cut b)) ≤ f * ENNReal.ofReal w := by
      refine ((hfuture L hLf T hist β hβ hentry hT j hj β₁ β₂ hb₁ hb₂ ht₁ ht₂ hx₁ hx₂ b hb').2).trans ?_
      rw [← ENNReal.ofReal_mul (le_max_right F 0)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc F ρ]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp [w]; positivity)
    let H (I : Set ℝ≥0∞) (C : Finset Site) :=
      (∫⁻ ω, ∑' A : clustersOff C ω,
        if Y C A ∈ I then ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
    let Hℓ := H (Ioi (ENNReal.ofReal ℓ))
    let score (C : Finset Site) := ENNReal.ofReal ((D C - 1) ^ 2)
    let high (E' : Set (Finset Site)) (C : Finset Site) :=
      if C ∈ E' ∧ D C ≤ 2 then Hℓ C ^ 2 else 0
    have hpoint (C : Finset Site) : high E C ≤
          a * (ENNReal.ofReal U * (cut β₁ C + cut β₂ C) + score C) := by
      dsimp only [high]
      split_ifs with hC
      · have hcard : (0 : ℝ) < C.card := hR.trans hC.1.1
        have hcne : C.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
        have h := hcontact L hLc T hist β hβ hentry hT j hj β₁ β₂ hb₁ hb₂ ht₁ ht₂ hx₁ hx₂
          C hcne hC.1.1 hC.1.2
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := h
        have hsq := (htail ℓ hℓ hℓρ).2.2
        change Hℓ C ^ 2 ≤ _ at hsq
        refine hsq.trans ?_
        have hU : 0 ≤ U := sq_nonneg _
        have hs₁ : 0 ≤ ((S β₁ C).toReal - 1) ^ 2 := sq_nonneg _
        have hs₂ : 0 ≤ ((S β₂ C).toReal - 1) ^ 2 := sq_nonneg _
        have hD : 0 ≤ (D C - 1) ^ 2 := sq_nonneg _
        have hcutC : (C.card : ℝ) ≤ R ρ ∧ D C ≤ 2 := ⟨hC.1.2, hC.2⟩
        dsimp only [cut, score, a]
        rw [ite_eq_left hcutC, ite_eq_left hcutC, ← ENNReal.ofReal_add hs₁ hs₂, ← ENNReal.ofReal_mul hU,
          ← ENNReal.ofReal_add (by positivity) hD, ← ENNReal.ofReal_mul (le_max_right _ _)]
        apply ENNReal.ofReal_le_ofReal
        change A * U * (((S β₁ C).toReal - 1) ^ 2 + ((S β₂ C).toReal - 1) ^ 2) +
          A * (D C - 1) ^ 2 ≤ _
        calc
          _ = A * (U * (((S β₁ C).toReal - 1) ^ 2 + ((S β₂ C).toReal - 1) ^ 2) +
            (D C - 1) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact zero_le
    have hhi :
        μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ ENNReal.ofReal ℓ < Y q.1 q.2.1 ∧
          ENNReal.ofReal ℓ < Y q.1 q.2.2} ≤
          a * (ENNReal.ofReal U * (f * ENNReal.ofReal w + f * ENNReal.ofReal w) + eta1 L β) := by
      rw [(hmarg E).2.2 ℓ hℓ.le]
      refine (volumeBiased_finLift_mono hpoint).trans ?_
      have hfun : finLift (fun C => a * (ENNReal.ofReal U * (cut β₁ C + cut β₂ C) + score C)) =
          fun C => a * (ENNReal.ofReal U * (finLift (cut β₁) C + finLift (cut β₂) C) + finLift score C) := by
        funext C
        unfold finLift
        split_ifs <;> simp
      rw [hfun, volumeBiased_const_mul hβ, Auxiliary265.volumeBiased_add' hβ, volumeBiased_const_mul hβ,
        Auxiliary265.volumeBiased_add' hβ, ← hηsquare]
      exact mul_le_mul_right (add_le_add_left (mul_le_mul_right
        (add_le_add (hcut β₁ (Or.inl rfl)) (hcut β₂ (Or.inr rfl))) _) _) _
    obtain ⟨_, _, _, hlo₁, hlo₂⟩ := ho L hLo T hist β hβ hentry hT (R ρ / 4) ℓ hR hℓ.le E (fun _ hc => hc.1)
    have hcoef : ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2 / (R ρ / 4)) ≤
        8 * ENNReal.ofReal (ℓ / (G * ρ ^ 2)) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      apply ENNReal.ofReal_le_ofReal
      have heq : (β : ℝ) * ℓ * G * x ^ 2 / (R ρ / 4) = (4 * (β : ℝ)) * (ℓ / (G * ρ ^ 2)) := by
        dsimp only [R]
        field_simp [hG.ne', hx.ne', hρ.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB4 : (4 : ℝ≥0∞) + a ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 4) (le_max_right _ _)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [B]
      nlinarith only [mul_nonneg (le_max_right A 0) (le_max_right F 0)]
    have hB16 : (16 : ℝ≥0∞) ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      dsimp [B]
      nlinarith only [mul_nonneg (le_max_right A 0) (by positivity : 0 ≤ 2 * max F 0 + 1)]
    have hBaf : a * (f + f) ≤ ENNReal.ofReal B := by
      dsimp only [a, f]
      rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [B]
      nlinarith only [le_max_right A 0]
    let z := ENNReal.ofReal (ℓ / (G * ρ ^ 2)) * p₂
    have hlow₁ := hlo₁.trans (mul_le_mul_left hcoef p₂)
    have hlow₂ := hlo₂.trans (mul_le_mul_left hcoef p₂)
    rw [mul_assoc ((r j / ℓ) ^ 2)]
    change shellMass ρ ≤ ENNReal.ofReal B *
      (ENNReal.ofReal (U * w) + eta1 L β + z)
    rw [ENNReal.ofReal_mul (show 0 ≤ U from sq_nonneg _)]
    calc
      _ ≤ (4 * eta1 L β + a * (ENNReal.ofReal U * (f * ENNReal.ofReal w + f * ENNReal.ofReal w) +
          eta1 L β)) + (8 * ENNReal.ofReal (ℓ / (G * ρ ^ 2)) * p₂ +
            8 * ENNReal.ofReal (ℓ / (G * ρ ^ 2)) * p₂) :=
        (shell_partition hP E D Y (ENNReal.ofReal ℓ)).trans
          (add_le_add (add_le_add hbad hhi) (add_le_add hlow₁ hlow₂))
      _ = (a * (f + f) * (ENNReal.ofReal U * ENNReal.ofReal w) +
          (4 + a) * eta1 L β) + 16 * z := by dsimp only [z]; ring
      _ ≤ _ := by
        have hh := add_le_add
          (add_le_add (mul_le_mul_left hBaf (ENNReal.ofReal U * ENNReal.ofReal w))
            (mul_le_mul_left hB4 (eta1 L β))) (mul_le_mul_left hB16 z)
        simpa only [← mul_add] using hh
  let t := G ^ (-(2 / 3) : ℝ) * rstar ^ (-(1 / 3) : ℝ) * (d * logd ^ 2) ^ (399 / 400 : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbal (j : ℕ) (hj : rstar ≤ r j) :=
    Auxiliary104.balanced_shell hG hG1 hd hd1 hlogD hj (hrle j)
  have hsum :
      (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) ≤
        ENNReal.ofReal (30 * B) * (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail) := by
    apply Auxiliary104.dyadic_sum_le hd hB ht hlogD
    intro j hj
    obtain ⟨hl, hlle, hbal₁, hbal₂⟩ := hbal j hj
    refine (hshell j hj (ℓ₀ (r j)) hl hlle).trans ?_
    have hlast : ENNReal.ofReal (ℓ₀ (r j) / (G * r j ^ 2)) * p₂ ≤ 6 * ENNReal.ofReal t := by
      calc
        _ ≤ ENNReal.ofReal (ℓ₀ (r j) / (G * r j ^ 2)) * ENNReal.ofReal (6 * d) :=
          mul_le_mul_right hp₂ _
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ℓ₀ (r j) / (G * r j ^ 2)),
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
          exact ENNReal.ofReal_le_ofReal hbal₂
    apply mul_le_mul_right
    calc
      _ ≤ 4 * ENNReal.ofReal t + eta1 L β + 6 * ENNReal.ofReal t := by
        apply add_le_add _ hlast
        apply add_le_add_left
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal hbal₁
      _ = _ := by ring
  have hCsum : 30 * B ≤ C := by dsimp only [C]; linarith only [hB, hCext, Real.exp_pos 2]
  have hShell : (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) ≤ shellBound :=
    hsum.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCsum) _)
  have hstar1 : rstar < 1 := by
    apply Real.rpow_lt_one hd.le _ (by norm_num)
    by_contra! h
    have hh : 1 / d ≤ 1 := (div_le_iff₀ hd).2 (by simpa using h)
    linarith only [hlogD, Real.log_nonpos (by positivity : 0 ≤ 1 / d) hh]
  obtain ⟨b, hbcrit, hbtime, hbT, hbχ⟩ := earlier rstar le_rfl hstar1
  obtain ⟨hgaplo, hgaphi⟩ :=
    hgap L hLgap T hist β hβ hhalf hT rstar le_rfl hrstar hstar1 b hbcrit hbtime hbχ
  have hbβ : b ≤ β := NNReal.coe_le_coe.mp (sub_nonneg.mp
    ((div_nonneg (sub_nonneg.mpr hstar1.le) (by positivity)).trans hgaplo))
  have hcutgap : ((β : ℝ) - b) * Real.sqrt (R rstar) ≤ 1 := by
    change ((β : ℝ) - b) * Real.sqrt ((G * x * rstar) ^ 2) ≤ 1
    rw [Real.sqrt_sq (by positivity)]
    change (β : ℝ) - b ≤ 1 / (G * rstar * x) at hgaphi
    exact (le_div_iff₀ (show 0 < G * x * rstar by positivity)).mp (by
      simpa only [mul_right_comm G rstar x] using hgaphi)
  let Eₛ := {C : Finset Site | (C.card : ℝ) ≤ R rstar}
  let Uₛ : Set Triple := {q | q.1 ∈ Eₛ ∧ D q.1 ≤ 2}
  have hsmall :
      (∫⁻ q in Uₛ, P q ∂μ) ≤ ENNReal.ofReal ((4 * Real.exp 2) * rstar) := by
    have hcut := Auxiliary104.small_middle_cutoff (show 0 ≤ R rstar from sq_nonneg _)
      (hbounds b hbcrit hbtime hbT).1 hbβ hcutgap hβ
    have hconv : volumeBiased L β (finLift fun C => if C ∈ Eₛ then 1 else 0) =
        volumeBiased L β (fun C => if (C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (R rstar) then 1 else 0) := by
      rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
      congr 1
      refine tsum_congr fun C => ?_
      simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (show 0 ≤ R rstar from sq_nonneg _)]
      rfl
    have hratio : chiReal L b / chiReal L β = rstar := by rw [hbχ]; exact mul_div_cancel_right₀ _ hx.ne'
    rw [hratio] at hcut
    calc
      _ ≤ μ Uₛ := (lintegral_mono hP).trans_eq (setLIntegral_one _)
      _ ≤ 4 * volumeBiased L β (finLift fun C => if C ∈ Eₛ then 1 else 0) := (hmarg Eₛ).2.1
      _ ≤ _ := by
        rw [hconv, mul_assoc (4 : ℝ) (Real.exp 2) rstar,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hcut _
  let Uₗ : Set Triple := {q | R (1 / 8) < (q.1.card : ℝ) ∧ D q.1 ≤ 2}
  have hlarge' : (∫⁻ q in Uₗ, P q ∂μ) ≤ ENNReal.ofReal (Cext * (d / G)) := by
    obtain ⟨_, hhigh, _, htotal⟩ := hlarge L hLl T hist β hβ hentry hT
    have hh : (∫⁻ q in Uₗ, P q ∂μ) ≤ 2 * p₂ + ENNReal.ofReal (Clarge / G) * p₂ :=
      htotal.trans (add_le_add_left hhigh _)
    have hdiv : d ≤ d / G := (le_div_iff₀ hG).2 (by nlinarith only [hd, hG1, mul_nonneg hd.le (sub_nonneg.mpr hG1)])
    have hCL : 0 ≤ max Clarge 0 := le_max_right _ _
    calc
      _ ≤ 2 * ENNReal.ofReal (6 * (d / G)) +
          ENNReal.ofReal (max Clarge 0 / G) * ENNReal.ofReal (6 * d) := by
        apply hh.trans
        exact add_le_add (mul_le_mul_right (hp₂.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hdiv (by norm_num)))) _)
          (mul_le_mul (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) hG.le))
            hp₂ zero_le zero_le)
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ max Clarge 0 / G),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [Cext]
        ring
  let V : Set Triple := {q | 2 < D q.1}
  let U (j : ℕ) : Set Triple :=
    if rstar ≤ r j then {q | R (r j) / 4 < (q.1.card : ℝ) ∧ (q.1.card : ℝ) ≤ R (r j)} else ∅
  have hcover : (Set.univ : Set Triple) ⊆ ((Uₛ ∪ Uₗ) ∪ V) ∪ ⋃ j, U j := by
    intro z _
    rcases lt_or_ge 2 (D z.1) with hb' | hb'
    · exact Or.inl (Or.inr hb')
    rcases le_or_gt (z.1.card : ℝ) (R rstar) with hs | hs
    · exact Or.inl (Or.inl (Or.inl ⟨hs, hb'⟩))
    rcases le_or_gt (z.1.card : ℝ) (R (1 / 8)) with htop | htop
    · obtain ⟨j, hj, hl, hu⟩ := Auxiliary104.dyadic_shell_cover (mul_pos hG hx) hrstar hs htop
      right
      have hj' : rstar ≤ r j := hj
      exact Set.mem_iUnion.mpr ⟨j, by simpa only [U, ite_eq_left hj', Set.mem_ofPred_eq] using And.intro hl hu⟩
    · exact Or.inl (Or.inl (Or.inr ⟨htop, hb'⟩))
  have hshells_le :
      (∫⁻ q in ⋃ j, U j, P q ∂μ) ≤
        (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) := by
    refine (lintegral_iUnion_le U P).trans_eq ?_
    refine tsum_congr fun j => ?_
    by_cases hj : rstar ≤ r j
    · simp only [U, ite_eq_left hj, shellMass]
    · simp only [U, ite_eq_right hj, setLIntegral_empty]
  have hMass : boundaryMass L β ≤ totalBound := by
    have hV : (∫⁻ q in V, P q ∂μ) ≤ 4 * eta1 L β :=
      ((lintegral_mono hP).trans_eq (setLIntegral_one _)).trans hbad
    have hηlog : 4 * eta1 L β ≤ 4 * (eta1 L β * ENNReal.ofReal logd) := by
      exact mul_le_mul_right (le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hlogD)) _
    have hCₛ : 4 * Real.exp 2 ≤ C := by dsimp only [C]; linarith only [hB, hCext, Real.exp_pos 2]
    have hCₗ : Cext ≤ C := by dsimp only [C]; linarith only [hB, Real.exp_pos 2]
    have hCη : 4 + 30 * B ≤ C := by dsimp only [C]; linarith only [hB, hCext, Real.exp_pos 2]
    change (∫⁻ q, P q ∂μ) ≤ _
    rw [← setLIntegral_univ]
    calc
      _ ≤ ∫⁻ q in ((Uₛ ∪ Uₗ) ∪ V) ∪ ⋃ j, U j, P q ∂μ := lintegral_mono_set hcover
      _ ≤ (ENNReal.ofReal ((4 * Real.exp 2) * rstar) + ENNReal.ofReal (Cext * (d / G)) +
          4 * eta1 L β) + ENNReal.ofReal (30 * B) *
            (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail) :=
        (lintegral_union_le _ _ _).trans (add_le_add ((lintegral_union_le _ _ _).trans
          (add_le_add ((lintegral_union_le _ _ _).trans (add_le_add hsmall hlarge')) hV))
          (hshells_le.trans hsum))
      _ ≤ totalBound := by
        dsimp only [totalBound]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.exp 2),
          ENNReal.ofReal_mul (by dsimp [Cext]; positivity : 0 ≤ Cext),
          ENNReal.ofReal_add hrstar.le (by positivity : 0 ≤ d / G)]
        calc
          _ ≤ ENNReal.ofReal (4 * Real.exp 2) * ENNReal.ofReal rstar +
            ENNReal.ofReal Cext * ENNReal.ofReal (d / G) + 4 * (eta1 L β * ENNReal.ofReal logd) +
            ENNReal.ofReal (30 * B) * (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail) :=
            add_le_add_left (add_le_add_right hηlog _) _
          _ = ENNReal.ofReal (4 * Real.exp 2) * ENNReal.ofReal rstar +
            ENNReal.ofReal Cext * ENNReal.ofReal (d / G) +
            ENNReal.ofReal (4 + 30 * B) * (eta1 L β * ENNReal.ofReal logd) +
            ENNReal.ofReal (30 * B) * ENNReal.ofReal tail := by
            rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 4) (by positivity), ENNReal.ofReal_ofNat]
            ring
          _ ≤ _ := by
            have hh := add_le_add (add_le_add
              (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCₛ) (ENNReal.ofReal rstar))
                (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCₗ) (ENNReal.ofReal (d / G))))
              (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCη) (eta1 L β * ENNReal.ofReal logd)))
              (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCsum) (ENNReal.ofReal tail))
            simpa only [← mul_add] using hh
  have hGsmall : d / G ≤ c⁻¹ * rstar := by
    have hθ : θ ≤ 2 / 5 := by dsimp [θ]; linarith
    calc
      _ ≤ d / (c * d ^ θ) := div_le_div_of_nonneg_left hd.le (by positivity) hscale
      _ = c⁻¹ * d ^ (1 - θ) := by
        rw [div_mul_eq_div_div_swap, Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv, mul_comm c⁻¹]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity)
  have hlogsmall : d * logd ≤ 3 * rstar := by
    calc
      _ ≤ d * ((2 / 5 : ℝ)⁻¹ * d ^ (-(2 / 5) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Auxiliary104.log_le_power hd (by norm_num)) hd.le
      _ = (5 / 2) * rstar := by
        rw [show d * ((2 / 5 : ℝ)⁻¹ * d ^ (-(2 / 5) : ℝ)) =
          (5 / 2) * (d ^ (1 : ℝ) * d ^ (-(2 / 5) : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hd]
        norm_num [rstar]
      _ ≤ _ := by linarith only [hrstar.le]
  have htailsmall : tail ≤ Ct' * rstar := Auxiliary104.tail_le_power hd hlogD hc hscale hslack
  have hηsmall : eta1 L β * ENNReal.ofReal logd ≤ ENNReal.ofReal (3 * rstar) := by
    refine (mul_le_mul_left hη _).trans ?_
    rw [← ENNReal.ofReal_mul hd.le]
    exact ENNReal.ofReal_le_ofReal hlogsmall
  have hTotalBound : totalBound ≤ ENNReal.ofReal (C * (4 + c⁻¹ + Ct') * rstar) := by
    dsimp only [totalBound]
    rw [mul_assoc C, ENNReal.ofReal_mul hC]
    apply mul_le_mul_right
    have hreal : (4 + c⁻¹ + Ct') * rstar = (rstar + c⁻¹ * rstar) + 3 * rstar + Ct' * rstar := by ring
    have htail0 : 0 ≤ Ct' * rstar := by dsimp only [Ct']; positivity
    rw [hreal, ENNReal.ofReal_add (by positivity : 0 ≤ rstar + c⁻¹ * rstar + 3 * rstar) htail0,
      ENNReal.ofReal_add (by positivity : 0 ≤ rstar + c⁻¹ * rstar) (by positivity : 0 ≤ 3 * rstar)]
    exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (add_le_add_right hGsmall _)) hηsmall)
      (ENNReal.ofReal_le_ofReal htailsmall)
  refine ⟨?_, hShell, hMass, ?_, hTotalBound, hslack⟩
  · intro j hj
    obtain ⟨hl, hle, _⟩ := hbal j hj
    exact ⟨hl, hle, fun ℓ hℓ hℓle =>
      (hshell j hj ℓ hℓ hℓle).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith only [hB, hCext, Real.exp_pos 2] : B ≤ C)) _)⟩
  · exact le_trans (by
      dsimp only [shellBound, totalBound]
      rw [add_assoc]
      exact mul_le_mul_right le_add_self _) hTotalBound

end Z6
