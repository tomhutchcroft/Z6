module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.WideBallOperatorProfile
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.WideBallOperatorTail
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
public import Z6.Assembly.ProjectedAttachmentOperatorTransport
public import Z6.Assembly.StoppedCoarseOperatorProfile
public import Z6.Assembly.ScalarFourierProfileComparison
public import Z6.Assembly.ScalarFourierReciprocalEstimate
public import Z6.Assembly.ScalarFourierAttachmentRatioEstimate
public import Z6.Proofs.AlternatingKernelRayleighErrorAlt
public import Z6.Assembly.PrimitiveBoundaryMassEstimates
public import Z6.Assembly.StoppedScaleWindow

/-! # Operator profile on the wide ball -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1193

namespace Auxiliary2850

set_option linter.unusedVariables false in

theorem core
    (h_projected_attachment_operator_transport : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
          (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
        let G := flowG L β
        let err₀ := C * Real.exp (-h / 2) +
          C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
        let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
        IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
        (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
        ∀ k (c : ℝ), 0 < c →
          (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
          op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral))
    (h_stopped_coarse_operator_profile : ∀ (τ : ℝ) (_hτ : 0 < τ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let err := F22.operatorProfileError L
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntrySigmaFourthMoment Cσ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let d := flowLambda L β
        let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
        let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
        |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
        ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_scalar_fourier_reciprocal_estimate : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cσ : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntrySigmaFourthMoment Cσ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let d := flowLambda L β
        let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
        |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d)
    (h_scalar_fourier_attachment_ratio_estimate : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cσ : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntrySigmaFourthMoment Cσ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let d := flowLambda L β
        let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d))
    (h_alternating_kernel_rayleigh_error : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let u := normalizedMark L β θ
        let Bu := markedBlock L β (fun _ _ _ _ => 1) u
        Integrable (fun q => conj (u q.1) * Bu q.1) (rootedLaw L β) ∧
        markVariance L β θ < ⊤ ∧ boundaryMass L β < ⊤ ∧
        ‖clusterInner L β u Bu - markRayleigh L β θ ^ 2‖ ≤
          ((markVariance L β θ).toReal + (boundaryMass L β).toReal) / phi L β θ)
    (h_primitive_boundary_mass_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        let d := flowLambda L β
        boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)) := by
  obtain ⟨C, hC, L₁, htransport⟩ :=
    h_projected_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L₂, hcoarse⟩ := h_stopped_coarse_operator_profile (1 / 200) (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨A, hA, L₃, hscalar⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨B, hB, L₄, hrecip⟩ :=
    h_scalar_fourier_reciprocal_estimate δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨E, hE, L₅, hratio⟩ :=
    h_scalar_fourier_attachment_ratio_estimate δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨D, hD, L₆, hboundary⟩ :=
    h_primitive_boundary_mass_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, _, -, Cw, -, _, -, L₇, hscale⟩ :=
    h_stopped_scale_window (1 / 72) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  let U := Real.sqrt (C + C * (Real.sqrt (1 / c ^ 3) + D) + C * (8 * D))
  let F := 1 + D + A + 256 * B + 16384 * E + U + |Cop|
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hF : 0 < F := by unfold F; positivity
  have hFA : A ≤ F := by unfold F; linarith only [hD, hB, hE, hU, abs_nonneg Cop]
  have hFD : 1 + D ≤ F := by unfold F; linarith only [hA, hB, hE, hU, abs_nonneg Cop]
  have hFB : 256 * B ≤ F := by unfold F; linarith only [hD, hA, hE, hU, abs_nonneg Cop]
  have hFE : 16384 * E ≤ F := by unfold F; linarith only [hD, hA, hB, hU, abs_nonneg Cop]
  have hFU : U ≤ F := by unfold F; linarith only [hD, hA, hB, hE, abs_nonneg Cop]
  have hFC : Cop ≤ F := by unfold F; linarith only [hD, hA, hB, hE, hU, le_abs_self Cop]
  obtain ⟨η, hη, hsmall⟩ := Auxiliary435.thresholds Cw F
  obtain ⟨n, hn₁, hn⟩ := Auxiliary265.exists_entryJ_small c₀ (η / 2) (by positivity)
  refine ⟨10 * F, by positivity,
    max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) (max L₇ n)), ?_⟩
  intro L hL T H Hop Hcyc β hβ hstart hT err k hk
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hL₁,hL₂⟩,hL₃,hL₄⟩,⟨hL₅,hL₆⟩,hL₇,hnL⟩ := hL
  have hL := hn₁.trans hnL
  have hηL := (hn L hnL).trans_lt (half_lt_self hη)
  have hj : entryJ L < η := lt_of_le_of_lt
    (le_mul_of_one_le_left (entryJ_pos hL).le (one_le_inv₀ hc₀ |>.mpr hc₀₁)) hηL
  have hjop := (mul_le_mul_of_nonneg_right hFC
    (Real.rpow_pos_of_pos (entryJ_pos hL) (1 / 288)).le).trans
      (hsmall _ (entryJ_pos hL) hj).2.2.2
  obtain ⟨hβ₀, hle⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hstart hT
  let d := flowLambda L β
  have hd : 0 < d := (Auxiliary269.stopped_facts hL hβ hβ₀).2.1
  obtain ⟨hd₁, hεw, htiny, hε₁⟩ := hsmall d hd (hle.trans_lt hηL)
  let ε := F * d ^ (1 / 288 : ℝ)
  let m := d ^ (1 / 16 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hd _
  have hsmallD : D * d ^ (1 / 288 : ℝ) ≤ 1 / 200 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hFD] : D ≤ F) (by positivity)).trans hε₁
  have hlog : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd).mpr hd₁)
  obtain ⟨-, hwin, hall⟩ := hscale L hL₇ T H
  obtain ⟨-, -, -, hcomp, s, hsβ, hslo, htime⟩ := hwin β hβ hstart hT
  have hh : flowTime L β - flowTime L s = 1 / 72 * Real.log (1 / d) := by
    rw [htime, sub_sub_cancel]
  have hslt : s < β := hsβ.lt_of_ne fun he => by
    rw [he, sub_self] at hh
    exact (ne_of_lt (by positivity : 0 < 1 / 72 * Real.log (1 / d))) hh
  have hh' : flowTime L β - flowTime L s ≤ Real.log (1 / d) / 2 := by
    rw [hh]
    linarith only [hlog]
  obtain ⟨hint, -, hproj⟩ := htransport L hL₁ T H s β hslt hβ hstart hT hh'
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [Auxiliary269.one_le_entryS0 hL, hstart]
  have hG : c * d ^ (0.287 : ℝ) ≤ flowG L β := (hall β hβ hhalf hT).2.2.2.1
  have hG₀ : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG
  have hmass := hboundary L hL₆ T H Hop
  have hmβ := hmass β hβ hhalf hT
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmβ.2).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hscrit : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hsβ).trans_lt hβ
  have hspos : 0 < s := NNReal.coe_pos.mp
    (lt_of_lt_of_le (by norm_num) (hall s hscrit hslo
      ((Auxiliary269.time_mono hsβ (susceptibility_lt_top hβ).ne).trans hT)).1)
  -- Both the compression and the scalar differential inequality hold across entry.
  have hwindow (b : ℝ≥0) (hb : b ∈ Set.Icc s β) :
      (boundaryMass L b).toReal ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) ∧
      ((markRayleigh L b k).re - 1) * phi L b k ≤ phi L b k + m ∧
      F22.clusterOperatorNorm L b k (fun f =>
        let g := markedBlock L b (fun _ _ _ _ => 1) (f - markProjection L b k f)
        g - markProjection L b k g) ≤ 1 / 16 := by
    have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hsb := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hbc).ne
    have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
    have hlo := hslo.trans hsb
    have hlen := (sub_le_sub_left hsb (flowTime L β)).trans_eq hh
    obtain ⟨hlam, hg, -⟩ := hcomp b hb.2 hlen
    have hdb := (Auxiliary269.stopped_facts hL hbc (hall b hbc hlo hbT).1).2.1
    obtain ⟨hb₁, hb₂⟩ := hmass b hbc hlo hbT
    have hbpos := hspos.trans_le hb.1
    obtain ⟨hglobal, hboth⟩ := window_operators hL hbpos hbc Hop hjop hlo
      (fun hafter => (hcoarse L hL₂ T H Hop Hcyc b hbc hafter hbT).2.2.2) k
    refine ⟨Auxiliary435.window_mass hD hd hG₀ hdb hlam (hg.trans hεw) hb₂, ?_, hboth⟩
    obtain ⟨hdbm, hbm⟩ := mass_small hD hd hd₁.le hdb hlam hsmallD htiny hb₁
    have hv := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (variance_le H hbc hlo hbT k)).trans_eq (ENNReal.toReal_ofReal hdb.le)
    refine slope_bound hL (⟨b, hbpos, hbc⟩, k) hglobal
      ((h_alternating_kernel_rayleigh_error L hL b hbc k).2.2.2.trans ?_)
    rw [two_mul]
    exact div_le_div_of_nonneg_right (add_le_add (hv.trans hdbm) hbm) (phi_bounds hL hbc k).1
  have hI := Auxiliary435.discounted_integral hspos hsβ hβ
    (show 0 ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) by positivity)
    (fun b hb => (hwindow b hb).1) hint
  have hσ := Auxiliary1191.entry_sigma hL H
  have hR : max 1 (torusFreqNorm k * corrLength L β) ≤ 4 * d ^ (-(1 / 128 : ℝ)) := by
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁.le
      (show -(1 / 128 : ℝ) ≤ 0 by norm_num)
    exact max_le (by linarith only [h]) (hk.trans (by linarith only [h]))
  obtain ⟨-, -, -, hp, -⟩ := hscalar L hL₃ T H hσ β hβ hstart hT k hR
  have hterminal : 2 * m ≤ Real.exp (-(flowTime L β - flowTime L s)) * phi L β k := by
    apply terminal_lower hd hd₁.le hA hh (by unfold torusFreqNorm corrLength; positivity) hk
      ((mul_le_mul_of_nonneg_right hFA (by positivity)).trans hε₁)
    rw [← Auxiliary460.psi_eq]
    exact hp
  have hball := backward hL hspos hβ hm (fun b hb => (hwindow b hb).2.1) hterminal
  have hleft := hproj k m hm (fun b hb => ⟨hball b hb, (hwindow b hb).2.2⟩)
  -- Combine the left projection and the parallel component by self-adjointness.
  let p : Auxiliary386.Point L := (⟨β, hspos.trans_le hsβ, hβ⟩, k)
  rw [mul_assoc]
  refine Auxiliary1191.low_error hL p hε
    (Auxiliary1191.transport_small hc hd hd₁ hC hD hG hm le_rfl hε hreal hI
      (transport_rate hd hd₁.le hC hD hh hFU) hleft) ?_
  obtain ⟨hi, ha⟩ := scalar_rates hd hd₁.le (le_max_left _ _) hR hB hE hFB hFE
  have hrec := (hrecip L hL₄ T H hσ β hβ hstart hT k hR).trans hi
  have hatt := (hratio L hL₅ T H hσ β hβ hstart hT k hR).2.trans ha
  have hε' : ε ≤ 1 / 2 := hε₁.trans (by norm_num)
  refine Auxiliary1191.parallel_close hL hβ k hD hm hε' hd (parallel_rate hd hd₁.le hD hFD)
    (hball β ⟨hsβ, le_rfl⟩) hrec ?_ (variance_le H hβ hhalf hT k) hmβ.1
    (h_alternating_kernel_rayleigh_error L hL β hβ k).2.2.2
  simpa only [F22.scalarAttachmentRatio, Real.toNNReal_coe] using hatt
end Auxiliary2850

set_option linter.unusedVariables false in
theorem wide_ball_operator_profile (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)) := by
  exact Auxiliary2850.core projected_attachment_operator_transport stopped_coarse_operator_profile
    scalar_fourier_profile_comparison scalar_fourier_reciprocal_estimate
    scalar_fourier_attachment_ratio_estimate
    (fun L hL β hβ θ => alternating_kernel_rayleigh_error hL hβ θ)
    primitive_boundary_mass_estimates stopped_scale_window
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6

end
