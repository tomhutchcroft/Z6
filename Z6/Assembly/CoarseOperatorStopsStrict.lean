module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.WideBallOperatorTail
import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Assembly.WindowAttachmentOperatorTransport
public import Z6.Assembly.ScalarFourierProfileComparison
public import Z6.Proofs.AlternatingKernelRayleighErrorAlt
public import Z6.Assembly.PrimitiveBoundaryMassEstimates
public import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.PhiBounds
import Z6.Proofs.FourierVarianceThresholds

/-!
# Strict improvement of the coarse operator stops

Choose the fixed time span first, and a scaled radius large enough that all exterior frequencies
stay above the cutoff.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1191

namespace Auxiliary2767

set_option linter.unusedVariables false in

theorem core
    (h_window_attachment_operator_transport : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
    (∀ k (c : ℝ), 0 < c →
      (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
      op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral)) ∧
    ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
      op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral))
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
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
    (h_alternating_kernel_rayleigh_error : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let u := normalizedMark L β θ
    let Bu := markedBlock L β (fun _ _ _ _ => 1) u
    Integrable (fun q => conj (u q.1) * Bu q.1) (rootedLaw L β) ∧
    markVariance L β θ < ⊤ ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β u Bu - markRayleigh L β θ ^ 2‖ ≤
      ((markVariance L β θ).toReal + (boundaryMass L β).toReal) / phi L β θ)
    (h_primitive_boundary_mass_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
    boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    pstop β < 1 / 16 ∧ fstop β < 1 / 100 ∧ ∀ k, err β k ≤ ENNReal.ofReal τ := by
  let ε := min τ (1 / 200) / 10
  have hε : 0 < ε := by unfold ε; positivity
  have he : 10 * ε ≤ τ ∧ 10 * ε ≤ 1 / 200 := by
    rw [show 10 * ε = min τ (1 / 200) by unfold ε; ring]
    exact ⟨min_le_left .., min_le_right ..⟩
  have hε₁ : ε ≤ 1 / 2 := by linarith only [he.2]
  obtain ⟨C, hC, L₁, htransport⟩ :=
    h_window_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨A, hA, L₂, hscalar⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨D, hD, L₃, hboundary⟩ :=
    h_primitive_boundary_mass_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, _, -, Cw, -, _, -, L₄, hscale⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨H, hH, R, hR, hCε, hcutR, htail⟩ := choose_window (C := C) (R₀ := R₀) hε
  let m := (2 + (2 * R) ^ 2 / 12)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hm₁ : m ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [sq_nonneg (2 * R)])
  let S := max A Cop
  have hS : 0 < S := hA.trans_le (le_max_left _ _)
  obtain ⟨η, hη, hsmall⟩ := thresholds hε hCε S R D c m Cw
  obtain ⟨n, hn⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < η / 4 by positivity)
  refine ⟨max (max L₁ L₂) (max (max L₃ L₄) (max n 1)), ?_⟩
  intro L hL T hist prof β hβ hstart hT Mark op B perp left both err square ratio pstop fstop stopped stop
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL₁,hL₂⟩, ⟨hL₃,hL₄⟩, hnL, hL⟩ := hL
  have hηL := hn L hnL hL
  have hj : entryJ L < η := lt_of_le_of_lt
    (le_mul_of_one_le_left (entryJ_pos hL).le (one_le_inv₀ hc₀ |>.mpr hc₀₁))
    (by linarith only [hηL, hη])
  obtain ⟨hβ₀, hdle⟩ := Auxiliary269.lambda_le_of_stopped hL hist hβ hstart hT
  let d := flowLambda L β
  have hd : 0 < d := (Auxiliary269.stopped_facts hL hβ hβ₀).2.1
  have hdη : 2 * d < η := by linarith only [hdle, hηL, hη]
  obtain ⟨hd₁, hlen, hεw, -, -, -, hpar, htr⟩ :=
    hsmall d hd (by linarith only [hdη, hd])
  have hβpos : 0 < β := NNReal.coe_pos.mp (by linarith only [hβ₀])
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [hstart, Auxiliary269.one_le_entryS0 hL]
  obtain ⟨-, hwin, hall⟩ := hscale L hL₄ T hist
  obtain ⟨-, -, -, hcomp, b₀, hb₀, hb₀lo, ht₀⟩ := hwin β hβ hstart hT
  have hb₀c := (ENNReal.coe_le_coe.mpr hb₀).trans_lt hβ
  have hb₀T := (Auxiliary269.time_mono hb₀ (susceptibility_lt_top hβ).ne).trans hT
  have hb₀pos : 0 < b₀ := NNReal.coe_pos.mp
    (lt_of_lt_of_le (by norm_num) (hall b₀ hb₀c hb₀lo hb₀T).1)
  obtain ⟨s, h₀s, hsβ, hh⟩ := shorten hb₀pos hb₀ hβ hH (by
    rw [ht₀, sub_sub_cancel, one_mul]
    linarith only [hlen, hH])
  have hsc := (ENNReal.coe_le_coe.mpr hsβ.le).trans_lt hβ
  have hslo := hb₀lo.trans (Auxiliary269.time_mono h₀s (susceptibility_lt_top hsc).ne)
  have hG : c * d ^ (0.287 : ℝ) ≤ flowG L β := (hall β hβ hhalf hT).2.2.2.1
  have hG₀ : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG
  have hmass := hboundary L hL₃ T hist prof
  have hmβ := hmass β hβ hhalf hT
  have hmreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmβ.2).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hwindow (b : ℝ≥0) (hb : b ∈ Set.Icc s β) :
      (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L / 2 ≤ flowTime L b ∧
      flowTime L b ≤ flowTime L β ∧ 0 < flowLambda L b ∧ flowLambda L b < η ∧
      (boundaryMass L b).toReal ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) ∧
      ∀ k, torusFreqNorm k * corrLength L β * Real.exp (-H / 2) / 2 ≤
        torusFreqNorm k * corrLength L b ∧
        torusFreqNorm k * corrLength L b ≤ 2 * (torusFreqNorm k * corrLength L β) := by
    have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hsb := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hbc).ne
    have hbβ := Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne
    have hlo := hslo.trans hsb
    have hl := (sub_le_sub_left hsb (flowTime L β)).trans_eq hh
    obtain ⟨hlam, hg, hξ, -⟩ := hcomp b hb.2 (by
      rw [one_mul]
      linarith only [hlen, hl, hH])
    have hdb := (Auxiliary269.stopped_facts hL hbc (hall b hbc hlo (hbβ.trans hT)).1).2.1
    refine ⟨hbc, hlo, hbβ, hdb, hlam.trans_lt hdη, ?_, fun k => ?_⟩
    · exact Auxiliary435.window_mass hD hd hG₀ hdb hlam (hg.trans hεw)
        (hmass b hbc hlo (hbβ.trans hT)).2
    · exact window_geometry (xiSqReal_nonneg L β) (by unfold torusFreqNorm; positivity)
        (sub_nonneg.mpr hbβ) hl (hξ.trans hεw)
  obtain ⟨hint, -, hproj, hfull⟩ := htransport L hL₁ T hist s β hsβ hβ hstart hT (hh.le.trans hlen)
  have hI := Auxiliary435.discounted_integral (hb₀pos.trans_le h₀s) hsβ.le hβ
    (show 0 ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) by positivity)
    (fun b hb => (hwindow b hb).2.2.2.2.2.1) hint
  have hscal := hscalar L hL₂ T hist (entry_sigma hL hist)
  -- On the enlarged ball use the entry scalar bounds up to entry time,
  -- and the scalar comparison thereafter.
  have hball (b : ℝ≥0) (hb : b ∈ Set.Icc s β) (k : UnitAddTorus (Fin 6))
      (hk : torusFreqNorm k * corrLength L β ≤ R) :
      m ≤ phi L b k ∧ |(phi L b k)⁻¹ - 1 - (torusFreqNorm k * corrLength L b) ^ 2 / 12| ≤ ε ∧
      |F22.scalarAttachmentRatio L b k - 1| ≤ ε := by
    obtain ⟨hbc, hlo, hbβ, hdb, hηb, -, hgeom⟩ := hwindow b hb
    have hx := (hgeom k).2.trans (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2))
    have hmx : max 1 (torusFreqNorm k * corrLength L b) ≤ 2 * R := max_le (by linarith only [hR]) hx
    have hs : |(phi L b k)⁻¹ - 1 - (torusFreqNorm k * corrLength L b) ^ 2 / 12| ≤ ε ∧
        |F22.scalarAttachmentRatio L b k - 1| ≤ ε := by
      rcases le_total (entryS0 L) (flowTime L b) with hafter | hbefore
      · obtain ⟨h₁, -, -, hr, hi, ha, -⟩ := hsmall _ hdb hηb
        obtain ⟨-, hi', ha', -⟩ := hscal b hbc hafter (hbβ.trans hT) k (hmx.trans hr)
        obtain ⟨h₁', h₂'⟩ := scalar_bounds hdb h₁ hR hS (le_max_left A Cop) hx hi ha
        refine ⟨hi'.trans h₁', ?_⟩
        simpa only [F22.scalarAttachmentRatio, Real.toNNReal_coe] using ha'.trans h₂'
      · obtain ⟨h₁, -, -, hr, hi, ha, -⟩ := hsmall _ (entryJ_pos hL) hj
        have hlo' : entryS0 L / 32 ≤ flowTime L b := by
          linarith only [Auxiliary269.one_le_entryS0 hL, hlo]
        obtain ⟨-, -, -, -, hi', ha'⟩ := (prof b hbc hlo' hbefore).2.2.1 k (hmx.trans hr)
        obtain ⟨h₁', h₂'⟩ := scalar_bounds (entryJ_pos hL) h₁ hR hS (le_max_right A Cop) hx hi ha
        exact ⟨hi'.trans h₁', ha'.trans h₂'⟩
    obtain ⟨-, -, hp, hp'⟩ := phi_bounds hL hbc k
    exact ⟨phi_lower (by unfold torusFreqNorm corrLength; positivity) hx (hp.trans_le hp') hε₁ hs.1, hs⟩
  have herr (k : UnitAddTorus (Fin 6)) : err β k ≤ ENNReal.ofReal (10 * ε) := by
    let p : Auxiliary386.Point L := (⟨β, hβpos, hβ⟩, k)
    by_cases hk : torusFreqNorm k * corrLength L β ≤ R
    · have hleft := hproj k m hm (by
        intro b hb
        obtain ⟨hbc, hlo, hbβ, -⟩ := hwindow b hb
        refine ⟨(hball b hb k hk).1, ?_⟩
        exact (le_iSup (fun j => op b j (both b j)) k).trans (stop b hbc hlo hbβ).2.1)
      rw [hh] at hleft
      refine low_error hL p hε
        (transport_small hc hd hd₁ hC hD hG hm le_rfl hε hmreal hI htr hleft) ?_
      obtain ⟨hlo, hi, ha⟩ := hball β ⟨hsβ.le, le_rfl⟩ k hk
      have hv := (hist.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hhalf hT).2.2.2.1
      rw [Real.toNNReal_coe] at hv
      have hvar : markVariance L β k ≤ ENNReal.ofReal d :=
        (le_iSup (markVariance L β) k).trans ((le_add_self).trans hv)
      exact parallel_close hL hβ k hD hm hε₁ hd hpar hlo hi ha hvar hmβ.1
        (h_alternating_kernel_rayleigh_error L hL β hβ k).2.2.2
    · have hk' := le_of_not_ge hk
      have hB := hfull k (by
        intro b hb
        obtain ⟨hbc, hlo, hbβ, -, -, -, hgeom⟩ := hwindow b hb
        have hR₀k : R₀ ≤ torusFreqNorm k * corrLength L b :=
          hcutR.trans ((by gcongr : R * Real.exp (-H / 2) / 2 ≤
            torusFreqNorm k * corrLength L β * Real.exp (-H / 2) / 2).trans (hgeom k).1)
        have ht : op b k (B b) ≤ fstop b := le_iSup_of_le k (le_iSup_of_le hR₀k le_rfl)
        refine (ht.trans (stop b hbc hlo hbβ).2.2).trans ?_
        exact ENNReal.div_le_div_left (by norm_num) _)
      rw [hh] at hB
      refine high_error hL p hε ?_
        ((Auxiliary386.profile_le p (zero_lt_one.trans_le hR) hk').trans htail)
      apply transport_small hc hd hd₁ hC hD hG hm hm₁ hε hmreal hI htr
      rw [one_mul]
      exact hB
  obtain ⟨hp, hf⟩ := strict_of_error hL (⟨β, hβpos, hβ⟩, 0) hR₀ hcut
    (fun k => (herr k).trans (ENNReal.ofReal_le_ofReal he.2))
  exact ⟨hp, hf, fun k => (herr k).trans (ENNReal.ofReal_le_ofReal he.1)⟩

end Auxiliary2767

theorem coarse_operator_stops_strict (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    pstop β < 1 / 16 ∧ fstop β < 1 / 100 ∧ ∀ k, err β k ≤ ENNReal.ofReal τ := by
  exact Auxiliary2767.core window_attachment_operator_transport scalar_fourier_profile_comparison
    (fun L hL β hβ θ => alternating_kernel_rayleigh_error hL hβ θ) primitive_boundary_mass_estimates stopped_scale_window
    τ R₀ hτ hR₀ hcut δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop

end Z6

end
