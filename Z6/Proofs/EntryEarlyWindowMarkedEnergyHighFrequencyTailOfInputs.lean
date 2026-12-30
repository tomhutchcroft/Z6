module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Assembly.PhiBounds
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Concentration.TreeConsumers
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryEarlyWindowMarkedEnergyHighFrequencyTailOfInputsAux

/-!
# Early window: the high-frequency tail of the marked energy

Conditional proof of `entry_early_window_marked_energy_high_frequency_tail`, by the argument of
ana:row-tail#high-frequency-energy with `j` in place of `λ`.

The energy outside the smooth cutoff at `R₁ = j^(-3/20)` obeys the multiplier flow. Integration
over a backward interval of length `4H` (inside the coarse interval) from the bounded initial
energy (entry:coarse) gives the outer tail; the band between `j^(-1/8)` and `2 R₁` is integrated
against the early envelope.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

open Auxiliary431

set_option linter.unusedVariables false in
theorem entry_early_window_marked_energy_high_frequency_tail_of_inputs
    (h_entry_early_window_marked_energy_multiplier_flow : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E →
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let e := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) =>
        E (torusFreqNorm θ * corrLength L b.toNNReal, b)
      let I := fun b : ℝ => ∫ θ, e b θ * q b θ ^ 2 ∂nuMeasure L b.toNNReal
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      DifferentiableAt ℝ I β ∧
      Integrable (fun θ => e β θ * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a θ) β * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * c θ) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * b θ) (nuMeasure L β) ∧
      timeDeriv L I β + (1 + 2 * vRate L β - 3 * uRate L β) * I β =
        (∫ θ, timeDeriv L (fun a => e a θ) β * q β θ ^ 2 ∂nuMeasure L β) +
        2 * (∫ θ, e β θ * q β θ * c θ ∂nuMeasure L β) +
        4 * (∫ θ, e β θ * q β θ * b θ ∂nuMeasure L β))
    (h_entry_early_window_late_fourier_bounds : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4))
    (h_entry_early_window_q_envelope : ∀ (ς Klook : ℝ) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_coarse_early_regime_v2 :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) := by
  classical
  have hK4 : 0 ≤ Klook + 4 := by linarith only [hKlook]
  let η : ℝ → ℝ := fun s => Real.smoothTransition (s - 1)
  have hη {n : ℕ∞} : ContDiff ℝ n η :=
    (Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.sub contDiff_const)
  have hη₀ : ∀ s ≤ 1, η s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hη₁ : ∀ s ≥ 2, η s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg (s - 1), Real.smoothTransition.le_one (s - 1)⟩
  obtain ⟨D, hD, hprof⟩ := Auxiliary2615.cutoff_control (hη (n := 2)) hη₀ hη₁
  obtain ⟨Lflow, -, hflow⟩ := h_entry_early_window_marked_energy_multiplier_flow (Klook + 4) hK4
  obtain ⟨_Cw, -, late⟩ := h_entry_early_window_late_fourier_bounds (Klook + 4) hK4
  obtain ⟨Cp, hCp, Lp, -, hp⟩ := late (3001 / 1000) (by norm_num)
  obtain ⟨C4, hC4, L4, -, h4⟩ := late 4 (by norm_num)
  obtain ⟨Cenv, hCenv, Lenv, -, henv⟩ :=
    h_entry_early_window_q_envelope (1 / 1000) (Klook + 4) (by norm_num) hK4
  obtain ⟨Cb, Cc, cc, -, hCc, -, Lc, -, hcoarse, hsmall, hmom, -, -⟩ :=
    h_entry_coarse_early_regime_v2
  obtain ⟨Lε, -, hε⟩ := hsmall (1 / 2) (by norm_num)
  obtain ⟨C3, hC3, L3, -, h3⟩ := hmom 3 (by norm_num)
  obtain ⟨Lw, hLw, hwin⟩ := Auxiliary2615.window (Cb := Cb) hK4
  obtain ⟨Ls, hjs⟩ := Auxiliary269.exists_entryJ_small (c₀ := 1) one_pos
    (show 0 < 1 / (20 * Cc) by positivity)
  -- Constants, all fixed before `L`.
  let Λ : ℝ := 1 + 24 * 1000 ^ 4
  let Av : ℝ := Real.sqrt (2 * C3 + 6)
  let Fcut : ℝ := 256 * D * Cenv ^ 2
  let Bc : ℝ := 4 * Cc * Av ^ 2 * Cp * Λ
  let Br : ℝ := 4 * Cenv * (Cc + C4 * Λ)
  let F : ℝ := Fcut + 16 * Bc + 32 * Br
  let Aband : ℝ := 2 * Cenv ^ 2 * ((24 : ℝ) ^ 6 + 64)
  have hF : 0 < F := by dsimp only [F, Fcut, Bc, Br, Λ, Av]; positivity
  have hAband : 0 ≤ Aband := by dsimp only [Aband]; positivity
  refine ⟨2 * F + Cc + Aband, by positivity,
    max Lw (max Lflow (max Lp (max L4 (max Lenv (max Lc (max Lε (max L3 Ls))))))),
    le_max_of_le_left hLw, ?_⟩
  intro L hL β hβ hlo hhi
  dsimp only
  simp only [max_le_iff] at hL
  obtain ⟨hLw', hLflow, hLp, hL4, hLenv, hLc, hLε', hL3', hLs⟩ := hL
  have hL1 : 1 ≤ L := hLw.trans hLw'
  have hj : 0 < entryJ L := entryJ_pos hL1
  have hj1 : entryJ L ≤ 1 := Auxiliary2615.entryJ_le_one hL1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hH0 : 0 ≤ Real.log (1 / entryJ L) :=
    Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith only [hj1])
  have hwinT := hwin L hLw'
  have hlev : entryS0 L / 32 - (Klook + 4) * Real.log (1 / entryJ L) ≤
      flowTime L β - 4 * Real.log (1 / entryJ L) := by linarith only [hlo]
  have hlev1 := (hwinT _ hlev).2
  -- The left end of the backward interval of length `4H`.
  obtain ⟨hβhalf, ar, har, hat⟩ := Auxiliary603.exists_start hL1 hβ'
    (s := flowTime L β - 4 * Real.log (1 / entryJ L))
    (by linarith only [Real.log_two_lt_d9, hlev1]) (by linarith only [hH0])
  have hCcj : Cc * entryJ L ≤ 1 / 20 := by
    have h := hjs L hLs hL1
    rw [inv_one, one_mul] at h
    calc Cc * entryJ L ≤ Cc * (1 / (20 * Cc)) := mul_le_mul_of_nonneg_left h hCc.le
      _ = 1 / 20 := by field_simp
  have hco := hcoarse L hLc
  -- The cutoff energy outside `R₁ = j^(-3/20)`.
  let R := entryJ L ^ (-(3 / 20) : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hj _
  let E (z : ℝ × ℝ) := η (z.1 / R)
  have hE : ContDiff ℝ 1 E := hη.comp (contDiff_fst.div_const R)
  let q (b : ℝ≥0) := fun k : Freq => (markedKernelHat L b k).re
  let x (b : ℝ≥0) := fun k : Freq => torusFreqNorm k * corrLength L b
  let e (b : ℝ≥0) := fun k : Freq => η (x b k / R)
  let I (b : ℝ) := ∫ k, e b.toNNReal k * q b.toNNReal k ^ 2 ∂nuMeasure L b.toNNReal
  have hec (b : ℝ≥0) : Continuous (e b) :=
    (hη (n := 0)).continuous.comp ((freq_cont.mul continuous_const).div_const R)
  have he01 (b : ℝ≥0) (k : Freq) := hη01 (x b k / R)
  have hi0 (b : ℝ≥0) : 0 ≤ I b := by
    simp only [I, Real.toNNReal_coe]
    exact integral_nonneg fun k => mul_nonneg (he01 b k).1 (sq_nonneg _)
  have hIle (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      I b ≤ markedSquareIntegral L b := by
    simp only [I, Real.toNNReal_coe, markedSquareIntegral]
    exact integral_mono (((hec b).mul ((q_cont hb).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (Auxiliary75.marked_fourier hb 0).2 fun k =>
        mul_le_of_le_one_left (sq_nonneg _) (he01 b k).2
  let speed (z : ℝ) := flowG L z * chiReal L z
  have hdiffeq (z : ℝ) (hz : z ∈ Icc ar β) :
      HasDerivAt (flowTime L) (speed z) z ∧ DifferentiableAt ℝ I z ∧
      deriv I z ≤ speed z * (F * entryJ L ^ (14 / 100 : ℝ) - I z / 2) := by
    have hz0 : 0 < z := by linarith only [har.1, hz.1]
    let b := z.toNNReal
    have hbz : (b : ℝ) = z := Real.coe_toNNReal _ hz0.le
    have hbβ : b ≤ β := NNReal.coe_le_coe.mp (by rw [hbz]; exact hz.2)
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have hbsub : ENNReal.ofReal z < criticalIntensity L := by
      rwa [← hbz, ENNReal.ofReal_coe_nnreal]
    have hbt : 0 < (b : ℝ) := hbz.symm ▸ hz0
    have hbhalf : (1 / 2 : ℝ) ≤ b := by rw [hbz]; linarith only [har.1, hz.1]
    have htb1 : flowTime L ar ≤ flowTime L b := by
      rw [hbz]; exact Auxiliary603.flowTime_mono hz.1 hbsub
    have htb2 : flowTime L b ≤ flowTime L β :=
      Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hbβ) hβ'
    have hbs : entryS0 L / 32 - (Klook + 4) * Real.log (1 / entryJ L) ≤ flowTime L b := by
      rw [← hat] at hlev; linarith only [hlev, htb1]
    have hbT : flowTime L b ≤ entryS0 L := by linarith only [htb2, hhi]
    obtain ⟨hbR, -⟩ := hwinT _ hbs
    have hGhalf : 1 / 2 ≤ flowG L b := hco.1 b hb hbR hbT
    obtain ⟨hintb, hIb⟩ := hco.2.1 b hb hbR hbT
    have hc4 := hco.2.2.2 b hb hbR hbT
    dsimp only at hc4
    obtain ⟨hGpos, -, -, -, -, -, hdS, -, -, hrates, heta, -, -, -⟩ := hc4
    have hVhalf : 1 / 2 ≤ flowV L b := by
      have h := hε L hLε' b hb hbR hbT
      have h1 := abs_nonneg (flowG L b - 1)
      have h2 := abs_nonneg (flowS L b / entryQJ L - 1)
      have h3 := neg_abs_le (flowV L b - 1)
      linarith only [h, h1, h2, h3]
    obtain ⟨hχ, -, hξ, -⟩ := Auxiliary269.stopped_facts hL1 hb hbhalf
    have hum := abs_le.mp (show |uRate L b| ≤ 1 / 20 by
      linarith only [hrates, hCcj, abs_nonneg (gRate L b), abs_nonneg (vRate L b)])
    have hvm := abs_le.mp (show |vRate L b| ≤ 1 / 20 by
      linarith only [hrates, hCcj, abs_nonneg (gRate L b), abs_nonneg (uRate L b)])
    have hH : |(uRate L b + 1) / 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hum.1], by linarith only [hum.2]⟩
    have hγ : (3 / 4 : ℝ) ≤ 1 + 2 * vRate L b - 3 * uRate L b := by linarith only [hum.2, hvm.1]
    obtain ⟨hiDb, -, -, -, -, hEq⟩ := hflow L hLflow b hb hbs hbT E hE
    -- Cutoff forcing, from the early envelope beyond `R₁`.
    have henvb := henv L hLenv b hb hbs hbT
    dsimp only at henvb
    have houter (k : Freq) (hk : R ≤ x b k) :
        q b k ≤ 2 * Cenv * entryJ L ^ (3 / 5 - 1 / 1000 : ℝ) :=
      Auxiliary2615.outer_bound hj hj1 hCenv.le hk (henvb k)
    have hcutForce := Auxiliary2615.cutoff_forcing hL1 hbt hb hGpos hdS hξ
      ((hη (n := 1)).differentiable (by norm_num)) hR hD hprof hH houter
    have hcutF : (∫ k, timeDeriv L (fun u => e u.toNNReal k) b * q b k ^ 2 ∂nuMeasure L b) ≤
        Fcut * entryJ L ^ (14 / 100 : ℝ) :=
      (le_abs_self _).trans (hcutForce.trans (Auxiliary2615.cut_scale hj hj1 hD.le))
    obtain ⟨-, hφI, hφ⟩ := hp L hLp b hb hbs hbT
    have hηb : eta1 L b ≤ ENNReal.ofReal (Cc * entryJ L ^ 2) := le_self_add.trans heta
    have hE3 : volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ 2) ≤
        ENNReal.ofReal C3 := by
      rw [Auxiliary2615.normalized_pow hb 2]
      exact ENNReal.ofReal_le_ofReal (h3 L hL3' b hb hbR hbT).2
    have hcent := centered_forcing hL1 hb hGpos hξ (by norm_num : (0 : ℝ) < 3001 / 1000)
      (P := Cc * entryJ L ^ 2) (by positivity)
      (A := Av * flowV L b ^ (-(3001 / 1000) / 4 : ℝ))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith only [hVhalf]) _)) hηb hφI
      (Auxiliary2615.vertex_test hb (by norm_num) (by norm_num) hC3 hE3) (hec b) (q_cont hb) (he01 b)
    have hϕ0 : 0 ≤ ∫ k, phi L b k ^ (3001 / 1000 : ℝ) ∂nuMeasure L b :=
      integral_nonneg fun k => Real.rpow_nonneg (phi_bounds hL1 hb k).1 _
    have hcentF : Cc * entryJ L ^ 2 * (Av * flowV L b ^ (-(3001 / 1000) / 4 : ℝ)) ^ 2 *
        (∫ k, phi L b k ^ (3001 / 1000 : ℝ) ∂nuMeasure L b) ≤
        Bc * entryJ L ^ (14 / 100 : ℝ) :=
      Auxiliary2615.cent_scale hj hj1 hCc.le hCp.le (Real.sqrt_nonneg _) hVhalf rfl hϕ0 hφ
    -- Direct forcing: the crude row bound, bounded energy, and `p = 4`.
    let bC (k : Freq) :=
      volumeBiasedComplex L b (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L b) : ℂ) *
          conj (fourierMark k A) * contactOperator L b (fourierMark k) A)
    let nC (k : Freq) := volumeBiased L b (fun A => ENNReal.ofReal
      ((((A.encard : ℝ≥0∞).toReal) / zetaReal L b) * ‖contactOperator L b (fourierMark k) A‖ ^ 2))
    have hb0 : 0 < b := by exact_mod_cast hbt
    have hcrude := marked_row_crude_square_bound L hL1 b hb0 hb
    have hnc (k : Freq) :
        nC k < ⊤ ∧ ENNReal.ofReal ((bC k).re ^ 2) ≤ ENNReal.ofReal (q b k) * nC k := by
      have hz := hcrude.1 k
      exact ⟨hz.1, (ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs ((bC k).re)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)).trans hz.2⟩
    obtain ⟨hφ4I, hφ4⟩ := (h4 L hL4 b hb hbs hbT).2
    let U : ℝ := 4 * ((Cc + C4 * (1 + Real.log (1 / entryJ L) ^ 4)) / 2)
    have hU : 0 ≤ U := by dsimp only [U]; positivity
    have hrow : (∫⁻ k, nC k ∂nuMeasure L b) ≤ ENNReal.ofReal U := by
      refine hcrude.2.trans ?_
      have hG2 : (flowG L b)⁻¹ ^ 2 ≤ 4 := by
        have h : (flowG L b)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hGpos (by norm_num)]; linarith only [hGhalf]
        calc (flowG L b)⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hGpos.le) h 2
          _ = 4 := by norm_num
      calc _ ≤ ENNReal.ofReal 4 *
            ENNReal.ofReal ((Cc + C4 * (1 + Real.log (1 / entryJ L) ^ 4)) / 2) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hG2)
              (Auxiliary2615.q_phi_lintegral hintb hIb hφ4I hφ4)
        _ = ENNReal.ofReal U := by rw [← ENNReal.ofReal_mul (by norm_num)]
    have hiIb : Integrable (fun k => e b k * q b k ^ 2) (nuMeasure L b) :=
      ((hec b).mul ((q_cont hb).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hou (k : Freq) (hk : e b k ≠ 0) :
        q b k ≤ 2 * Cenv * entryJ L ^ (3 / 5 - 1 / 1000 : ℝ) :=
      houter k (le_of_not_gt fun h => hk (hη₀ _ ((div_le_iff₀ hR).2 (by simpa using h.le))))
    have hdire := direct_forcing (A := 2 * Cenv * entryJ L ^ (3 / 5 - 1 / 1000 : ℝ)) (U := U)
      (by positivity) hU (he01 b) (q_nonneg hL1 hb) hou hnc hrow hiIb
    have hdirF : (2 * Cenv * entryJ L ^ (3 / 5 - 1 / 1000 : ℝ)) * U ≤
        Br * entryJ L ^ (14 / 100 : ℝ) :=
      Auxiliary2615.dir_scale hj hj1 hCenv.le hCc.le hC4.le le_rfl
    -- The damped energy inequality.
    have hI : I z = ∫ k, e b k * q b k ^ 2 ∂nuMeasure L b := rfl
    have hdI : DifferentiableAt ℝ I z := hbz ▸ hiDb
    refine ⟨Auxiliary603.hasDerivAt_flowTime hz0 hbsub, hdI, ?_⟩
    have hdeq : timeDeriv L I z + (1 + 2 * vRate L b - 3 * uRate L b) * I z =
        (∫ k, timeDeriv L (fun u => e u.toNNReal k) b * q b k ^ 2 ∂nuMeasure L b) +
        2 * (∫ k, e b k * q b k * centered L b k ∂nuMeasure L b) +
        4 * (∫ k, e b k * q b k * (bC k).re ∂nuMeasure L b) := by
      simpa only [I, E, e, x, q, bC, centered, Real.toNNReal_coe, hbz] using hEq
    have hinon : 0 ≤ I z := hbz ▸ hi0 b
    have hdamp : timeDeriv L I z ≤ F * entryJ L ^ (14 / 100 : ℝ) - I z / 2 := by
      rw [← hI] at hcent hdire
      dsimp only [F]
      nlinarith only [hdeq, hcutF, hcent, hcentF, hdire, hdirF,
        mul_nonneg (sub_nonneg.mpr hγ) hinon]
    rw [timeDeriv_eq _ hz0.le hbsub, derivWithin_of_mem_nhds (Ici_mem_nhds hz0)] at hdamp
    have hsv : 0 < speed z := by rw [← hbz]; exact mul_pos hGpos hχ
    simpa only [mul_comm] using (div_le_iff₀ hsv).1 hdamp
  have hsolve := damped_energy (t := flowTime L) (e := I) (T := speed) har.2
    (mul_nonneg hF.le (Real.rpow_nonneg hj.le _))
    (fun z hz => (hdiffeq z hz).1) (fun z hz => (hdiffeq z hz).2.1)
    (fun z hz => (hdiffeq z hz).2.2)
  -- The initial energy, bounded by entry:coarse, decays by `e^(-2H) = j²`.
  have hexp : Real.exp (-(flowTime L β - flowTime L ar) / 2) = entryJ L ^ (2 : ℝ) := by
    rw [hat, Real.rpow_def_of_pos hj, one_div, Real.log_inv]
    congr 1
    ring
  have ha0 : 0 ≤ ar := by linarith only [har.1]
  let a : ℝ≥0 := ar.toNNReal
  have haz : (a : ℝ) = ar := Real.coe_toNNReal _ ha0
  have haβ : a ≤ β := NNReal.coe_le_coe.mp (by rw [haz]; exact har.2)
  have hac : (a : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr haβ).trans_lt hβ
  have hta : flowTime L a = flowTime L β - 4 * Real.log (1 / entryJ L) := by rw [haz]; exact hat
  have haR := (hwinT _ (hta ▸ hlev)).1
  have haT : flowTime L a ≤ entryS0 L := by rw [hta]; linarith only [hhi, hH0]
  have hIa : I ar ≤ Cc := by
    rw [← haz]
    exact (hIle a hac).trans (hco.2.1 a hac haR haT).2
  have hIa0 : 0 ≤ I ar := by rw [← haz]; exact hi0 a
  have hj2 : entryJ L ^ (2 : ℝ) ≤ entryJ L ^ (14 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hbegin : I ar * Real.exp (-(flowTime L β - flowTime L ar) / 2) ≤
      Cc * entryJ L ^ (14 / 100 : ℝ) := by
    rw [hexp]
    exact mul_le_mul hIa hj2 (Real.rpow_nonneg hj.le _) hCc.le
  have hfinalI : I β ≤ (2 * F + Cc) * entryJ L ^ (14 / 100 : ℝ) := by
    linarith only [hsolve, hbegin]
  have hout : (∫⁻ k in {k | 2 * R < x β k}, ENNReal.ofReal (q β k ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal ((2 * F + Cc) * entryJ L ^ (14 / 100 : ℝ)) := by
    refine (tail_le_cutoff (measurableSet_lt measurable_const
      (freq_cont.mul continuous_const).measurable)
      (fun k => (he01 β k).1) (fun k hk => hη₁ _ ((le_div_iff₀ hR).2 hk.le))
      (((hec β).mul ((q_cont hβ).pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _))).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [I, Real.toNNReal_coe] using hfinalI
  have hjp : 0 ≤ entryJ L ^ (14 / 100 : ℝ) := Real.rpow_nonneg hj.le _
  refine ⟨hout.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by linarith only [hAband]) hjp)), ?_⟩
  -- The band between `j^(-1/8)` and `2 R₁`, from the early envelope at `β`.
  have henvβ := henv L hLenv β hβ (by linarith only [hlo, hH0]) hhi
  dsimp only at henvβ
  have hξβ := (Auxiliary269.stopped_facts hL1 hβ hβhalf).2.2.1
  have hband := band_energy hξβ (q_cont hβ) (q_nonneg hL1 hβ) hCenv hj hj1 fun k =>
    (henvβ k).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num))) hCenv.le)
  dsimp only at hband
  rw [show (-1 / 8 : ℝ) = -(1 / 8) by norm_num, show (-3 / 20 : ℝ) = -(3 / 20) by norm_num]
    at hband
  let r := entryJ L ^ (-(1 / 8) : ℝ)
  let Bs := {k | r < x β k ∧ x β k ≤ 2 * R}
  let O := {k | 2 * R < x β k}
  have hsub : {k | r < x β k} ⊆ O ∪ Bs := by
    intro k hk
    rcases lt_or_ge (2 * R) (x β k) with ho | hb
    · exact Or.inl ho
    · exact Or.inr ⟨hk, hb⟩
  refine (lintegral_mono_set (μ := nuMeasure L β) (f := fun k => ENNReal.ofReal (q β k ^ 2))
    hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  exact (add_le_add hout hband).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring)

end Z6
