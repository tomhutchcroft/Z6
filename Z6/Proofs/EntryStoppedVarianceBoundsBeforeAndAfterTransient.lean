module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
import Z6.Assembly.ChiBijection
import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EntryStoppedDriftDecayAndStopImprovementAux
import Z6.Proofs.EntryStoppedForcingBeforeVarianceTransientAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkHeatKernel

/-! # Variance bounds on the stopped entry interval -/

public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem threshold_of_eventually {P : ℕ → Prop}
    (h : ∀ᶠ L in atTop, 1 ≤ L ∧ P L) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → P L := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 h
  exact ⟨L₀, (hL₀ L₀ le_rfl).1, fun L hL => (hL₀ L hL).2⟩

private theorem triangle_small {B : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, B * entryJ L * (1 + entryS0 L) ≤ 1 / 1000 := by
  filter_upwards [eventually_ge_atTop 1,
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (2 * B)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))] with L hL hsmall
  have hR := one_le_entryR hL
  have hR4 : 1 ≤ entryR L ^ 4 := one_le_pow₀ hR
  have hR24 : entryS0 L ≤ entryR L ^ 4 := pow_le_pow_right₀ hR (by decide)
  calc
    _ ≤ B * entryJ L * (2 * entryR L ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hB (entryJ_pos hL)).le
    _ = (2 * B) * (entryJ L * entryR L ^ 4) := by ring
    _ ≤ _ := hsmall.le

private theorem late_decay {c R t : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (ht : (2 / c) * R ≤ t) : Real.exp (-c * t) * R ^ 2 ≤ 1 := by
  have htime : 2 * R ≤ c * t := by
    have h := mul_le_mul_of_nonneg_left ht hc.le
    rwa [← mul_assoc, mul_div_cancel₀ 2 hc.ne'] at h
  have hpow : R ^ 2 ≤ Real.exp (2 * R) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (zero_le_one.trans hR)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)) 2
  calc
    _ ≤ Real.exp (-c * t) * Real.exp (2 * R) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-c * t + 2 * R) := (Real.exp_add ..).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

set_option linter.unusedVariables false in
/-- The stronger estimates are after a fixed multiple of R past tₑ. The transient constants may depend
on the fixed square stop. -/
theorem entry_stopped_variance_bounds_before_and_after_transient_of_inputs
    (h_entry_early_variance_damping :
      ∀ (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K3 := fun β =>
            let τ := twoPoint L β
            J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
          let K4 := fun β =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          te ≤ T →
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
            c₀ ≤ flowG L β ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
            twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
            (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
            99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
            |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
            (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
            (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal
              (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 2 +
              C * entryJ L ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal
              (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 4 +
              C * entryJ L ^ 2 * entryR L ^ 2))
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
      ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
      ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C > (0 : ℝ),
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
        let τ := twoPoint L β
        let χ := chiReal L β
        let j := entryJ L
        let qJ := entryQJ L
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L γ → chiReal L γ ≤ χ →
          1 / 2 ≤ flowG L γ ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
          twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
          stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
        (let K1 := J ⋆ᵣ₊ τ
         let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
         let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
         (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
         (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
         (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
         (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
         (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
         0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (h_entry_coarse_bootstrap_setup :
      ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
      ∀ Cstar : ℝ, Cmin ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
          ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
        let T := sInf (insert (entryS0 L) exits)
        (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
        0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
        stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
        stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
        |gRate L βe| ≤ Cg * entryJ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
    :
    ∃ εmax C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K : ℝ, 0 < Cearly ∧ 0 < K ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let τ := twoPoint L β
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z
      let A := ⨆ θ, markVariance L β θ
      H ≤ ENNReal.ofReal (Cearly * j * (1 + flowTime L β)) ∧
      A ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 2) ∧
      eta2 L β ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 4) ∧
      (te + K * R ≤ flowTime L β →
        A + eta1 L β ≤ ENNReal.ofReal (C * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)) := by
  obtain ⟨εd, D, hεd, _, hD, dyadic⟩ := h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨_, _, dy⟩ := dyadic 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨εb, _, Cmin, hεb, _, _, _, setup⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨W, g, radius, hW, hg, _, heat⟩ := entry_walk_heat_kernel
  obtain ⟨S, _, square⟩ := Auxiliary1332.square hD hW hg
  let B := max 1 S
  have hB : 1 ≤ B := le_max_left _ _
  have hDB : 0 < D * B := mul_pos hD (zero_lt_one.trans_le hB)
  have hDDB : D ≤ D * B := le_mul_of_one_le_right hD.le hB
  obtain ⟨c, M, hc, hM, Lvar, _, damp⟩ :=
    h_entry_early_variance_damping (1 / 2) (D * B) (by norm_num) hDB
  obtain ⟨_, _, entryScale⟩ := Auxiliary1332.initial one_pos one_pos
  refine ⟨min (1 / 100) (min εd εb), 4 * M,
    lt_min (by norm_num) (lt_min hεd hεb), (min_le_left _ _).trans (by norm_num),
    by positivity, ?_⟩
  intro ε₀ Cstar hε hεmax _hCstar
  have hεsmall : ε₀ ≤ 1 / 100 := hεmax.trans (min_le_left _ _)
  obtain ⟨hεd', hεb'⟩ := le_min_iff.mp (hεmax.trans (min_le_right _ _))
  let E := max 1 Cstar
  have hE : 1 ≤ E := le_max_left _ _
  obtain ⟨Lcoarse, _, coarseAt⟩ := dy ε₀ E hε hεd' hE
  obtain ⟨Lfixed, _, fixedAt⟩ := dy ε₀ B hε hεd' hB
  obtain ⟨Lsetup, _, setupAt⟩ := setup ε₀ hε hεb' Cmin le_rfl
  refine ⟨max (D * B) (2 * M), 2 / c, hDB.trans_le (le_max_left _ _), by positivity, ?_⟩
  apply threshold_of_eventually
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lcoarse,
    eventually_ge_atTop Lfixed, eventually_ge_atTop Lsetup, eventually_ge_atTop Lvar,
    square (D * E) (mul_pos hD (zero_lt_one.trans_le hE)), entryScale,
    triangle_small hDB] with L hL hcoarse hfixed hsetup hvar hsquare hscale htriangle
  refine ⟨hL, ?_⟩
  intro βe te J K4 stop₁ stop₂ stop₃ good T hteT hTS history β hβ heβ hβT j R τ H A
  have hj : 0 < j := entryJ_pos hL
  have hR : 1 ≤ R := one_le_entryR hL
  have hec : (βe : ℝ≥0∞) < criticalIntensity L := (setupAt L hsetup).1
  have hq : 0 < entryQJ L := (setupAt L hsetup).2.2.2.2.1
  obtain ⟨hehalf, helo, hehi, -⟩ := hscale
  have hepos : 0 < βe := NNReal.coe_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hehalf)
  have mono := Real.strictMonoOn_log.comp (chi_bijection hL).1 (fun _ h => chiReal_pos h.2)
  have afterEntry (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) : βe ≤ b :=
    (mono.le_iff_le ⟨βe.coe_nonneg, Auxiliary1332.sub hec⟩ ⟨b.coe_nonneg, Auxiliary1332.sub hb⟩).mp ht
  have coarseHistory (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (he : te ≤ flowTime L b) (ht : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧
      stop₃ b ≤ ENNReal.ofReal (E * j * chiReal L b) := by
    obtain ⟨h₁, h₂, h₃⟩ := history b hb he ht
    exact ⟨h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 Cstar) hj.le)
      (chiReal_pos (Auxiliary1332.sub hb)).le))⟩
  have coarseBounds := coarseAt L hcoarse T hteT hTS coarseHistory
  obtain ⟨-, hJint, hJmass, hJlow, hJhigh⟩ := heat L hL
  -- The Fourier square estimate makes the history coefficient independent of Cstar.
  have fixedHistory (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (he : te ≤ flowTime L b) (ht : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧
      stop₃ b ≤ ENNReal.ofReal (B * j * chiReal L b) := by
    obtain ⟨h₁, h₂, -⟩ := history b hb he ht
    have hχ := chiReal_pos (Auxiliary1332.sub hb)
    refine ⟨h₁, h₂, (hsquare hJint hJmass ?_ βe b hepos (afterEntry b hb he)
      hb (ht.trans hTS) helo hehi ?_ ?_).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 S) hj.le)
          hχ.le))⟩
    · intro θ
      exact (le_total (torusFreqNorm θ) (radius / L)).imp
        (fun hlo => (hJlow θ hlo).1) (hJhigh θ)
    · intro y hy
      have hyc := (ENNReal.coe_le_coe.mpr hy).trans_lt hb
      have hyχ := one_le_chiReal (Auxiliary1332.sub hyc)
      have hyT := (Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy) (Auxiliary1332.sub hb)).trans ht
      obtain ⟨hPast, -, -, -, hTri, -, -, -, -, hDef⟩ := coarseBounds y hyc hyχ hyT
      obtain ⟨hG, -, -, hSquare⟩ := hPast y hyc hyχ le_rfl
      exact ⟨hG, hDef, hTri, hSquare⟩
    · intro y hy
      have hyc := (ENNReal.coe_le_coe.mpr hy.2).trans_lt hb
      have hyχ := one_le_chiReal (Auxiliary1332.sub hyc)
      have hye := Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy.1) (Auxiliary1332.sub hyc)
      have hyT := (Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy.2) (Auxiliary1332.sub hb)).trans ht
      have hS := (abs_le.mp (show |flowS L y / entryQJ L - 1| ≤ ε₀ by
        have h := (history y hyc hye hyT).1
        dsimp only [stop₁] at h
        linarith only [h, abs_nonneg (flowG L y - 1), abs_nonneg (flowV L y - 1)])).1
      have hS' : (1 / 2 : ℝ) ≤ flowS L y / entryQJ L := by linarith only [hS, hεsmall]
      have hξ : 1 / 2 * entryQJ L * chiReal L y ≤ xiSqReal L y := by
        have hχ := chiReal_pos (Auxiliary1332.sub hyc)
        have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).mp hS') hχ.le
        rwa [flowS, div_mul_cancel₀ _ hχ.ne'] at hh
      obtain ⟨-, hsum, h4, -⟩ := (coarseBounds y hyc hyχ hyT).1 y hyc hyχ le_rfl
      exact ⟨hξ, hsum, h4⟩
  have fixedBounds := fixedAt L hfixed T hteT hTS fixedHistory
  -- The damping input also needs the history before the entry time.
  have historyForDamping (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hχ : 1 ≤ chiReal L b) (hχT : chiReal L b ≤ Real.exp T) :
      1 / 2 ≤ flowG L b ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z) ∧
      twoPointMoment L b 4 ≤ D * B * (entryQJ L * chiReal L b) ^ 2 ∧
      stop₃ b ≤ ENNReal.ofReal (D * B * j * chiReal L b) := by
    have ht : flowTime L b ≤ T := by
      rw [← exp_flowTime (Auxiliary1332.sub hb), Real.exp_le_exp] at hχT
      exact hχT
    obtain ⟨hG, hsum, hm, hs⟩ := (fixedBounds b hb hχ ht).1 b hb hχ le_rfl
    exact ⟨hG, hsum, hm.trans (mul_le_mul_of_nonneg_right hDDB (sq_nonneg _)), hs⟩
  have stoppedForDamping (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (he : te ≤ flowTime L b) (ht : flowTime L b ≤ T) :
      99 / 100 ≤ flowG L b ∧ 99 / 100 ≤ flowV L b ∧
      |gRate L b| + |vRate L b| ≤ 1 / 100 ∧
      (⨆ z, (J ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z) ≤
        ENNReal.ofReal (1 / 1000) := by
    obtain ⟨h₁, h₂, -⟩ := history b hb he ht
    dsimp only [stop₁, stop₂] at h₁ h₂
    refine ⟨?_, ?_, by linarith only [h₂, hεsmall, abs_nonneg (uRate L b)], ?_⟩
    · linarith only [neg_abs_le (flowG L b - 1), h₁, hεsmall,
        abs_nonneg (flowV L b - 1), abs_nonneg (flowS L b / entryQJ L - 1)]
    · linarith only [neg_abs_le (flowV L b - 1), h₁, hεsmall,
        abs_nonneg (flowG L b - 1), abs_nonneg (flowS L b / entryQJ L - 1)]
    · exact (fixedBounds b hb (one_le_chiReal (Auxiliary1332.sub hb)) ht).2.2.2.2.1.trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (ht.trans hTS)) (mul_pos hDB hj).le).trans htriangle))
  have hχ := one_le_chiReal (Auxiliary1332.sub hβ)
  have htime := flowTime_nonneg (Auxiliary1332.sub hβ)
  have hH := (fixedBounds β hβ hχ hβT).2.2.2.2.1
  obtain ⟨hA, heta⟩ := damp L hvar T hteT historyForDamping stoppedForDamping β hβ heβ hβT
  have hexp : Real.exp (-c * (flowTime L β - te)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr heβ))
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hbase : 0 ≤ M * j ^ 2 := by positivity
  have hEarly : 2 * M ≤ max (D * B) (2 * M) := le_max_right _ _
  refine ⟨hH.trans (ENNReal.ofReal_le_ofReal ?_), hA.trans (ENNReal.ofReal_le_ofReal ?_),
    heta.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj.le)
      (by linarith)
  · calc
      _ ≤ (M * j ^ 2) * R ^ 2 + (M * j ^ 2) * R ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hexp) (sq_nonneg j))
          (sq_nonneg R)) (le_mul_of_one_le_right hbase hR2)
      _ = (2 * M) * j ^ 2 * R ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEarly (sq_nonneg j))
        (sq_nonneg R)
  · calc
      _ ≤ (M * j ^ 2) * R ^ 4 + (M * j ^ 2) * R ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hexp) (sq_nonneg j))
          (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) hbase)
      _ = (2 * M) * j ^ 2 * R ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEarly (sq_nonneg j))
        (by positivity)
  · intro hlate
    have hdecay := late_decay hc hR (show (2 / c) * R ≤ flowTime L β - te by linarith)
    have hA' : A ≤ ENNReal.ofReal (2 * M * j ^ 2) := hA.trans (ENNReal.ofReal_le_ofReal (by
      calc
        _ = M * j ^ 2 * (Real.exp (-c * (flowTime L β - te)) * R ^ 2) + M * j ^ 2 := by ring
        _ ≤ M * j ^ 2 * 1 + M * j ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hdecay hbase) le_rfl
        _ = _ := by ring))
    have heta1 : eta1 L β ≤ A := by
      rw [← Auxiliary612.eta1_at_zero hL hβ]
      exact le_iSup (fun θ => markVariance L β θ) 0
    constructor
    · calc
        _ ≤ ENNReal.ofReal (2 * M * j ^ 2) + ENNReal.ofReal (2 * M * j ^ 2) :=
          add_le_add hA' (heta1.trans hA')
        _ = ENNReal.ofReal (4 * M * j ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    · refine heta.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = (M * j ^ 2 * R ^ 2) * (Real.exp (-c * (flowTime L β - te)) * R ^ 2) +
            M * j ^ 2 * R ^ 2 := by ring
        _ ≤ (M * j ^ 2 * R ^ 2) * 1 + M * j ^ 2 * R ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hdecay (by positivity)) le_rfl
        _ ≤ _ := by nlinarith only [show 0 ≤ M * j ^ 2 * R ^ 2 by positivity]

end Z6

end
