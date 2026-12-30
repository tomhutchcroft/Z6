module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Assembly.PhiBounds
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# The high-frequency tail of the marked energy

The stopped energy equation controls the energy outside a smooth cutoff.
The preliminary envelope estimates the remaining annulus.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary431

private theorem aux25_cutoff_control {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ s ≤ 1, f s = 0) (hf1 : ∀ s ≥ 2, f s = 1) :
    ∃ D > (0 : ℝ), ∀ s, |deriv f s * s| ≤ D ∧
      (s < 1 ∨ 2 < s → deriv f s = 0) := by
  have hc := (hf.continuous_deriv (by norm_num)).mul continuous_id
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
  have hz : s < 1 ∨ 2 < s → deriv f s = 0 := by
    rintro (hs | hs)
    · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds hs).mono fun y hy => hf0 y (le_of_lt hy))).deriv
    · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds hs).mono fun y hy => hf1 y (le_of_lt hy))).deriv
  refine ⟨?_, hz⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact le_trans (by simpa [Real.norm_eq_abs] using hD s hs : |deriv f s * s| ≤ D)
      (le_max_left _ _)
  · rw [hz (by simp only [Set.mem_Icc] at hs; grind), zero_mul, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem aux25_log_loss {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    1 + Real.log (1 / d) ^ 4 ≤ (1 + 24 * 1000 ^ 4) * d ^ (-1 / 1000 : ℝ) := by
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  have h := Real.pow_div_factorial_le_exp (Real.log (1 / d) / 1000) (div_nonneg hlog (by norm_num : (0 : ℝ) ≤ 1000)) 4
  have he : Real.exp (Real.log (1 / d) / 1000) = d ^ (-1 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos hd, one_div, Real.log_inv]
    congr 1
    ring
  rw [he] at h
  norm_num [div_pow] at h
  have h1 : 1 ≤ d ^ (-1 / 1000 : ℝ) := by
    rw [← Real.rpow_zero d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  rw [one_div, Real.log_inv, show (-Real.log d) ^ 4 = Real.log d ^ 4 by ring]
  linarith only [h, h1]

private theorem aux25_power_window {d s a b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 0 ≤ s) (hsd : s ≤ 2 * d) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    s ^ b ≤ 2 * d ^ a := by
  have hb0 := ha.trans hab
  calc
    _ ≤ (2 * d) ^ b := Real.rpow_le_rpow hs hsd hb0
    _ = (2 : ℝ) ^ b * d ^ b := by rw [Real.mul_rpow (by norm_num) hd.le]
    _ ≤ _ := mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb)
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 hab) (by positivity) (by norm_num)

private theorem aux25_entry_cutoff_le {c j d : ℝ} (hc : 0 < c) (hj : 0 < j)
    (hd : 0 < d) (hjc : j ≤ c ^ (6 : ℕ)) (hjd : d ≤ c⁻¹ * j) :
    j ^ (-1 / 8 : ℝ) ≤ d ^ (-3 / 20 : ℝ) := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hd hjd (by norm_num))
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hj.le, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le, show -(-3 / 20 : ℝ) = 3 / 20 by ring]
  have h := Real.rpow_le_rpow hj.le hjc (by norm_num : (0 : ℝ) ≤ 1 / 40)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    show (6 : ℕ) * (1 / 40 : ℝ) = 3 / 20 by norm_num] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hj.le _))
  rw [← Real.rpow_add hj]
  norm_num

private theorem aux25_centered_scale {s V c A B F : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hF0 : 0 ≤ F)
    (hV : c ^ 2 / 4 * s ^ (2 * (286 / 1000) : ℝ) ≤ V)
    (hF : F ≤ B * (1 + Real.log (1 / s) ^ 4)) :
    s * (A * V ^ (-(3001 / 1000) / 4 : ℝ)) ^ 2 * F ≤
      A ^ 2 * (c ^ 2 / 4) ^ (-(3001 / 1000) / 2 : ℝ) * B * (1 + 24 * 1000 ^ 4) *
        s ^ (14 / 100 : ℝ) := by
  have hv0 : 0 < c ^ 2 / 4 * s ^ (2 * (286 / 1000) : ℝ) := by positivity
  have hv := Real.rpow_le_rpow_of_nonpos hv0 hV (by norm_num : (-(3001 / 1000) / 2 : ℝ) ≤ 0)
  have hf := hF.trans (mul_le_mul_of_nonneg_left (aux25_log_loss hs hs1) hB.le)
  rw [mul_pow, ← Real.rpow_mul_natCast (hv0.trans_le hV).le,
    show (-(3001 / 1000) / 4 : ℝ) * (2 : ℕ) = -(3001 / 1000) / 2 by norm_num]
  calc
    _ ≤ s * (A ^ 2 * ((c ^ 2 / 4 * s ^ (2 * (286 / 1000) : ℝ)) ^
        (-(3001 / 1000) / 2 : ℝ))) * (B * ((1 + 24 * 1000 ^ 4) * s ^ (-1 / 1000 : ℝ))) := by
      gcongr
    _ = (A ^ 2 * (c ^ 2 / 4) ^ (-(3001 / 1000) / 2 : ℝ) * B * (1 + 24 * 1000 ^ 4)) *
        s ^ (1 - (286 / 1000) * (3001 / 1000) - 1 / 1000 : ℝ) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ c ^ 2 / 4) (Real.rpow_nonneg hs.le _),
        ← Real.rpow_mul hs.le,
        show 2 * (286 / 1000) * (-(3001 / 1000) / 2 : ℝ) = -(286 / 1000) * (3001 / 1000) by ring]
      have he : s * s ^ (-(286 / 1000) * (3001 / 1000) : ℝ) * s ^ (-1 / 1000 : ℝ) =
          s ^ (1 - (286 / 1000) * (3001 / 1000) - 1 / 1000 : ℝ) := by
        rw [show (1 - (286 / 1000) * (3001 / 1000) - 1 / 1000 : ℝ) =
          1 + (-(286 / 1000) * (3001 / 1000)) + (-1 / 1000) by ring,
          Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one]
      rw [← he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)

private theorem aux25_row_scale {s G c A B : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hG : c * s ^ (286 / 1000 : ℝ) ≤ G) :
    (A * s ^ (3 / 5 - 1 / 1000 : ℝ)) * (B * s ^ (-1 / 1000 : ℝ) * G ^ (-3 / 2 : ℝ)) ≤
      A * B * c ^ (-3 / 2 : ℝ) * s ^ (14 / 100 : ℝ) := by
  have hg := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < c * s ^ (286 / 1000 : ℝ))
    hG (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le] at hg
  calc
    _ ≤ (A * s ^ (3 / 5 - 1 / 1000 : ℝ)) *
        (B * s ^ (-1 / 1000 : ℝ) * (c ^ (-3 / 2 : ℝ) * s ^ ((286 / 1000) * (-3 / 2) : ℝ))) := by gcongr
    _ = (A * B * c ^ (-3 / 2 : ℝ)) * s ^ (3 / 5 - 2 / 1000 + (286 / 1000) * (-3 / 2) : ℝ) := by
      rw [show (3 / 5 - 2 / 1000 : ℝ) = (3 / 5 - 1 / 1000) + (-1 / 1000) by ring,
        Real.rpow_add hs, Real.rpow_add hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1
      (by norm_num)) (by positivity)

private theorem aux25_energy_le_tail {μ : Measure Freq} {q e x : Freq → ℝ} {r : ℝ}
    (hm : MeasurableSet {k | r < x k}) (he : ∀ k, e k ≤ 1)
    (he₀ : ∀ k, x k ≤ r → e k = 0)
    (hi : Integrable (fun k => e k * q k ^ 2) μ)
    (hq : Integrable (fun k => q k ^ 2) μ) :
    ENNReal.ofReal (∫ k, e k * q k ^ 2 ∂μ) ≤
      ∫⁻ k in {k | r < x k}, ENNReal.ofReal (q k ^ 2) ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {k | r < x k}) (by
    intro k hk
    rw [he₀ k (le_of_not_gt hk), zero_mul])]
  exact setIntegral_mono_on hi.integrableOn hq.integrableOn hm fun k _ =>
    mul_le_of_le_one_left (sq_nonneg _) (he k)

set_option linter.unusedVariables false in
/-- The bound at the outer cutoff and the enlarged region beyond λ to the power −1/8 are both stated.
Entry H1 supplies the initial energy, H2 the preliminary envelope, and H3 the early row bounds.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem marked_energy_high_frequency_tail_of_inputs
    (h_marked_energy_multiplier_flow : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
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
    (h_stopped_marked_energy_and_late_fourier : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ ∧
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_marked_attachment_row_trace_bound : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-1 / 1000 : ℝ) * flowG L β ^ (-3 / 2 : ℝ)))
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ)) ∧
    (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
      let E := rootBracket L β (fun ωcfg A =>
        ∑' C : {C : Set Site // C ∈ clusters ωcfg ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_marked_energy_cutoff_reduction : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    Integrable (fun θ => e β θ * (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
    Integrable (fun θ => timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2)
      (nuMeasure L β) ∧
    markedSquareIntegral L β ≤ C₀ + I β ∧
    |∫ θ, timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β| ≤
      C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
    ∀ θ : UnitAddTorus (Fin 6), R β ≤ torusFreqNorm θ * corrLength L β →
      (markedKernelHat L β θ).re ≤ C * flowLambda L β ^ (3 / 5 - ε))
    (h_marked_row_crude_square_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let b := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β)
    (h_even_kernel_four_vertex_test : ∀ (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2)
    (h_scale_exponent_lower_bound : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8),
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let tail := fun R : ℝ => ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
      ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
    tail (2 * flowLambda L β ^ (-3 / 20 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)) ∧
    tail (flowLambda L β ^ (-1 / 8 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)) := by
  classical
  let ε : ℝ := 1 / 1000
  let p : ℝ := 3001 / 1000
  let η : ℝ → ℝ := fun s => Real.smoothTransition (s - 1)
  have hη {n : ℕ∞} : ContDiff ℝ n η :=
    (Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.sub contDiff_const)
  have hη₀ : ∀ s ≤ 1, η s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hη₁ : ∀ s ≥ 2, η s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg (s - 1), Real.smoothTransition.le_one (s - 1)⟩
  obtain ⟨D, hD, hprof⟩ := aux25_cutoff_control (hη (n := 2)) hη₀ hη₁
  obtain ⟨Lflow, hflow⟩ := h_marked_energy_multiplier_flow δ M c₀ K K' hc₀ hc₀1
  obtain ⟨τi, hτi, energy⟩ := h_stopped_marked_energy_and_late_fourier Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τp, hτp, late⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τr, hτr, trace⟩ := h_marked_attachment_row_trace_bound Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τv, hτv, envelope⟩ := (h_marked_and_two_point_fourier_envelopes Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth).2 ε (by norm_num [ε])
  obtain ⟨_cw, _, _Ct, _, _Cw, _, _Ca, _, Lw, window⟩ :=
    h_stopped_scale_window 4 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨τc, hτc, cutoff⟩ := h_marked_energy_cutoff_reduction ε (by norm_num [ε])
    (by norm_num [ε]) η hη hη₀ hη₁ hη01 Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨Af, hAf, Lf, four⟩ := h_even_kernel_four_vertex_test p (by norm_num [p])
    (by norm_num [p]) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Lc, scale⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1 hδ
  obtain ⟨Ls, small⟩ := Auxiliary269.exists_entryJ_small hc₀
    (show 0 < min (1 / 200 : ℝ) (c₀ ^ 6) from lt_min (by norm_num) (by positivity))
  let τ₀ := min τc (min τi (min τp (min τr τv)))
  refine ⟨τ₀, by dsimp [τ₀]; positivity, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have hτc' : τe ≤ τc := le_trans hτ (min_le_left _ _)
  have hτ' : τe ≤ min τi (min τp (min τr τv)) := le_trans hτ (min_le_right _ _)
  simp only [le_min_iff] at hτ'
  obtain ⟨Ci, hCi, _Cbound, _, energyAtP⟩ := energy τe hτe hτ'.1 Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_Cmoment, _, Li, hi⟩ := energyAtP p (by norm_num [p])
  obtain ⟨_Cweak, _, lateAtP⟩ := late τe hτe hτ'.2.1 Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Lp, hp⟩ := lateAtP p (by norm_num [p])
  obtain ⟨Ar, hAr, Lr, hr⟩ := trace τe hτe hτ'.2.2.1 Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Av, hAv, Lv, hv⟩ := envelope τe hτe hτ'.2.2.2 Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_Czero, _, Ac, hAc, Lcut, hcut⟩ := cutoff τe hτe hτc' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  clear h_marked_energy_multiplier_flow h_stopped_marked_energy_and_late_fourier
    h_stopped_late_fourier_bounds h_marked_attachment_row_trace_bound
    h_marked_and_two_point_fourier_envelopes h_stopped_scale_window
    h_marked_energy_cutoff_reduction h_even_kernel_four_vertex_test h_scale_exponent_lower_bound
    energy late trace envelope cutoff energyAtP lateAtP
  let Bc := Af ^ 2 * (c ^ 2 / 4) ^ (-p / 2) * Cp * (1 + 24 * 1000 ^ 4)
  let Br := Ac * Ar * c ^ (-3 / 2 : ℝ)
  let F := 256 * D * Ac ^ 2 + 32 * Bc + 64 * Br
  let Ientry := max rowTraceConst 0 * (2 / c₀) ^ (14 / 100 : ℝ)
  let Aout := 2 * F + Ci + Ientry
  let Aband := 2 * Av ^ 2 * ((24 : ℝ) ^ 6 + 64)
  have hBc : 0 < Bc := by dsimp [Bc]; positivity
  have hBr : 0 < Br := by dsimp [Br]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hIentry : 0 ≤ Ientry := by dsimp [Ientry]; positivity
  have hAout : 0 < Aout := by dsimp [Aout]; positivity
  have hAband : 0 ≤ Aband := by dsimp [Aband]; positivity
  let L₀ := max 1 (max Ls (max Lflow (max Lw (max Li (max Lp (max Lr (max Lv (max Lc (max Lf Lcut)))))))))
  refine ⟨Aout + Aband, by positivity, L₀, ?_⟩
  intro L hL₀ T standing β hβ hβs hβT tail
  simp only [L₀, max_le_iff] at hL₀
  obtain ⟨hL, hLs, hLflow, hLw, hLi, hLp, hLr, hLv, hLc, hLf, hLcut⟩ := hL₀
  have history := standing.1
  have hwindow := window L hLw T history
  obtain ⟨-, htime, hphys⟩ := hwindow
  obtain ⟨β₀r, hβ₀half, hβ₀β, ht₀⟩ := Auxiliary269.exists_entry_time hL hβ hβs
  let β₀ : ℝ≥0 := ⟨β₀r, by linarith⟩
  have hβ₀le : β₀ ≤ β := NNReal.coe_le_coe.mp hβ₀β
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hβ₀le).trans_lt hβ
  have hsmall := small L hLs hL
  have hs₀ : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL
  have hjpos := entryJ_pos hL
  have hjle : entryJ L ≤ c₀ ^ 6 := by
    have hci : 1 ≤ c₀⁻¹ := one_le_inv₀ hc₀ |>.2 hc₀1
    exact (le_mul_of_one_le_left hjpos.le hci).trans (hsmall.trans (min_le_right _ _))
  have stopped_small {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hbs : entryS0 L ≤ flowTime L b) (hbT : flowTime L b ≤ T) :
      (1 / 2 : ℝ) ≤ b ∧ flowLambda L b ≤ 1 / 200 := by
    obtain ⟨hh, h⟩ := Auxiliary269.lambda_le_of_stopped hL history hb hbs hbT
    exact ⟨hh, h.trans (hsmall.trans (min_le_left _ _))⟩
  obtain ⟨hβhalf, hdsmall⟩ := stopped_small hβ hβs hβT
  obtain ⟨-, hd, hξ, -⟩ := Auxiliary269.stopped_facts hL hβ hβhalf
  let d := flowLambda L β
  have hd1 : d ≤ 1 := hdsmall.trans (by norm_num)
  -- Use the terminal cutoff radius throughout the integration window.
  let R := d ^ (-3 / 20 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hd _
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
  have hIle (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : I b ≤ markedSquareIntegral L b := by
    simp only [I, Real.toNNReal_coe, markedSquareIntegral]
    exact integral_mono (((hec b).mul ((q_cont hb).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (Auxiliary75.marked_fourier hb 0).2 fun k =>
        mul_le_of_le_one_left (sq_nonneg _) (he01 b k).2
  obtain ⟨βs, hβsβ, _, hs⟩ := (htime β hβ hβs hβT).2.2.2.2
  -- The early tail supplies the initial value when the backward window reaches entry.
  let a := max β₀ βs
  have haβ : a ≤ β := max_le hβ₀le hβsβ
  have hac : (a : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr haβ).trans_lt hβ
  have ha₀ : β₀ ≤ a := le_max_left _ _
  have hat : entryS0 L ≤ flowTime L a := by
    have hm := Auxiliary269.time_mono ha₀ (susceptibility_lt_top hac).ne
    change flowTime L β₀r ≤ flowTime L a at hm
    simpa only [ht₀] using hm
  have haT := (Auxiliary269.time_mono haβ (susceptibility_lt_top hβ).ne).trans hβT
  have haW : flowTime L β - flowTime L a ≤ 4 * Real.log (1 / d) := by
    have hm := Auxiliary269.time_mono (show βs ≤ a from le_max_right _ _) (susceptibility_lt_top hac).ne
    linarith only [hm, hs]
  let speed (z : ℝ) := flowG L z * chiReal L z
  have hdiffeq (z : ℝ) (hz : z ∈ Icc (a : ℝ) β) :
      HasDerivAt (flowTime L) (speed z) z ∧ DifferentiableAt ℝ I z ∧
      deriv I z ≤ speed z * (F * d ^ (14 / 100 : ℝ) - I z / 2) := by
    have hz0 : 0 < z := by
      have hh : (β₀ : ℝ) ≤ a := NNReal.coe_le_coe.mpr ha₀
      have hhalf : (1 / 2 : ℝ) ≤ (β₀ : ℝ) := hβ₀half
      linarith only [hh, hz.1, hhalf]
    let b := z.toNNReal
    have hbz : (b : ℝ) = z := Real.coe_toNNReal _ hz0.le
    have hab : a ≤ b := NNReal.coe_le_coe.mp (by rw [hbz]; exact hz.1)
    have hbβ : b ≤ β := NNReal.coe_le_coe.mp (by rw [hbz]; exact hz.2)
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have hbs := hat.trans (Auxiliary269.time_mono hab (susceptibility_lt_top hb).ne)
    have hbT := (Auxiliary269.time_mono hbβ (susceptibility_lt_top hβ).ne).trans hβT
    have hbsub : ENNReal.ofReal z < criticalIntensity L := by
      rwa [← hbz, ENNReal.ofReal_coe_nnreal]
    have hbt : 0 < (b : ℝ) := hbz.symm ▸ hz0
    obtain ⟨hbhalf, hsSmall⟩ := stopped_small hb hbs hbT
    obtain ⟨hχ, hspos, hxpos, -⟩ := Auxiliary269.stopped_facts hL hb hbhalf
    let s := flowLambda L b
    have hs1 : s ≤ 1 := hsSmall.trans (by norm_num)
    have hsd : s ≤ 2 * d := ((htime β hβ hβs hβT).2.2.2.1 b hbβ (by
      have := Auxiliary269.time_mono hab (susceptibility_lt_top hb).ne
      linarith only [this, haW])).1
    have hds : d ≤ s := ((htime β hβ hβs hβT).2.2.1 b hbβ hbs).2.2.2
    have hRs : s ^ (-3 / 20 : ℝ) ≤ R := Real.rpow_le_rpow_of_nonpos hd hds (by norm_num)
    have hG := scale L hLc T history b hb hbs hbT
    have hGS : c * s ^ (286 / 1000 : ℝ) ≤ flowG L b :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hspos hs1
        (by linarith : 2 / 7 + 8 * δ ≤ (286 / 1000 : ℝ))) hc.le).trans hG
    have hGpos : 0 < flowG L b := lt_of_lt_of_le (by positivity) hGS
    have hV : c ^ 2 / 4 * s ^ (2 * (286 / 1000) : ℝ) ≤ flowV L b := by
      have hvb := (hphys b hb (by linarith) hbT).2.2.2.2.1
      have hprod : (c * s ^ (286 / 1000 : ℝ) / 2) ≤ (b : ℝ) * flowG L b := by
        calc
          _ = (1 / 2 : ℝ) * (c * s ^ (286 / 1000 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul hbhalf hGS (by positivity) b.coe_nonneg
      have hpow : (s ^ (286 / 1000 : ℝ)) ^ 2 = s ^ (2 * (286 / 1000) : ℝ) := by
        rw [← Real.rpow_mul_natCast hspos.le]
        congr 1
        norm_num
      refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) hprod 2).trans (by simpa [mul_pow] using hvb))
      rw [div_pow, mul_pow, hpow]
      ring
    have houter (k : Freq) (hk : R ≤ x b k) : q b k ≤ Ac * s ^ (3 / 5 - ε) :=
      (hcut L hLcut T standing b hb hbs hbT).2.2.2.2 k (hRs.trans hk)
    have hsε : |uRate L b / s + 1 / 2| ≤ δ := (htime b hb hbs hbT).1
    have hu : uRate L b ≠ 0 := by
      intro hu
      rw [hu, zero_div, zero_add, abs_of_nonneg (by norm_num)] at hsε
      linarith
    have hrates := (htime b hb hbs hbT).2.1
    have hum := abs_le.mp (show |uRate L b| ≤ 1 / 20 by
      linarith [abs_nonneg (gRate L b), abs_nonneg (vRate L b)])
    have hvm := abs_le.mp (show |vRate L b| ≤ 1 / 20 by
      linarith [abs_nonneg (gRate L b), abs_nonneg (uRate L b)])
    have hH : |(uRate L b + 1) / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hum.1], by linarith [hum.2]⟩
    have hγ : (3 / 4 : ℝ) ≤ 1 + 2 * vRate L b - 3 * uRate L b := by linarith [hum.2, hvm.1]
    obtain ⟨hiDb, -, -, -, -, hEq⟩ :=
      hflow L hLflow T history b hb hbs hbT E hE
    have houter' (k : Freq) (hk : R ≤ x b k) : q b k ≤ 2 * Ac * d ^ (3 / 5 - ε) := by
      have hpow := aux25_power_window hd hd1 hspos.le hsd (a := 3 / 5 - ε) (b := 3 / 5 - ε)
        (by norm_num [ε]) le_rfl (by norm_num [ε])
      exact (houter k hk).trans ((mul_le_mul_of_nonneg_left hpow hAc.le).trans_eq (by ring))
    have hcutForce := cutoff_forcing hL hbt hb hGpos hu hxpos
      ((hη (n := 1)).differentiable (by norm_num)) hR hD hprof hH houter'
    have hcutF : (∫ k, timeDeriv L (fun u => e u.toNNReal k) b * q b k ^ 2 ∂nuMeasure L b) ≤
        256 * D * Ac ^ 2 * d ^ (14 / 100 : ℝ) := by
      refine (le_abs_self _).trans (hcutForce.trans ?_)
      dsimp [R, ε]
      simp only [mul_pow]
      rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
        show D * ((2 : ℝ) ^ 2 * Ac ^ 2 * d ^ ((3 / 5 - 1 / 1000) * (2 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ 6 * d ^ (-3 / 20 * (6 : ℕ) : ℝ)) =
          (256 * D * Ac ^ 2) * (d ^ ((3 / 5 - 1 / 1000) * (2 : ℕ) : ℝ) *
            d ^ (-3 / 20 * (6 : ℕ) : ℝ)) by ring,
        ← Real.rpow_add hd]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num))
        (by positivity)
    obtain ⟨-, hφI, hφ⟩ := hp L hLp T standing b hb hbs hbT
    have hηb : eta1 L b ≤ ENNReal.ofReal s := by
      have h := (history.1.2.2.2 b b.coe_nonneg (by simpa using hb) (by linarith) hbT).2.2.2.1
      simp only [Real.toNNReal_coe] at h
      exact le_trans le_self_add (le_trans le_self_add h)
    have hcent := centered_forcing hL hb hGpos hxpos (by norm_num [p] : 0 < p) hspos.le
      (A := Af * flowV L b ^ (-p / 4))
      (mul_nonneg hAf.le (Real.rpow_nonneg ((by positivity : 0 ≤ c ^ 2 / 4 * s ^ (2 * (286 / 1000) : ℝ)).trans hV) _))
      hηb hφI
      (four L hLf T history b hb hbs hbT)
      (hec b) (q_cont hb) (he01 b)
    have hcentF : s * (Af * flowV L b ^ (-p / 4)) ^ 2 *
        (∫ k, phi L b k ^ p ∂nuMeasure L b) ≤ 2 * Bc * d ^ (14 / 100 : ℝ) := by
      have hϕ0 : 0 ≤ ∫ k, phi L b k ^ p ∂nuMeasure L b :=
        integral_nonneg fun k => Real.rpow_nonneg (phi_bounds hL hb k).1 p
      have hh := aux25_centered_scale hspos hs1 hc hAf hCp (by simpa [p] using hϕ0) hV (by simpa [p] using hφ)
      refine hh.trans ?_
      exact (mul_le_mul_of_nonneg_left
        (aux25_power_window hd hd1 hspos.le hsd (by norm_num : (0 : ℝ) ≤ 14 / 100) le_rfl (by norm_num))
        hBc.le).trans_eq (by ring)
    let bC (k : Freq) :=
      volumeBiasedComplex L b (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L b) : ℂ) *
          conj (fourierMark k A) * contactOperator L b (fourierMark k) A)
    let nC (k : Freq) := volumeBiased L b (fun A => ENNReal.ofReal
      ((((A.encard : ℝ≥0∞).toReal) / zetaReal L b) * ‖contactOperator L b (fourierMark k) A‖ ^ 2))
    have hnc (k : Freq) : nC k < ⊤ ∧ ENNReal.ofReal ((bC k).re ^ 2) ≤ ENNReal.ofReal (q b k) * nC k := by
      have hz := (h_marked_row_crude_square_bound L hL b (by exact_mod_cast hbt) hb).1 k
      exact ⟨hz.1, (ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs ((bC k).re)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)).trans hz.2⟩
    let U := Ar * s ^ (-1 / 1000 : ℝ) * flowG L b ^ (-3 / 2 : ℝ)
    have hiIb : Integrable (fun k => e b k * q b k ^ 2) (nuMeasure L b) :=
      ((hec b).mul ((q_cont hb).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hdire := direct_forcing (A := Ac * s ^ (3 / 5 - ε)) (U := U) (by positivity) (by positivity)
      (he01 b) (q_nonneg hL hb) (fun k hk => houter k (le_of_not_gt fun h => hk
        (hη₀ _ ((div_le_iff₀ hR).2 (by simpa using h.le))))) hnc
      (hr L hLr T standing b hb hbs hbT) hiIb
    have hdirF : (Ac * s ^ (3 / 5 - ε)) * U ≤ 2 * Br * d ^ (14 / 100 : ℝ) := by
      refine (aux25_row_scale hspos hs1 hc hAc hAr hGS).trans ?_
      exact (mul_le_mul_of_nonneg_left
        (aux25_power_window hd hd1 hspos.le hsd (by norm_num : (0 : ℝ) ≤ 14 / 100) le_rfl (by norm_num))
        hBr.le).trans_eq (by ring)
    have hI : I z = ∫ k, e b k * q b k ^ 2 ∂nuMeasure L b := rfl
    have hdI : DifferentiableAt ℝ I z := hbz ▸ hiDb
    refine ⟨Auxiliary603.hasDerivAt_flowTime hz0 hbsub, hdI, ?_⟩
    have hdeq : timeDeriv L I z + (1 + 2 * vRate L b - 3 * uRate L b) * I z =
        (∫ k, timeDeriv L (fun u => e u.toNNReal k) b * q b k ^ 2 ∂nuMeasure L b) +
        2 * (∫ k, e b k * q b k * centered L b k ∂nuMeasure L b) +
        4 * (∫ k, e b k * q b k * (bC k).re ∂nuMeasure L b) := by
      simpa only [I, E, e, x, q, bC, centered, Real.toNNReal_coe, hbz] using hEq
    have hinon : 0 ≤ I z := hbz ▸ hi0 b
    have hdamp : timeDeriv L I z ≤ F * d ^ (14 / 100 : ℝ) - I z / 2 := by
      rw [← hI] at hcent hdire
      dsimp only [F]
      nlinarith only [hdeq, hcutF, hcent, hcentF, hdire, hdirF,
        mul_nonneg (sub_nonneg.mpr hγ) hinon]
    rw [timeDeriv_eq _ hz0.le hbsub, derivWithin_of_mem_nhds (Ici_mem_nhds hz0)] at hdamp
    have hsv : 0 < speed z := by rw [← hbz]; exact mul_pos hGpos hχ
    simpa only [mul_comm] using (div_le_iff₀ hsv).1 hdamp
  have hsolve := damped_energy (t := flowTime L) (e := I) (T := speed) (NNReal.coe_le_coe.mpr haβ)
    (show 0 ≤ F * d ^ (14 / 100 : ℝ) by positivity)
    (fun z hz => (hdiffeq z hz).1) (fun z hz => (hdiffeq z hz).2.1)
    (fun z hz => (hdiffeq z hz).2.2)
  have hbegin : I a * Real.exp (-(flowTime L β - flowTime L a) / 2) ≤
      (Ci + Ientry) * d ^ (14 / 100 : ℝ) := by
    by_cases hlong : β₀ ≤ βs
    · have hta : flowTime L a = flowTime L β - 4 * Real.log (1 / d) := by
        simpa only [a, max_eq_right hlong] using hs
      have hexp : Real.exp (-(flowTime L β - flowTime L a) / 2) = d ^ (2 : ℝ) := by
        rw [hta, Real.rpow_def_of_pos hd, one_div, Real.log_inv]
        congr 1
        ring
      rw [hexp]
      have hIa := (hIle a hac).trans (hi L hLi T standing a hac hat haT).1
      exact mul_le_mul (hIa.trans (le_add_of_nonneg_right hIentry))
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) (by positivity)
    · have haeq : a = β₀ := max_eq_left (le_of_not_ge hlong)
      have haβ₀ : flowTime L a = entryS0 L := by rw [haeq]; exact ht₀
      have hjd : c₀ * entryJ L ≤ flowLambda L a := (history.2 a hac (by linarith) haβ₀.le).2.1
      have hjd' : entryJ L ≤ 2 / c₀ * d := by
        have help := ((htime β hβ hβs hβT).2.2.2.1 a haβ haW).1
        have hdj := (le_div_iff₀ hc₀).2 (by simpa only [mul_comm] using hjd)
        exact (hdj.trans (div_le_div_of_nonneg_right help hc₀.le)).trans_eq (by ring)
      have hRj : entryJ L ^ (-(1 / 8) : ℝ) ≤ R := by
        rw [show (-(1 / 8) : ℝ) = -1 / 8 by ring]
        exact aux25_entry_cutoff_le hc₀ hjpos hd hjle (Auxiliary269.lambda_le_of_stopped hL history hβ hβs hβT).2
      have hearly := standing.2.2.2.2.2.2.1 a hac (by linarith) haβ₀.le
      have hiA : I a ≤ Ientry * d ^ (14 / 100 : ℝ) := by
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
        refine le_trans ?_ (le_trans hearly.2.2.1 (ENNReal.ofReal_le_ofReal ?_))
        · simp only [I, Real.toNNReal_coe]
          refine aux25_energy_le_tail (measurableSet_lt measurable_const
            (freq_cont.mul continuous_const).measurable) (fun k => (he01 a k).2)
            (fun k hk => hη₀ _ ((div_le_iff₀ hR).2 (by simpa using hk.trans hRj)))
            (((hec a).mul ((q_cont hac).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
            (Auxiliary75.marked_fourier hac 0).2
        · have he := Real.rpow_le_rpow hjpos.le hjd' (by norm_num : (0 : ℝ) ≤ 14 / 100)
          rw [Real.mul_rpow (by positivity : 0 ≤ 2 / c₀) hd.le] at he
          calc
            _ ≤ max rowTraceConst 0 * entryJ L ^ (14 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ _ := (mul_le_mul_of_nonneg_left he (le_max_right _ _)).trans_eq (by dsimp [Ientry]; ring)
      have he : Real.exp (-(flowTime L β - flowTime L a) / 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have := Auxiliary269.time_mono haβ (susceptibility_lt_top hβ).ne
        linarith
      exact (mul_le_of_le_one_right (hi0 a) he).trans
        (hiA.trans (mul_le_mul_of_nonneg_right (by linarith : Ientry ≤ Ci + Ientry) (by positivity)))
  have hfinalI : I β ≤ Aout * d ^ (14 / 100 : ℝ) := by
    dsimp only [Aout]
    linarith only [hsolve, hbegin, show (2 * F + Ci + Ientry) * d ^ (14 / 100 : ℝ) =
      2 * (F * d ^ (14 / 100 : ℝ)) + (Ci + Ientry) * d ^ (14 / 100 : ℝ) by ring]
  have hout : tail (2 * R) ≤ ENNReal.ofReal (Aout * d ^ (14 / 100 : ℝ)) := by
    refine (tail_le_cutoff (measurableSet_lt measurable_const (freq_cont.mul continuous_const).measurable)
      (fun k => (he01 β k).1) (fun k hk => hη₁ _ ((le_div_iff₀ hR).2 hk.le))
      (((hec β).mul ((q_cont hβ).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))).trans
        (ENNReal.ofReal_le_ofReal ?_)
    simpa only [I, Real.toNNReal_coe] using hfinalI
  have hband := band_energy hξ (q_cont hβ) (q_nonneg hL hβ) hAv hd hd1 fun k => by
    simpa only [min_eq_left (by norm_num : (3 / 5 : ℝ) ≤ 1), ε] using
      (hv L hLv T standing β hβ hβs hβT k).1
  refine ⟨hout.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hAband) (by positivity))), ?_⟩
  let r := d ^ (-1 / 8 : ℝ)
  let B := {k | r < x β k ∧ x β k ≤ 2 * R}
  let O := {k | 2 * R < x β k}
  have hsub : {k | r < x β k} ⊆ O ∪ B := by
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
