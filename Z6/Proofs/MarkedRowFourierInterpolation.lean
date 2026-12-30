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
public import Z6.Defs.EntryStanding
import Z6.Foundations.TwoPoint
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.RootedTestRefinedTreeNormAux

/-!
# Fourier interpolation for the marked row

Use the preliminary envelope at half the requested loss. This gives a strong integrable power of
its decaying part, so Hölder interpolates the pointwise mass bound with the scaled square norm.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary355

private abbrev Torus := UnitAddTorus (Fin 6)
private abbrev Site := Fin 6 → ℤ

private theorem norm_series_le {k : Site → ℝ} (hk : Summable fun x => |k x|) (θ : Torus) :
    ‖∑' x, (k x : ℂ) • mFourier x θ‖ ≤ ∑' x, |k x| := by
  have hb (x : Site) : ‖(k x : ℂ) • mFourier x θ‖ ≤ |k x| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ x)
  have hs := (Summable.of_norm_bounded hk hb).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hk)

private theorem marked_bounds {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ => (markedKernelHat L β θ).re) ∧
    ∀ θ, (markedKernelHat L β θ).re ≤ 1 := by
  obtain ⟨hs, he⟩ := Auxiliary75.marked_mass hβ
  have habs : (fun x => |markedKernel L β x|) = markedKernel L β :=
    funext fun _ => abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hk : Summable (fun x => |markedKernel L β x|) := habs.symm ▸ hs
  have hc : Continuous (markedKernelHat L β) := by
    apply Auxiliary215.continuous_fourier_series
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  refine ⟨Complex.continuous_re.comp hc, fun θ => ?_⟩
  exact (Complex.re_le_norm _).trans ((norm_series_le hk θ).trans_eq
    ((congrArg tsum habs).trans he))

private theorem fourier_square {L : ℕ} {β : ℝ≥0}
    (k : Site → ℝ) (hk : Summable fun x => |k x|) (hk₂ : Summable fun x => k x ^ 2) :
    (∫ θ : Torus, ‖∑' x, (k x : ℂ) • mFourier x θ‖ ^ 2 ∂nuMeasure L β) ≤
      (scaledNorm L β 2 k).toReal ^ 2 := by
  rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
  · have hz : nuMeasure L β = 0 := by simp [nuMeasure, ← h0]
    rw [hz, integral_zero_measure]
    exact sq_nonneg _
  have hs : Summable fun x => ‖(k x : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  have he : scaledNorm L β 2 (fun x => (k x : ℂ)) = scaledNorm L β 2 k := by
    unfold scaledNorm
    congr 1
    apply eLpNorm_congr_norm_ae
    · exact (measurable_of_countable _).aestronglyMeasurable
    · exact (measurable_of_countable _).aestronglyMeasurable
    exact Eventually.of_forall fun _ => Complex.norm_real _
  have hf : scaledNorm L β 2 k ≠ ⊤ := by
    rw [Auxiliary215.scaledNorm_two hξ k hk₂]
    exact ENNReal.ofReal_ne_top
  have h := eLpNorm_tsum_smul_mFourier_nuMeasure_le L β hs (p := 2) (q := 2) le_rfl
  rw [he] at h
  have h' := ENNReal.toReal_mono hf h
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (Auxiliary215.continuous_fourier_series hs).aestronglyMeasurable, ENNReal.toReal_ofNat] at h'
  simp only [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at h'
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh

/-- The scale in the frequency measure cancels that in the product profile. -/
private theorem profile_bound {d p : ℝ} (hp : 0 < p) (hd : 6 < p * (2 - d)) :
    ∃ D > (0 : ℝ), ∀ L β,
      (∫ θ, Auxiliary344.profile (corrLength L β) d θ ^ p ∂nuMeasure L β) ^ (1 / p) ≤ D := by
  let D := (2 / (p * (2 - d) / 6 - 1)) ^ (6 / p)
  have hD : 0 < D := by
    have : 0 < p * (2 - d) / 6 - 1 := by linarith
    unfold D
    positivity
  refine ⟨D, hD, fun L β => ?_⟩
  rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
  · have hz : nuMeasure L β = 0 := by simp [nuMeasure, ← h0]
    rw [hz, integral_zero_measure, Real.zero_rpow (by positivity)]
    exact hD.le
  let ξ := corrLength L β
  have hi : 0 < ξ := hξ
  have hnorm : eLpNorm (Auxiliary344.profile ξ d) (ENNReal.ofReal p) (nuMeasure L β) ≤
      ENNReal.ofReal D := by
    rw [eLpNorm_nuMeasure hξ, ENNReal.toReal_ofReal hp.le]
    refine (mul_le_mul_right (Auxiliary344.profile_norm ξ d p hi hp hd) _).trans_eq ?_
    change ENNReal.ofReal (ξ ^ (6 * p⁻¹)) * ENNReal.ofReal (D * ξ ^ (-6 / p)) = _
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hi,
      show 6 * p⁻¹ + -6 / p = 0 by ring, Real.rpow_zero, mul_one]
  have hreal := ENNReal.toReal_le_of_le_ofReal hD.le hnorm
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (Auxiliary344.continuous_profile ξ d hi.le).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hreal
  simpa only [Real.norm_of_nonneg (Auxiliary344.profile_nonneg ξ d hi.le _), one_div] using hreal

private theorem holder_step {μ : Measure Torus} [IsFiniteMeasure μ]
    {g P : Torus → ℝ} (hg : Continuous g) (hP : Continuous P)
    (hg₀ : ∀ θ, 0 ≤ g θ) (hP₀ : ∀ θ, 0 ≤ P θ)
    {p q b N D : ℝ} (hpq : p.HolderConjugate q) (hb : 0 < b) (hbq : b * q = 2)
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hg₂ : (∫ θ, g θ ^ 2 ∂μ) ≤ N ^ 2)
    (hPD : (∫ θ, P θ ^ p ∂μ) ^ (1 / p) ≤ D) :
    (∫ θ, P θ * g θ ^ b ∂μ) ≤ D * N ^ b := by
  have hc : Continuous fun θ => g θ ^ b :=
    hg.rpow continuous_const fun _ => Or.inr hb
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq (f := P)
    (g := fun θ => g θ ^ b) (Eventually.of_forall hP₀)
    (Eventually.of_forall fun θ => Real.rpow_nonneg (hg₀ θ) _)
    (hP.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
  have he (θ : Torus) : (g θ ^ b) ^ q = g θ ^ 2 := by
    rw [← Real.rpow_mul (hg₀ θ), hbq, Real.rpow_two]
  simp_rw [he] at h
  have hq := hpq.symm.pos
  have h₂ : (∫ θ, g θ ^ 2 ∂μ) ^ (1 / q) ≤ N ^ b := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hg₂
      (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_mul hN]
    congr 1
    rw [← hbq]
    field_simp
  exact h.trans (mul_le_mul hPD h₂
    (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) hD)

private theorem weighted_square {μ : Measure Torus} [IsFiniteMeasure μ]
    {f g P : Torus → ℝ} (hf : Continuous f) (hg : Continuous g) (hP : Continuous P)
    (hg₀ : ∀ θ, 0 ≤ g θ) (hP₀ : ∀ θ, 0 ≤ P θ)
    {a b m N D A t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 2)
    (hm : 0 ≤ m) (hN : 0 ≤ N) (hD : 0 ≤ D) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (henv : ∀ θ, f θ ≤ A * (P θ + t)) (hgm : ∀ θ, g θ ≤ m)
    (hg₂ : (∫ θ, g θ ^ 2 ∂μ) ≤ N ^ 2)
    (hH : (∫ θ, P θ * g θ ^ b ∂μ) ≤ D * N ^ b) :
    Integrable (fun θ => f θ * g θ ^ 2) μ ∧
    (∫ θ, f θ * g θ ^ 2 ∂μ) ≤ A * (D + 1) * m ^ a * N ^ b + A * (D + 1) * t * N ^ 2 := by
  have hfi : Integrable (fun θ => f θ * g θ ^ 2) μ :=
    (hf.mul (hg.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpi : Integrable (fun θ => A * m ^ a * (P θ * g θ ^ b)) μ :=
    (continuous_const.mul (hP.mul (hg.rpow continuous_const fun _ => Or.inr hb))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hti : Integrable (fun θ => A * t * g θ ^ 2) μ :=
    (continuous_const.mul (hg.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ θ, A * m ^ a * (P θ * g θ ^ b) + A * t * g θ ^ 2 ∂μ := by
      refine integral_mono hfi (hpi.add hti) fun θ => ?_
      have hn := hg₀ θ
      have hsq : g θ ^ 2 ≤ m ^ a * g θ ^ b := by
        rw [← Real.rpow_two, ← hab, Real.rpow_add_of_nonneg hn ha hb.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn (hgm θ) ha)
          (Real.rpow_nonneg hn _)
      calc
        f θ * g θ ^ 2 ≤ A * (P θ + t) * g θ ^ 2 :=
          mul_le_mul_of_nonneg_right (henv θ) (sq_nonneg _)
        _ = A * P θ * g θ ^ 2 + A * t * g θ ^ 2 := by ring
        _ ≤ A * P θ * (m ^ a * g θ ^ b) + A * t * g θ ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hsq (mul_nonneg hA (hP₀ θ))) _
        _ = A * m ^ a * (P θ * g θ ^ b) + A * t * g θ ^ 2 := by ring
    _ ≤ A * m ^ a * (D * N ^ b) + A * t * N ^ 2 := by
      rw [integral_add hpi hti, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hH (by positivity))
        (mul_le_mul_of_nonneg_left hg₂ (by positivity))
    _ = A * D * m ^ a * N ^ b + A * t * N ^ 2 := by ring
    _ ≤ _ := by
      have h₁ : A * D ≤ A * (D + 1) := by gcongr; linarith
      have h₂ : A ≤ A * (D + 1) := le_mul_of_one_le_right hA (by linarith)
      gcongr

private theorem lambda_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ flowLambda L β := by
  have hs : 0 ≤ flowS L β := by
    unfold flowS xiSqReal chiReal
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  unfold flowLambda continuumC4
  positivity

/-- If the flow parameter exceeds one, the mass bound alone controls the floor. -/
private theorem profile_envelope {L : ℕ} {β : ℝ≥0} {ε A : ℝ}
    (hε : 0 < ε) (hεsmall : ε < 1 / 10) (hA : 0 < A)
    (hu : ∀ θ, (markedKernelHat L β θ).re ≤ 1)
    (henv : ∀ θ, (markedKernelHat L β θ).re ≤ A *
      ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε / 2) +
        flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε / 2))) (θ : Torus) :
    (markedKernelHat L β θ).re ≤ (A + 1) *
      (Auxiliary344.profile (corrLength L β) (ε / 2 - 2) θ + flowLambda L β ^ (3 / 5 - ε)) := by
  have hξ := corrLength_nonneg L β
  have hP := Auxiliary344.profile_nonneg _ (ε / 2 - 2) hξ θ
  have hl := lambda_nonneg L β
  have ht : 0 ≤ 3 / 5 - ε := by linarith
  rcases le_total (flowLambda L β) 1 with hl₁ | hl₁
  · have hd := Auxiliary344.radial_le_profile _ (ε / 2 - 2) hξ (by linarith) θ
    rw [show -2 + (ε / 2 - 2) = -4 + ε / 2 by ring] at hd
    have hh := henv θ
    rw [min_eq_left (by norm_num : (3 / 5 : ℝ) ≤ 1)] at hh
    refine hh.trans (le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hd (Real.rpow_le_rpow_of_exponent_ge' hl hl₁ ht
        (by linarith : 3 / 5 - ε ≤ 3 / 5 - ε / 2))) hA.le) ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hP (Real.rpow_nonneg hl _))
  · exact (hu θ).trans (one_le_mul_of_one_le_of_one_le (by linarith)
      ((Real.one_le_rpow hl₁ ht).trans (le_add_of_nonneg_left hP)))

private theorem interpolate (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10)
    (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    (∀ θ, (markedKernelHat L β θ).re ≤ A *
      ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε / 2) +
        flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε / 2))) →
    ∀ k : Site → ℝ, Summable (fun x => |k x|) → Summable (fun x => k x ^ 2) →
      let m := ∑' x, |k x|
      let N := (scaledNorm L β 2 k).toReal
      let f := fun θ : Torus =>
        (markedKernelHat L β θ).re * ‖(∑' x, (k x : ℂ) • mFourier x θ)‖ ^ 2
      Integrable f (nuMeasure L β) ∧
      (∫ θ, f θ ∂nuMeasure L β) ≤ C * m ^ ((4 - ε) / 3) * N ^ ((2 + ε) / 3) +
        C * flowLambda L β ^ (3 / 5 - ε) * N ^ 2 := by
  let p := 6 / (4 - ε)
  let q := 6 / (2 + ε)
  have h4 : 0 < 4 - ε := by linarith
  have hp : 1 < p := by unfold p; rw [lt_div_iff₀ h4]; linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simp only [p, q, inv_div]
    ring
  have hd : 6 < p * (2 - (ε / 2 - 2)) := by
    unfold p
    rw [div_mul_eq_mul_div, lt_div_iff₀ h4]
    linarith
  have hb : 0 < (2 + ε) / 3 := by positivity
  have hbq : (2 + ε) / 3 * q = 2 := by
    unfold q
    field_simp
    ring
  obtain ⟨D, hD, hP⟩ := profile_bound hpq.pos hd
  refine ⟨(A + 1) * (D + 1), by positivity, ?_⟩
  intro L β hβ henv k hk hk₂
  obtain ⟨hf, hu⟩ := marked_bounds hβ
  have hξ := corrLength_nonneg L β
  have hc := Auxiliary344.continuous_profile _ (ε / 2 - 2) hξ
  have hn := Auxiliary344.profile_nonneg _ (ε / 2 - 2) hξ
  have hs : Summable fun x => ‖(k x : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  have hg := (Auxiliary215.continuous_fourier_series hs).norm
  have hg₂ := fourier_square (L := L) (β := β) k hk hk₂
  have hH := holder_step hg hc (fun _ => norm_nonneg _) hn hpq hb hbq
    ENNReal.toReal_nonneg hD.le hg₂ (hP L β)
  exact weighted_square hf hg hc (fun _ => norm_nonneg _) hn
    (a := (4 - ε) / 3) (by positivity) hb (by ring)
    (tsum_nonneg fun _ => abs_nonneg _) ENNReal.toReal_nonneg hD.le (by positivity)
    (Real.rpow_nonneg (lambda_nonneg L β) _) (profile_envelope hε hεsmall hA hu henv)
    (norm_series_le hk) hg₂ hH

end Auxiliary355

set_option linter.unusedVariables false in
/-- The kernel has finite mass and scaled L² norm. The preliminary envelope uses H2 below entry.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem marked_row_fourier_interpolation_of_inputs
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
    (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
    ∀ k : (Fin 6 → ℤ) → ℝ, Summable (fun x => |k x|) → Summable (fun x => k x ^ 2) →
      let m := ∑' x, |k x|
      let N := (scaledNorm L β 2 k).toReal
      let f := fun θ : UnitAddTorus (Fin 6) =>
        (markedKernelHat L β θ).re * ‖(∑' x : Fin 6 → ℤ, ((k x : ℝ) : ℂ) • mFourier x θ)‖ ^ 2
      Integrable f (nuMeasure L β) ∧
      (∫ θ, f θ ∂nuMeasure L β) ≤ C * m ^ ((4 - ε) / 3) * N ^ ((2 + ε) / 3) +
        C * flowLambda L β ^ (3 / 5 - ε) * N ^ 2 := by
  -- Use just the preliminary three-fifths clause of the envelope input.
  obtain ⟨τe₀, hτe₀, he⟩ := (h_marked_and_two_point_fourier_envelopes
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth).2
    (ε / 2) (by positivity)
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨A, hA, L₀, henv⟩ := he τe hτe hτle Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, hi⟩ := Auxiliary355.interpolate ε hε hεsmall A hA
  refine ⟨C, hC, L₀, ?_⟩
  intro L hL T hstanding β hβ ht₀ ht
  exact hi L β hβ fun θ => (henv L hL T hstanding β hβ ht₀ ht θ).1

end Z6
