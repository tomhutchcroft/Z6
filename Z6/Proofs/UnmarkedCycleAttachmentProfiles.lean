module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Unmarked cycle attachment profiles

Restrict the scalar and operator profiles to the coefficient ball and use the stopped variance
bound. The scalar input's fourth moment follows from the entry history and the pivotal convolution
estimate.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem aux25_narrow_ball {d x : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : x ≤ 2 * d ^ (-(1 / 1000000 : ℝ))) :
    max 1 x ≤ 2 * d ^ (-(1 / 1000000 : ℝ)) ∧
      max 1 x ≤ 4 * d ^ (-(1 / 128 : ℝ)) ∧ x ≤ 2 * d ^ (-(1 / 128 : ℝ)) := by
  have hu : 1 ≤ d ^ (-(1 / 1000000 : ℝ)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hd hd1
      (show -(1 / 1000000 : ℝ) ≤ 0 by norm_num)
  have he : d ^ (-(1 / 1000000 : ℝ)) ≤ d ^ (-(1 / 128 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hr := max_le (show 1 ≤ 2 * d ^ (-(1 / 1000000 : ℝ)) by linarith) hx
  exact ⟨hr, by linarith, by linarith⟩

private theorem aux25_scalar_power {d R : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hR : 0 ≤ R) (hr : R ≤ 2 * d ^ (-(1 / 1000000 : ℝ))) :
    R ^ 4 * Real.sqrt d ≤ 16 * d ^ (2 / 100000 : ℝ) := by
  calc
    _ ≤ (2 * d ^ (-(1 / 1000000 : ℝ))) ^ 4 * Real.sqrt d := by gcongr
    _ = 16 * d ^ (-(1 / 1000000 : ℝ) * 4 + 1 / 2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, Real.sqrt_eq_rpow, mul_assoc,
        ← Real.rpow_add hd]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by norm_num)

private theorem aux25_log_power {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have ht := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow, one_div d, Real.sqrt_inv] at ht
  rw [one_div d]
  refine (mul_le_mul_of_nonneg_left ht hd.le).trans_eq ?_
  rw [show d * ((Real.sqrt d)⁻¹ / (1 / 2)) = 2 * (d / Real.sqrt d) by ring, Real.div_sqrt]

private theorem aux25_profile_estimate {d R C D x y : ℝ} {e : ℝ≥0∞}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hR : 0 ≤ R) (hr : R ≤ 2 * d ^ (-(1 / 1000000 : ℝ)))
    (hx : x ≤ C * R ^ 4 * Real.sqrt d) (hy : y ≤ C * R ^ 4 * d * Real.log (1 / d))
    (he : e ≤ ENNReal.ofReal (D * d ^ (1 / 288 : ℝ))) :
    e < ⊤ ∧ x + y + e.toReal ≤ (48 * C + D + 1) * d ^ (2 / 100000 : ℝ) := by
  have hs : C * R ^ 4 * Real.sqrt d ≤ C * (16 * d ^ (2 / 100000 : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (aux25_scalar_power hd hd1 hR hr) hC.le
  have ha := calc
    y ≤ C * R ^ 4 * (d * Real.log (1 / d)) := by rwa [← mul_assoc]
    _ ≤ C * R ^ 4 * (2 * Real.sqrt d) :=
      mul_le_mul_of_nonneg_left (aux25_log_power hd) (by positivity)
    _ = 2 * (C * R ^ 4 * Real.sqrt d) := by ring
  have hb := calc
    e.toReal ≤ D * d ^ (1 / 288 : ℝ) := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ D * d ^ (1 / 288 : ℝ))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    _ ≤ D * d ^ (2 / 100000 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hD.le
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  linarith only [hs, hx, ha, hb, Real.rpow_pos_of_pos hd (2 / 100000 : ℝ)]

private theorem aux25_variance_bound {L : ℕ} {δ M c₀ T C : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hC : 1 ≤ C) (θ : UnitAddTorus (Fin 6)) :
    markVariance L β θ ≤ ENNReal.ofReal (C * flowLambda L β ^ (3 / 5 - 4 / 1000000 : ℝ)) := by
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have hn : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  have hpb := (hist.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hs' hT).2.2.2.1
  rw [Real.toNNReal_coe] at hpb
  have hv : markVariance L β θ ≤ ENNReal.ofReal (flowLambda L β) :=
    (le_iSup (markVariance L β) θ).trans ((le_add_self).trans hpb)
  refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = (1 : ℝ) * flowLambda L β ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
    _ ≤ _ := mul_le_mul hC (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num))
      (by positivity) (by linarith)

private theorem aux25_entry_sigma {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) :
    EntrySigmaFourthMoment (272 * |K 2|) L := by
  intro b hb h₀ h₁
  obtain ⟨hG, -, -, -, -, hstep, hm, -⟩ := hist.2 b hb h₀ h₁
  refine ⟨(Auxiliary1098.spatialSeries hL hb 4).2.1,
    (Auxiliary1098.sigmaBound hL hb hstep 4 (by norm_num)).trans ?_⟩
  apply (div_le_iff₀ (by linarith only [hG] : 0 < flowG L b)).mpr
  have h : twoPointMoment L b 4 ≤ |K 2| * corrLength L b ^ 4 :=
    (hm 2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.sqrt_nonneg _) _))
  exact le_trans (by linarith only [h] :
    _ ≤ 272 * |K 2| * corrLength L b ^ 4 * (1 / 2)) (by gcongr)

private theorem aux25_cycle_profiles_zero {L order : ℕ} {Klook C Cmark : ℝ} {Cform : ℕ → ℝ}
    (profiles : EntryCycleProfiles Klook order C Cmark Cform L) :
    EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro b hb hs ht
  obtain ⟨hlook, hsq, hint, hratio, hunmarked, hthree, hmarked, hform⟩ := profiles b hb hs ht
  exact ⟨hlook, hsq, hint, hratio, hunmarked, hthree, hmarked,
    fun m hm => hform m (hm.trans (Nat.zero_le order))⟩

set_option linter.unusedVariables false in
/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem unmarked_cycle_attachment_profiles_alt_of_inputs
    (h_scalar_fourier_profile_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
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
    (h_wide_ball_operator_profile :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let err := F22.operatorProfileError L
        ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
          err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) := by
  -- Both input estimates apply for every tolerance in the standing bundle.
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cs, hCs, Ls, scalar⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨Co, hCo, Lo, operator⟩ :=
    h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  refine ⟨48 * Cs + Co + 1, by positivity, max (max Ls Lo) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T standing β hβ hs hT
  dsimp only
  intro θ hθ
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLs, hLo⟩, hL₁, hLc⟩ := hL
  obtain ⟨hist, -, -, -, hop, -, -, hcycle⟩ := standing
  obtain ⟨hd, hd1⟩ := Auxiliary242.lambda_le_one hL₁ hLc hist hβ hs hT
  obtain ⟨hcoeff, hscalarBall, hoperatorBall⟩ := aux25_narrow_ball hd hd1 hθ
  obtain ⟨hsum, hφ, ha, -, -, -⟩ :=
    scalar L hLs T hist (aux25_entry_sigma hL₁ hist) β hβ hs hT θ hscalarBall
  have herr := operator L hLo T hist hop (aux25_cycle_profiles_zero hcycle) β hβ hs hT θ hoperatorBall
  obtain ⟨hfinite, herror⟩ :=
    aux25_profile_estimate hd hd1 hCs hCo (le_trans zero_le_one (le_max_left _ _)) hcoeff hφ ha herr
  exact ⟨hsum, hfinite, herror,
    aux25_variance_bound hist hβ hs hT hd hd1 (by linarith only [hCs, hCo]) θ⟩

end Z6
