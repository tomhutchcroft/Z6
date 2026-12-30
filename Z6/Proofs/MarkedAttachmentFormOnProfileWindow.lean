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
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Assembly.PhiBounds
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# The marked attachment form on the profile window (entry-standing form)

Test the degree-one polynomial estimate on the volume times the Fourier mark. On the part of the
window before entry, use the cycle profiles at scale j.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2978.MarkedAttachmentFormOnProfileWindow

private theorem aux26_entry_sigma {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) :
    EntrySigmaFourthMoment (272 * |K 2|) L := by
  intro b hb h₀ h₁
  obtain ⟨hG, -, -, -, -, hstep, hm, -⟩ := hist.2 b hb h₀ h₁
  refine ⟨(Auxiliary1098.spatialSeries hL hb 4).2.1, (Auxiliary1098.sigmaBound hL hb hstep 4 (by norm_num)).trans ?_⟩
  apply (div_le_iff₀ (by linarith only [hG] : 0 < flowG L b)).mpr
  have h : twoPointMoment L b 4 ≤ |K 2| * corrLength L b ^ 4 :=
    (hm 2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.sqrt_nonneg _) _))
  exact le_trans (by linarith only [h] :
    _ ≤ 272 * |K 2| * corrLength L b ^ 4 * (1 / 2)) (by gcongr)

private theorem aux26_marked_test {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let ZX (A : Set (Fin 6 → ℤ)) := (normalizedVolume L b A : ℂ) * X A
    IsCovariant θ ZX ∧
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      max ‖ZX A‖ ‖ZX A‖ ≤ 1 + normalizedVolume L b A ^ 1) ∧
    clusterInner L b ZX X = markedKernelHat L b θ ∧
    clusterInner L b X ZX = markedKernelHat L b θ := by
  intro X ZX
  refine ⟨?_, ?_, ?_⟩
  · intro A hA x
    dsimp only [ZX, X]
    rw [Auxiliary265.isCovariant_fourierMark θ A hA x]
    simp only [normalizedVolume, Set.encard_vadd_set]
    ring
  · intro A _
    have hz : 1 ≤ zetaReal L b := one_le_zetaReal (by simpa using hb)
    have hZ : 0 ≤ normalizedVolume L b A :=
      div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hz)
    rw [max_self, pow_one]
    dsimp only [ZX, X]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
    exact (mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le θ A)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have hq := (mark_residual_and_kernel_identities hL hb θ).2.2.2.2.1
    rw [hq, ← volumeBiasedComplex_ofReal]
    constructor
    · unfold clusterInner
      congr 1
      funext _ A
      dsimp only [ZX, X]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
      push_cast
      rfl
    · unfold clusterInner
      congr 1
      funext _ A
      dsimp only [ZX, X]
      rw [mul_left_comm, Complex.conj_mul']
      push_cast
      rfl

-- Control the relative error in ξ² and fit the profile ball at d inside the test
-- ball at each scale s ≤ A d. The power limit and logarithm estimates follow
-- CoarseSquareStopStrict.small_powers and ScalarFourierReciprocalEstimate.log_bound.
private theorem aux26_small_scales {A W : ℝ} (hA : 0 < A) (hW : 0 < W) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ η →
      1 ≤ d ^ (-(1 / 1000000 : ℝ)) ∧ W * d * Real.log (1 / d) ≤ 1 ∧
      ∀ s : ℝ, 0 < s → s ≤ A * d →
        2 * d ^ (-(1 / 1000000 : ℝ)) ≤ s ^ (-(1 / 128 : ℝ)) := by
  have lim (q : ℝ) (hq : 0 < q) (B : ℝ) :
      Tendsto (fun d : ℝ => B * d ^ q) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr hq.le)).tendsto.const_mul B
    simpa only [Real.zero_rpow hq.ne', mul_zero] using h
  have hev := ((lim (1 / 2) (by norm_num) (W * 2)).eventually (gt_mem_nhds zero_lt_one)).and
    ((lim (-(1 / 1000000) + 1 / 128) (by norm_num) (2 * A ^ (1 / 128 : ℝ))).eventually
      (gt_mem_nhds zero_lt_one))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min 1 (r / 2), by positivity, fun d hd h => ?_⟩
  obtain ⟨hd1, hdr⟩ := le_min_iff.mp h
  obtain ⟨hlog, hball⟩ := hr' (y := d) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]
    linarith)
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num), ?_, ?_⟩
  · have ht := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow, one_div d, Real.sqrt_inv] at ht
    rw [one_div d]
    refine (mul_le_mul_of_nonneg_left ht (mul_nonneg hW.le hd.le)).trans ?_
    calc
      _ = W * 2 * (d / Real.sqrt d) := by ring
      _ ≤ 1 := by rw [Real.div_sqrt, Real.sqrt_eq_rpow]; exact hlog.le
  · intro s hs hsd
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hs hsd (by norm_num : -(1 / 128 : ℝ) ≤ 0))
    rw [Real.rpow_neg (mul_pos hA hd).le, ← one_div, le_div_iff₀ (by positivity),
      Real.mul_rpow hA.le hd.le]
    refine le_trans (le_of_eq ?_) hball.le
    rw [Real.rpow_add hd]
    ring

private theorem aux26_window_frequency {L : ℕ} {b β : ℝ≥0} {θ : UnitAddTorus (Fin 6)} {Ω ε : ℝ}
    (hξ : 0 < xiSqReal L β) (ht : flowTime L b ≤ flowTime L β)
    (hθ : torusFreqNorm θ * corrLength L β ≤ 2 * Ω) (hε : ε ≤ 1)
    (hr : |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤ ε) :
    torusFreqNorm θ * corrLength L b ≤ 4 * Ω := by
  have he : Real.exp (-(flowTime L β - flowTime L b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hsq : xiSqReal L b ≤ 2 * xiSqReal L β := by
    have h := (abs_le.mp (hr.trans hε)).2
    rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hξ.le he) (by norm_num))
  have hlen : corrLength L b ≤ 2 * corrLength L β := by
    apply (pow_le_pow_iff_left₀ (corrLength_nonneg L b)
      (mul_nonneg (by norm_num) (corrLength_nonneg L β)) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, corrLength_sq, corrLength_sq]
    linarith
  have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  linarith only [hθ, mul_le_mul_of_nonneg_left hlen hk]

private theorem aux26_profile_floor {L : ℕ} {b : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    {Ω P B : ℝ} (hΩ : 1 ≤ Ω) (hP : 0 < P) (hPB : P ≤ B)
    (hθ : torusFreqNorm θ * corrLength L b ≤ 4 * Ω)
    (hφ : F22.psiAtFrequency L b θ / P ≤ phi L b θ) :
    1 / (3 * B * Ω ^ 2) ≤ phi L b θ := by
  let x := torusFreqNorm θ * corrLength L b
  have hx : 0 ≤ x := mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L b)
  have hn : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ = |x| := by
    simp
  have hden : 1 + x ^ 2 / 12 ≤ 3 * Ω ^ 2 := by
    nlinarith only [hΩ, pow_le_pow_left₀ hx hθ 2]
  refine le_trans ?_ hφ
  unfold F22.psiAtFrequency profilePsi
  rw [hn, sq_abs, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 3 * Ω ^ 2 * B := by gcongr
    _ = _ := by ring

private theorem aux26_uniform_error {A B D s d Ω C : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hd : 0 < d) (hΩ : 1 ≤ Ω) (hs : 0 < s)
    (hsd : s ≤ A * d) (hC : C ≤ D) :
    C / (1 / (3 * B * Ω ^ 2)) * s ^ (1 / 600 : ℝ) ≤
      (D * (3 * B) * A ^ (1 / 600 : ℝ)) * Ω ^ 2 * d ^ (1 / 600 : ℝ) := by
  have hΩ' : 0 < Ω := zero_lt_one.trans_le hΩ
  calc
    _ ≤ D / (1 / (3 * B * Ω ^ 2)) * (A * d) ^ (1 / 600 : ℝ) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hC (by positivity))
        (Real.rpow_le_rpow hs.le hsd (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [div_div_eq_mul_div, Real.mul_rpow hA.le hd.le]; ring

end Auxiliary2978.MarkedAttachmentFormOnProfileWindow

theorem marked_attachment_form_on_profile_window_of_inputs
    (h_polynomially_bounded_attachment_form : ∀ (m : ℕ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
      (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      let d := flowLambda L β
      ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
        torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
      let X := fourierMark θ
      let inner := clusterInner L β
      let cov := IsCovariant θ
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
      Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
      Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
      Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
      ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * d ^ (1 / 600 : ℝ))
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
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    ∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
    let X := fourierMark θ
    let ZX (A : Set (Fin 6 → ℤ)) := (normalizedVolume L b A : ℂ) * X A
    let F A := conj (ZX A) * contactOperator L b ZX A
    let a := F22.scalarAttachmentRatio L b θ
    Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧
    Integrable (fun q => F q.1) (rootedLaw L b) ∧
    ‖clusterInner L b ZX (contactOperator L b ZX) -
      (a : ℂ) * markedKernelHat L b θ ^ 2‖ ≤ C * Ω ^ 2 * d ^ (1 / 600 : ℝ) := by
  obtain ⟨τe₀, hτe₀, forms⟩ := h_polynomially_bounded_attachment_form 1 Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, fun τe hτe hτe₀' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst h1 => ?_⟩
  obtain ⟨Cf, hCf, Nf, forms⟩ := forms τe hτe hτe₀' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Np, profiles⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨_, _, _, _, Cw, hCw, _, _, Nw, windows⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  let A := 2 / c₀
  let B := max Cp Cop
  let D := max Cf (Cform 1)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := hCp.trans_le (le_max_left _ _)
  have hD : 0 < D := hCf.trans_le (le_max_left _ _)
  obtain ⟨η, hη, small⟩ := Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_small_scales hA hCw
  obtain ⟨N, hN, large⟩ := Auxiliary265.exists_entryJ_small c₀ η hη
  refine ⟨D * (3 * B) * A ^ (1 / 600 : ℝ), by positivity, max (max Nf Np) (max Nw N), ?_⟩
  intro L hL T hES β hβ hstart hT d Ω H θ hθ b hb htime X ZX F a
  have hist : EntryHistory L δ M c₀ K K' T := hES.1
  have ops : EntryOperatorProfiles Cb CopAbs Klook Cop L := hES.2.2.2.2.1
  have cycles : EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L := hES.2.2.2.2.2.2.2
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hLf, hLp⟩, hLw, hLN⟩ := hL
  have hL := hN.trans hLN
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [hstart, Auxiliary269.one_le_entryS0 hL]
  obtain ⟨_, hd, _, hξ⟩ := Auxiliary1098.positive hL hβ hhalf
  have hdη : d ≤ η := (Auxiliary269.lambda_le_of_stopped hL hist hβ hstart hT).2.trans (large L hLN)
  obtain ⟨hΩ, hε, hball⟩ := small d hd hdη
  -- Window availability puts b in the history even when its time precedes entry.
  have hw := (windows L hLw T hist).2.1 β hβ hstart hT
  obtain ⟨_, _, hleft, heq⟩ := hw.2.2.2.2
  rw [one_mul] at heq
  have hbhalf : entryS0 L / 2 ≤ flowTime L b := (hleft.trans_eq heq).trans htime
  have hbc : (b : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hb) hβ
  have hbt := Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne
  have hscale := hw.2.2.2.1 b hb (by
    rw [one_mul]
    exact sub_le_comm.mp htime)
  have hfreq : torusFreqNorm θ * corrLength L b ≤ 4 * Ω :=
    Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_window_frequency hξ hbt hθ hε hscale.2.2.1
  have balls (s : ℝ) (hs : 0 < s) (hsd : s ≤ A * d) :
      torusFreqNorm θ * corrLength L b ≤ 2 * s ^ (-(1 / 128 : ℝ)) ∧
      max 1 (torusFreqNorm θ * corrLength L b) ≤ 4 * s ^ (-(1 / 128 : ℝ)) := by
    have hu : 2 * Ω ≤ s ^ (-(1 / 128 : ℝ)) := hball s hs hsd
    constructor
    · linarith only [hu, hfreq]
    · exact max_le (by linarith only [hΩ, hu]) (by linarith only [hΩ, hu, hfreq])
  -- A common scalar lower bound for both time ranges.
  let c := 1 / (3 * B * Ω ^ 2)
  have hc : 0 < c := by
    have : 0 < Ω := zero_lt_one.trans_le hΩ
    unfold c
    positivity
  obtain ⟨hcov, hgrowth, hZX, hXZ⟩ := Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_marked_test hL hbc θ
  have hprod : (a : ℂ) * markedKernelHat L b θ ^ 2 =
      (a : ℂ) * clusterInner L b ZX X * clusterInner L b X ZX := by
    rw [hZX, hXZ, sq, mul_assoc]
  rw [hprod]
  -- The available attachment estimate uses λ after entry and j before entry.
  rcases le_total (entryS0 L) (flowTime L b) with hpost | hpre
  · have hs := (Auxiliary1098.positive hL hbc hbhalf).2.1
    have hsd : flowLambda L b ≤ A * d :=
      hscale.1.trans (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hc₀).mpr (by linarith only [hc₀₁])) hd.le)
    obtain ⟨hf, hp⟩ := balls _ hs hsd
    have hprof := profiles L hLp T hist (Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_entry_sigma hL hist) b hbc hpost
      (hbt.trans hT) θ hp
    have hφ : c ≤ phi L b θ :=
      Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_profile_floor hΩ hCp (le_max_left _ _) hfreq hprof.2.2.2.1
    obtain ⟨hsum, hform⟩ := forms L hLf T hES b hbc hpost (hbt.trans hT) θ c hc hφ hf
    obtain ⟨hint, _, _, herr⟩ := hform ZX ZX hcov hcov hgrowth
    refine ⟨hsum, hint, le_trans ?_ (Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_uniform_error hA hB hD hd hΩ hs hsd
      (le_max_left Cf (Cform 1)))⟩
    simpa only [a, F22.scalarAttachmentRatio, Real.toNNReal_coe] using herr
  · have hs := entryJ_pos hL
    have hsd : entryJ L ≤ A * d := by
      have hj : c₀ * entryJ L ≤ 2 * d := (hist.2 b hbc hbhalf hpre).2.1.trans hscale.1
      rw [show A * d = 2 * d / c₀ by unfold A; ring]
      exact (le_div_iff₀ hc₀).mpr (by rwa [mul_comm])
    obtain ⟨hf, hp⟩ := balls _ hs hsd
    have h32 : entryS0 L / 32 ≤ flowTime L b := by
      linarith only [hbhalf, Auxiliary269.one_le_entryS0 hL]
    have hprof := (ops b hbc h32 hpre).2.2.1 θ hp
    have hCop : 0 < Cop := by
      have hpos := (phi_bounds hL hbc θ).2.2
      have hmul := (hpos.1.trans_le hpos.2).trans_le hprof.2.2.1
      exact pos_of_mul_pos_left hmul (by unfold F22.psiAtFrequency profilePsi; positivity)
    have hφ : c ≤ phi L b θ :=
      Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_profile_floor hΩ hCop (le_max_right _ _) hfreq hprof.2.1
    obtain ⟨hsum, hform⟩ := (cycles b hbc hbhalf hpre).2.2.2.2.2.2.2 1 h1 θ c hc hφ hf
    obtain ⟨hint, _, _, herr⟩ := hform ZX ZX hcov hcov hgrowth
    exact ⟨hsum, hint, herr.trans (Auxiliary2978.MarkedAttachmentFormOnProfileWindow.aux26_uniform_error hA hB hD hd hΩ hs hsd
      (le_max_right Cf (Cform 1)))⟩

end Z6
