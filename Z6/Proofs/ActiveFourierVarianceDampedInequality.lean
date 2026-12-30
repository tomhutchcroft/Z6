module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Damping the Fourier variance on active frequencies -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace ActiveFourierVarianceDampedInequality
open scoped Pointwise

variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}

private theorem residual_cov (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    IsCovariant θ (markResidual L β θ) := by
  intro A hA x
  have e : x +ᵥ A = (· + x) '' A := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩
  rw [markResidual, markResidual, Auxiliary265.isCovariant_fourierMark θ A hA x, e,
    Auxiliary417.contactOperator_fourierMark_cov hL hβ]
  ring

private theorem residual_orthogonal (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) (hA : markVariance L β θ ≠ ⊤) :
    clusterInner L β (fourierMark θ) (markResidual L β θ) = 0 := by
  let X := fourierMark θ
  let r := markRayleigh L β θ
  let N := markResidual L β θ
  have hx : Auxiliary265.nsq L β X ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Auxiliary265.nsq_fourierMark_le_one hβ θ)
  have hy : Auxiliary265.nsq L β (fun A => r * X A) ≠ ⊤ := by
    rw [Auxiliary265.nsq_const_mul hβ]
    exact ENNReal.mul_ne_top (by finiteness) hx
  have he : (fun A => N A + r * X A) = contactOperator L β X := by
    funext A
    exact sub_add_cancel _ _
  have hi := Auxiliary265.inner_add_right hβ (f := X) (g := N) hx hA hy
  rw [he, Auxiliary265.inner_const_mul_right, Auxiliary265.inner_fourierMark_self hβ θ] at hi
  have hr : r * (phi L β θ : ℂ) = clusterInner L β X (contactOperator L β X) :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hφ.ne')
  rw [hr] at hi
  exact add_right_cancel (hi.symm.trans (zero_add _).symm)

private theorem residual_sup (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : ‖markRayleigh L β θ‖ ≤ 2)
    (hrow : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => markResidual L β θ p.1) ⊤
      (rootedLaw L β) ≤ ENNReal.ofReal (3 / flowG L β) := by
  obtain ⟨hG, hG1, -⟩ := flowG_flowV_bounds hL hβ
  rw [eLpNorm_exponent_top (Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L β] with p hp
  have hTX : ‖contactOperator L β (fourierMark θ) p.1‖ ≤ (flowG L β)⁻¹ := by
    obtain ⟨A, hA⟩ := hp.exists_finset_coe
    rw [← hA]
    rcases A.eq_empty_or_nonempty with h | h
    · rw [contactOperator, finLift_coe, h]
      simp [inv_nonneg.mpr hG.le]
    · exact (Auxiliary417.contactOperator_bound hL hβ hG _ (Auxiliary265.norm_fourierMark_le θ) A).trans
        (by rw [one_mul]; exact hrow A h)
  rw [markResidual]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, div_eq_mul_inv]
  have hm := mul_le_mul hr (Auxiliary265.norm_fourierMark_le θ p.1) (norm_nonneg _) (by norm_num)
  have hGi : 1 ≤ (flowG L β)⁻¹ := (one_le_inv₀ hG).mpr hG1
  linarith only [hTX, hm, hGi]

-- With τ = 1/576, Young's inequality spends 1/16 of the variance
-- on each factor of the Cauchy–Schwarz bound.
private theorem pairing_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g : Set (Fin 6 → ℤ) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Auxiliary265.nsq L β f ≠ ⊤)
    (hg : Auxiliary265.nsq L β g ≤
      ENNReal.ofReal (1 / 576) * Auxiliary265.nsq L β f + ENNReal.ofReal R) :
    3 * ‖clusterInner L β f g‖ ≤ (Auxiliary265.nsq L β f).toReal / 8 + 36 * R := by
  have ht : ENNReal.ofReal (1 / 576) * Auxiliary265.nsq L β f + ENNReal.ofReal R ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ENNReal.ofReal_ne_top⟩
  have hcs := Auxiliary265.norm_inner_le hβ hf (ne_top_of_le_ne_top ht hg)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have h := ENNReal.toReal_mono ht hg
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 576),
    ENNReal.toReal_ofReal hR] at h
  nlinarith only [hcs, h, Real.sq_sqrt (ENNReal.toReal_nonneg (a := Auxiliary265.nsq L β f)),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a := Auxiliary265.nsq L β g)),
    sq_nonneg (Real.sqrt (Auxiliary265.nsq L β f).toReal - 24 * Real.sqrt (Auxiliary265.nsq L β g).toReal)]

private theorem damping_bound {g d δ : ℝ} {r : ℂ} (hδ : δ ≤ 1e-8)
    (hd : d ≤ 1 / 1000) (hg : |g| ≤ 10 * d) (hr : ‖r‖ ≤ 1 + δ) :
    9 / 10 ≤ 3 + 2 * g - 2 * r.re := by
  linarith only [hδ, hd, (abs_le.mp hg).1, (Complex.re_le_norm r).trans hr]

private theorem absorb {d A D a C B : ℝ} {Q : ℂ} {R : ℝ≥0∞}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C) (hB : 0 < B)
    (hA : 0 ≤ A) (ha : 9 / 10 ≤ a)
    (hQ : 3 * ‖Q‖ ≤ A / 8 + 36 * (C * d ^ (1 + (1 / 40 : ℝ))))
    (hD : D + a * A ≤ 3 * Q.re + R.toReal)
    (hR : R ≤ ENNReal.ofReal (B * d ^ (1 + ((1 / 250 : ℝ) / 8) / 4))) :
    3 * ‖Q‖ ≤ A / 8 + (36 * C + B) * d ^ (1 + (1 / 40 : ℝ)) ∧
      D + A / 2 ≤ (36 * C + B) * d ^ (1 + ((1 / 250 : ℝ) / 8) / 4) := by
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hp : d ^ (1 + (1 / 40 : ℝ)) ≤ d ^ (1 + ((1 / 250 : ℝ) / 8) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  constructor
  · linarith only [hQ, mul_nonneg hB.le (Real.rpow_nonneg hd.le (1 + (1 / 40 : ℝ)))]
  · linarith only [hQ, hD, hr, Complex.re_le_norm Q, hA,
      mul_le_mul_of_nonneg_right ha hA, mul_le_mul_of_nonneg_left hp hC.le]

end ActiveFourierVarianceDampedInequality
end Auxiliary2977

theorem active_fourier_variance_damped_inequality_of_inputs
    (h_fourier_mark_variance_deletion_inequality : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
          (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
        ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              ∀ θ : UnitAddTorus (Fin 6),
                let N := markResidual L β θ
                let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
                let near := E (fun A C => ‖N A‖ₑ * Y A C)
                let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
                let remK := 4 * far + 2 * near + 2 * sq
                let prodK := fun A => conj (N A) * contactOperator L β N A
                let Q := volumeBiasedComplex L β (fun _ A => prodK A)
                let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
                let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
                ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
                markVariance L β θ < ⊤ ∧ remK < ⊤ ∧
                Integrable (fun ω =>
                  let A := cluster ω 0
                  (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
                timeDeriv L Avar β + damping * Avar β ≤ 3 * Q.re + remK.toReal)
    (h_final_fourier_envelopes_and_contraction : ∀ (ς R : ℝ) (_hς : 0 < ς) (_hR : 0 < R) (τ C₀ : ℝ) (_hτ : 0 < τ) (_hC₀ : 0 < C₀) (Cb CopAbs : ℝ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            ∀ θ : UnitAddTorus (Fin 6),
            let w := torusFreqNorm θ * corrLength L β
            let q := (markedKernelHat L β θ).re
            let φ := phi L β θ
            (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
            (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
            (w ≤ R * d ^ (-(9/40) : ℝ) →
              q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) ∧
            (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
            (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)) ∧
            ∀ N : Set (Fin 6 → ℤ) → ℂ,
              IsCovariant θ N →
              eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
                (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
              clusterInner L β (fourierMark θ) N = 0 →
              let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
              A ≤ ENNReal.ofReal d →
              volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
                ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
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
    (h_centered_contact_contraction : ∀ (τ C₀ : ℝ) (_hτ : 0 < τ) (_hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            ∀ θ : UnitAddTorus (Fin 6),
            ∀ N : Set (Fin 6 → ℤ) → ℂ,
              IsCovariant θ N →
              eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
                (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
              clusterInner L β (fourierMark θ) N = 0 →
              let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
              A ≤ ENNReal.ofReal d →
              volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
                ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
    (h_pair_forcing_controls_variance_deletion_terms : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let n₂ := finLift (centredD2 L β)
              let Z := normalizedVolume L β
              let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
              let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
              let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
              let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
              let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              rem₂ ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
              ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
                let N := markResidual L β θ
                let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
                let near := E (fun A C => ‖N A‖ₑ * Y A C)
                let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
                let remK := 4 * far + 2 * near + 2 * sq
                remK ≤ ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_attachment_row_marginal_and_loss_bounds :
        ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
            (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
              volumeBiased L β (attachmentRow L β f) = pair f) ∧
            ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
              attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
            let N := markResidual L β θ
            let prodK := fun A => conj (N A) * contactOperator L β N A
            let Q := volumeBiasedComplex L β (fun _ A => prodK A)
            let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
            let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
            Integrable (fun ω =>
              let A := cluster ω 0
              (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
            9 / 10 ≤ damping ∧
            3 * ‖Q‖ ≤ Avar β / 8 + C * lam ^ (1 + (1 / 40 : ℝ)) ∧
            timeDeriv L Avar β + Avar β / 2 ≤ C * lam ^ (1 + ca) := by
  obtain ⟨L₁, hdel⟩ :=
    h_fourier_mark_variance_deletion_inequality δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := h_final_fourier_envelopes_and_contraction
    1 1 one_pos one_pos 1 1 one_pos one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, -, _, -, _, -, _, -, L₃, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨τ₄, hτ₄, hτ₄'⟩ := h_centered_contact_contraction
    (1 / 576) 3 (by norm_num) (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₅, hτ₅, hτ₅'⟩ :=
    h_pair_forcing_controls_variance_deletion_terms Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (min τ₂ τ₄) τ₅, lt_min (lt_min hτ₂ hτ₄) hτ₅, ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hle2 : τe ≤ τ₂ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle4 : τe ≤ τ₄ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle5 : τe ≤ τ₅ := hle.trans (min_le_right _ _)
  obtain ⟨_, -, L₂, henv⟩ := hτ₂' τe hτe hle2 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₄, hcontr⟩ := hτ₄' τe hτe hle4 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, L₅, hpair⟩ := hτ₅' τe hτe hle5 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, -, hrows⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₆, hrow⟩ := hrows δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨n, hn, hsmall⟩ := Auxiliary265.exists_entryJ_small c₀ (1 / 1000) (by norm_num)
  refine ⟨36 * C + B, by positivity, max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) n), ?_⟩
  intro L hL T Hs β hβ hs hT d ca θ hθ N prodK Q Avar damping
  have H := Hs.1
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, hnL⟩ := hL
  have hL1 := hn.trans hnL
  obtain ⟨hb, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 H hβ hs hT
  have hd : 0 < d := (Auxiliary269.stopped_facts hL1 hβ hb).2.1
  have hd' : d ≤ 1 / 1000 := hlam.trans (hsmall L hnL)
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [Auxiliary269.one_le_entryS0 hL1, hs]
  -- The provisional budget holds from half the entry time.
  have hvar : markVariance L β θ ≤ ENNReal.ofReal d := by
    have h := (H.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hs' hT).2.2.2.1
    rw [Real.toNNReal_coe] at h
    exact (le_iSup (fun k => markVariance L β k) θ).trans ((le_add_left le_rfl).trans h)
  have hr := (henv L h₂ T Hs β hβ hs hT θ).2.2.2.1 hθ
  have hg : |gRate L β| ≤ 10 * d := by
    have h := ((hwin L h₃ T H).2.1 β hβ hs hT).2.1
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
  have ha : 9 / 10 ≤ damping := Auxiliary2977.ActiveFourierVarianceDampedInequality.damping_bound hδ hd' hg hr
  -- Taking the second set empty gives the required first attachment rate bound.
  have hsup := Auxiliary2977.ActiveFourierVarianceDampedInequality.residual_sup hL1 hβ (hr.trans (by linarith only [hδ]))
    (fun A hA => ((hrow L h₆ T H β hβ hs hT).2.2 A ∅ 1 hA (by simp) (.inl rfl)).1)
  have hf : markVariance L β θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
  have ho := Auxiliary2977.ActiveFourierVarianceDampedInequality.residual_orthogonal hβ ((sq_pos_of_pos hd).trans_le hθ) hf
  have hTN := hcontr L h₄ T Hs β hβ hs hT θ N
    (Auxiliary2977.ActiveFourierVarianceDampedInequality.residual_cov hL1 hβ) hsup ho hvar
  have hQ : 3 * ‖Q‖ ≤ Avar β / 8 + 36 * (C * d ^ (1 + (1 / 40 : ℝ))) := by
    simp only [Avar, Real.toNNReal_coe]
    exact Auxiliary2977.ActiveFourierVarianceDampedInequality.pairing_bound hβ (f := N) (g := contactOperator L β N)
      (R := C * d ^ (1 + (1 / 40 : ℝ))) (by positivity) hf hTN
  have hraw := hdel L h₁ T H β hβ hs hT θ
  have hR := (hpair L h₅ T Hs β hβ hs hT).2 θ hθ
  exact ⟨hraw.2.2.2.1, ha, Auxiliary2977.ActiveFourierVarianceDampedInequality.absorb hd (by linarith only [hd']) hC hB
    (A := Avar β) ENNReal.toReal_nonneg ha hQ hraw.2.2.2.2 hR⟩

end Z6
