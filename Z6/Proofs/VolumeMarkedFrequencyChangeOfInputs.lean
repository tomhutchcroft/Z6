module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Proofs.TripleContactPairMoments
import Z6.Assembly.PhiBounds

/-!
# Frequency change through a volume-marked vertex

eq:mixed-frequency-vertex
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2126.VolumeMarkedFrequencyChange

theorem conj_fourierMark (θ : UnitAddTorus (Fin 6)) (A : Set (Fin 6 → ℤ)) :
    conj (fourierMark θ A) = fourierMark (-θ) A := by
  unfold fourierMark
  rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2
  funext x
  rw [← mFourier_neg]
  simp [mFourier]

theorem vbc_const_mul (L : ℕ) (β : ℝ≥0) (c : ℂ)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) :
    volumeBiasedComplex L β (fun ω A => c * F ω A) = c * volumeBiasedComplex L β F := by
  unfold volumeBiasedComplex
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  ring

theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| := by
  have hs : 1 ≤ Real.sqrt y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hy
  have h1 : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    have := Real.sq_sqrt hx
    have := Real.sq_sqrt (zero_le_one.trans hy)
    nlinarith
  have h2 : 1 ≤ Real.sqrt x + Real.sqrt y := by
    have := Real.sqrt_nonneg x
    linarith
  calc |Real.sqrt x - Real.sqrt y| = |Real.sqrt x - Real.sqrt y| * 1 := (mul_one _).symm
    _ ≤ |Real.sqrt x - Real.sqrt y| * |Real.sqrt x + Real.sqrt y| := by
        gcongr
        rw [abs_of_nonneg (by linarith)]
        exact h2
    _ = |x - y| := by rw [← abs_mul, h1]

theorem core_real (Q : ℂ) (P E sx sy sx0 sy0 ε B : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hQ : ‖Q - (P : ℂ)‖ ≤ E) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hsx0 : sx0 ≤ B) (hsy0 : sy0 ≤ B) (hs0 : 0 ≤ sx0)
    (hx : |sx - sx0| ≤ ε) (hy : |sy - sy0| ≤ ε) :
    ‖Q * ((sx * sy : ℝ) : ℂ) - ((P * (sx0 * sy0) : ℝ) : ℂ)‖ ≤ E * (B + ε) ^ 2 + 2 * ε * (B + ε) := by
  have hsx' : sx ≤ B + ε := by
    have := (abs_le.mp hx).2; linarith
  have hsy' : sy ≤ B + ε := by
    have := (abs_le.mp hy).2; linarith
  have hB : 0 ≤ B := hs0.trans hsx0
  have e1 : Q * ((sx * sy : ℝ) : ℂ) - ((P * (sx0 * sy0) : ℝ) : ℂ) =
      (Q - (P : ℂ)) * ((sx * sy : ℝ) : ℂ) + ((P * (sx * sy - sx0 * sy0) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsx hsy)]
    calc ‖Q - (P : ℂ)‖ * (sx * sy) ≤ E * ((B + ε) * (B + ε)) := by
          gcongr
      _ = E * (B + ε) ^ 2 := by ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
    have h3 : |sx * sy - sx0 * sy0| ≤ 2 * ε * (B + ε) := by
      have : sx * sy - sx0 * sy0 = (sx - sx0) * sy + sx0 * (sy - sy0) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hsy, abs_of_nonneg hs0]
      have h4 : |sx - sx0| * sy ≤ ε * (B + ε) := by gcongr
      have h5 : sx0 * |sy - sy0| ≤ (B + ε) * ε := by
        gcongr
        linarith
      linarith
    calc P * |sx * sy - sx0 * sy0| ≤ 1 * (2 * ε * (B + ε)) := by gcongr
      _ = _ := one_mul _

theorem psi_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) =
      (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ := by
  have h : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)) :
      EuclideanSpace ℝ (Fin 6))‖ = |torusFreqNorm θ * corrLength L β| := by
    rw [EuclideanSpace.norm_eq]
    simp [Pi.single_apply]
    rw [Real.sqrt_sq_eq_abs, abs_mul]
  rw [profilePsi, h, sq_abs, one_div]

theorem freq_bound {φ r Ω ε : ℝ} (hφ : 0 < φ) (hΩ : 1 ≤ Ω) (hr : 0 ≤ r) (hrΩ : r ≤ 2 * Ω)
    (h : |φ⁻¹ - 1 - r ^ 2 / 12| ≤ ε) :
    |Real.sqrt φ⁻¹ - Real.sqrt (1 + r ^ 2 / 12)| ≤ ε ∧ Real.sqrt (1 + r ^ 2 / 12) ≤ 2 * Ω := by
  constructor
  · refine (abs_sqrt_sub_sqrt_le (inv_nonneg.mpr hφ.le) (by nlinarith [sq_nonneg r])).trans ?_
    convert h using 2
    ring
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg r]

theorem final_ident (xp xq ψk : ℝ) (hxp : 0 < xp) (hxq : 0 < xq) :
    ψk * Real.sqrt (xp⁻¹ * xq⁻¹) = (ψk * xp⁻¹ * xq⁻¹) * (Real.sqrt xp * Real.sqrt xq) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hxp.le), Real.sqrt_inv, Real.sqrt_inv]
  have h1 := Real.sq_sqrt hxp.le
  have h2 := Real.sq_sqrt hxq.le
  have h3 : 0 < Real.sqrt xp := Real.sqrt_pos.mpr hxp
  have h4 : 0 < Real.sqrt xq := Real.sqrt_pos.mpr hxq
  rw [← h1, ← h2]
  field_simp
  simp only [Real.sqrt_sq h3.le, Real.sqrt_sq h4.le]

theorem torusFreqNorm_nonneg' (θ : UnitAddTorus (Fin 6)) : 0 ≤ torusFreqNorm θ := by
  unfold torusFreqNorm
  positivity

theorem torusFreqNorm_neg' (θ : UnitAddTorus (Fin 6)) : torusFreqNorm (-θ) = torusFreqNorm θ := by
  unfold torusFreqNorm
  simp only [Pi.neg_apply, norm_neg]

theorem psi_mem (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    0 ≤ profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) ∧
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) ≤ 1 := by
  rw [psi_eq]
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (torusFreqNorm θ * corrLength L β)])⟩

theorem mul_le_one_aux {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

theorem final_bound {C₃ CU D Ω : ℝ} (hC₃ : 0 < C₃) (hCU : 0 < CU) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hΩ : 1 ≤ Ω) :
    C₃ * D * (2 * Ω + CU * D) ^ 2 + 2 * (CU * D) * (2 * Ω + CU * D) ≤
      (C₃ * (2 + CU) ^ 2 + 2 * CU * (2 + CU)) * Ω ^ 2 * D := by
  have hCD : CU * D ≤ CU * Ω := mul_le_mul_of_nonneg_left (hD1.trans hΩ) hCU.le
  have h1 : 2 * Ω + CU * D ≤ (2 + CU) * Ω := by linarith
  have h0 : 0 ≤ 2 * Ω + CU * D := by positivity
  have hΩ0 : 0 ≤ Ω := zero_le_one.trans hΩ
  have hΩ2 : Ω ≤ Ω ^ 2 := by nlinarith
  have h2 : C₃ * D * (2 * Ω + CU * D) ^ 2 ≤ C₃ * D * ((2 + CU) * Ω) ^ 2 := by gcongr
  have h3 : 2 * (CU * D) * (2 * Ω + CU * D) ≤ 2 * (CU * D) * ((2 + CU) * Ω ^ 2) := by
    gcongr
    calc 2 * Ω + CU * D ≤ (2 + CU) * Ω := h1
      _ ≤ (2 + CU) * Ω ^ 2 := by gcongr
  calc _ ≤ C₃ * D * ((2 + CU) * Ω) ^ 2 + 2 * (CU * D) * ((2 + CU) * Ω ^ 2) := add_le_add h2 h3
    _ = _ := by ring

end Auxiliary2126.VolumeMarkedFrequencyChange

open Auxiliary2126.VolumeMarkedFrequencyChange

set_option linter.unusedVariables false in
/-- Conditional on the three inputs. -/
theorem volume_marked_frequency_change_of_inputs
    (h_three_mark_product_profile : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let ψ := F22.psiAtFrequency L β
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ))
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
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
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    ∀ p k : UnitAddTorus (Fin 6),
    (∀ θ ∈ [p, k, p + k], torusFreqNorm θ * corrLength L β ≤ 2 * Ω) →
    let u := normalizedMark L β
    let F A := conj (u (p + k) A) * (normalizedVolume L β A : ℂ) * fourierMark k A * u p A
    Integrable (fun q => F q.1) (rootedLaw L β) ∧
    ‖clusterInner L β (u (p + k)) (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * u p A) -
      (ψ k * Real.sqrt (ψ p * ψ (p + k)) : ℝ)‖ ≤ C * Ω ^ 2 * d ^ (2 / 100000 : ℝ) := by
  obtain ⟨τ₃, hτ₃, H₃⟩ := h_three_mark_product_profile Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τU, hτU, HU⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₃ τU, lt_min hτ₃ hτU, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₃, hC₃, L₃, H₃'⟩ := H₃ τe hτe (hτe'.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨CU, hCU, LU, HU'⟩ := HU τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨C₃ * (2 + CU) ^ 2 + 2 * CU * (2 + CU), by positivity,
    max (max (max L₃ LU) ⌈c₀⁻¹⌉₊) 1, ?_⟩
  intro L hL T hstand β hβ hs hT
  have hL₃ : L₃ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hLU : LU ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have h3 := H₃' L hL₃ T hstand β hβ hs hT
  have hU := HU' L hLU T hstand β hβ hs hT
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc hstand.1 hβ hs hT
  intro d Ω ψ p k hwin u F
  have hΩ1 : 1 ≤ Ω := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  have hde : d ^ (2 / 100000 : ℝ) ≤ 1 := Real.rpow_le_one hd0.le hd1 (by norm_num)
  have hde0 : 0 ≤ d ^ (2 / 100000 : ℝ) := by positivity
  have hφpos : ∀ θ, 0 < phi L β θ := fun θ =>
    ((phi_bounds hL1 hβ θ).2.2.1).trans_le (phi_bounds hL1 hβ θ).2.2.2
  have hper : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        CU * d ^ (2 / 100000 : ℝ) := by
    intro θ hθ
    obtain ⟨-, -, h, -⟩ := hU θ hθ
    refine le_trans ?_ h
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hfb : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      |Real.sqrt (phi L β θ)⁻¹ - Real.sqrt (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)| ≤
          CU * d ^ (2 / 100000 : ℝ) ∧
        Real.sqrt (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12) ≤ 2 * Ω := fun θ hθ =>
    freq_bound (hφpos θ) hΩ1 (mul_nonneg (torusFreqNorm_nonneg' θ) (corrLength_nonneg L β)) hθ
      (hper θ hθ)
  have hwp : torusFreqNorm p * corrLength L β ≤ 2 * Ω := hwin p (by simp)
  have hwk : torusFreqNorm k * corrLength L β ≤ 2 * Ω := hwin k (by simp)
  have hwq : torusFreqNorm (p + k) * corrLength L β ≤ 2 * Ω := hwin (p + k) (by simp)
  let kk : Fin 3 → UnitAddTorus (Fin 6) := ![-(p + k), k, p]
  have hsum : ∑ i, kk i = 0 := by
    simp only [kk, Fin.sum_univ_three]
    simp
  have hwin3 : ∀ i, torusFreqNorm (kk i) * corrLength L β ≤ 2 * Ω := by
    intro i
    fin_cases i
    · show torusFreqNorm (-(p + k)) * corrLength L β ≤ 2 * Ω
      rw [torusFreqNorm_neg']
      exact hwq
    · exact hwk
    · exact hwp
  obtain ⟨hint, hQ⟩ := h3 kk hsum hwin3
  set sx : UnitAddTorus (Fin 6) → ℝ := fun θ => Real.sqrt (phi L β θ)⁻¹ with hsx
  set c : ℂ := ((sx (p + k) * sx p : ℝ) : ℂ) with hc
  have hF : ∀ A, F A = c * ((normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A) := by
    intro A
    have h1 : (Real.sqrt (phi L β (p + k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hφpos _)).ne'
    have h2 : (Real.sqrt (phi L β p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hφpos _)).ne'
    simp only [F, u, normalizedMark, map_div₀, Complex.conj_ofReal, conj_fourierMark, hc, hsx,
      Fin.prod_univ_three, kk, Real.sqrt_inv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_mul,
      Complex.ofReal_inv]
    field_simp
  have hCI : clusterInner L β (u (p + k))
      (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * u p A) =
      c * volumeBiasedComplex L β
        (fun _ A => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A) := by
    rw [← vbc_const_mul]
    unfold clusterInner
    congr 1
    funext _ A
    rw [← hF A]
    simp only [F]
    ring
  refine ⟨?_, ?_⟩
  · have := hint.const_mul c
    refine this.congr (Eventually.of_forall fun q => ?_)
    exact (hF q.1).symm
  rw [hCI]
  have hψ : ∀ θ, F22.psiAtFrequency L β θ = (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ :=
    fun θ => psi_eq L β θ
  set rp := torusFreqNorm p * corrLength L β
  set rk := torusFreqNorm k * corrLength L β
  set rq := torusFreqNorm (p + k) * corrLength L β
  have hprod : ∏ i, F22.psiAtFrequency L β (kk i) =
      (1 + rk ^ 2 / 12)⁻¹ * (1 + rp ^ 2 / 12)⁻¹ * (1 + rq ^ 2 / 12)⁻¹ := by
    simp only [Fin.prod_univ_three, kk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hψ,
      torusFreqNorm_neg']
    ring
  have hT : ψ k * Real.sqrt (ψ p * ψ (p + k)) =
      ((1 + rk ^ 2 / 12)⁻¹ * (1 + rp ^ 2 / 12)⁻¹ * (1 + rq ^ 2 / 12)⁻¹) *
        (Real.sqrt (1 + rq ^ 2 / 12) * Real.sqrt (1 + rp ^ 2 / 12)) := by
    have hp : ψ p = (1 + rp ^ 2 / 12)⁻¹ := psi_eq L β p
    have hq : ψ (p + k) = (1 + rq ^ 2 / 12)⁻¹ := psi_eq L β (p + k)
    have hk : ψ k = (1 + rk ^ 2 / 12)⁻¹ := psi_eq L β k
    have hxp : 0 < 1 + rp ^ 2 / 12 := by positivity
    have hxq : 0 < 1 + rq ^ 2 / 12 := by positivity
    rw [hp, hq, hk, final_ident _ _ _ hxp hxq]
    ring
  have hP := psi_mem L β
  have hP0 : 0 ≤ ∏ i, F22.psiAtFrequency L β (kk i) :=
    Finset.prod_nonneg fun i _ => (hP (kk i)).1
  have hP1 : ∏ i, F22.psiAtFrequency L β (kk i) ≤ 1 :=
    by
    rw [Fin.prod_univ_three]
    exact mul_le_one_aux (mul_nonneg (hP (kk 0)).1 (hP (kk 1)).1)
      (mul_le_one_aux (hP (kk 0)).1 (hP (kk 0)).2 (hP (kk 1)).1 (hP (kk 1)).2)
      (hP (kk 2)).1 (hP (kk 2)).2
  obtain ⟨hxp, hsp⟩ := hfb p hwp
  obtain ⟨hxq, hsq⟩ := hfb (p + k) hwq
  have hcore := core_real (volumeBiasedComplex L β
      (fun _ A => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A))
    (∏ i, F22.psiAtFrequency L β (kk i)) (C₃ * d ^ (2 / 100000 : ℝ)) (sx (p + k)) (sx p)
    (Real.sqrt (1 + rq ^ 2 / 12)) (Real.sqrt (1 + rp ^ 2 / 12)) (CU * d ^ (2 / 100000 : ℝ)) (2 * Ω)
    hP0 hP1 hQ (by positivity) (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsq hsp
    (Real.sqrt_nonneg _) hxq hxp
  have hfin := final_bound hC₃ hCU hde0 hde hΩ1
  rw [hT]
  rw [hprod] at hcore
  rw [hc, mul_comm]
  exact hcore.trans hfin

end Z6
