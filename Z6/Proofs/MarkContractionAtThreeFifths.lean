module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.EntryStanding
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Defs.Sec5
import Z6.Foundations.Brackets
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeSemigroupMeanAux

/-! # Mark contraction at three fifths (conditional form) -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2989
namespace MarkContractionAtThreeFifths

private theorem block_re_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) {ψ2 τ : ℝ}
    (herr : (Auxiliary265.nsq L β (fun K => markedBlock L β (fun _ _ _ _ => 1) (normalizedMark L β θ) K -
        (ψ2 : ℂ) * markProjection L β θ (normalizedMark L β θ) K)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal τ) (hτ : 0 ≤ τ) :
    (clusterInner L β (fourierMark θ)
      (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re ≤ phi L β θ * (ψ2 + τ) := by
  rw [Auxiliary265.markProjection_normalizedMark hβ θ hφ] at herr
  set u := normalizedMark L β θ with hu
  set B := markedBlock L β (fun _ _ _ _ => 1) with hB
  set Rv : Set (Fin 6 → ℤ) → ℂ := fun K => B u K - (ψ2 : ℂ) * u K with hRv
  have hs : 0 < Real.sqrt (phi L β θ) := Real.sqrt_pos.2 hφ
  have hXu : fourierMark θ = fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * u K := by
    funext K
    rw [hu, Auxiliary265.normalizedMark_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne']
    simp
  have hu1 : Auxiliary265.nsq L β u ≠ ⊤ := by
    rw [hu, Auxiliary265.nsq_normalizedMark hβ θ hφ]; exact ENNReal.one_ne_top
  have hRvfin : Auxiliary265.nsq L β Rv ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at herr
    exact absurd (top_le_iff.1 herr) ENNReal.ofReal_ne_top
  have hRvτ : ‖clusterInner L β u Rv‖ ≤ τ := by
    refine (Auxiliary265.norm_inner_le hβ hu1 hRvfin).trans ?_
    have h1 : (Auxiliary265.nsq L β u).toReal = 1 := by
      rw [hu, Auxiliary265.nsq_normalizedMark hβ θ hφ]; simp
    rw [h1, Real.one_rpow, one_mul, ENNReal.toReal_rpow]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    rwa [ENNReal.toReal_ofReal hτ] at this
  have hψu : Auxiliary265.nsq L β (fun K => (ψ2 : ℂ) * u K) ≠ ⊤ := by
    rw [Auxiliary265.nsq_const_mul hβ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hu1
  have hBu : B u = fun K => (ψ2 : ℂ) * u K + Rv K := by
    funext K; simp [hRv]
  have hip : clusterInner L β u (B u) = (ψ2 : ℂ) + clusterInner L β u Rv := by
    rw [hBu, Auxiliary265.inner_add_right hβ hu1 hψu hRvfin, Auxiliary265.inner_const_mul_right,
      show clusterInner L β u u = 1 from Auxiliary265.inner_normalizedMark_self hβ θ hφ, mul_one]
  have hmain : clusterInner L β (fourierMark θ) (B (fourierMark θ)) =
      ((phi L β θ : ℝ) : ℂ) * clusterInner L β u (B u) := by
    rw [hXu, show B (fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * u K) =
      fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * B u K from Auxiliary265.markedBlock_const_mul _ _ _,
      Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hφ.le]
  rw [hmain, Complex.re_ofReal_mul, hip]
  have hre : ((ψ2 : ℂ) + clusterInner L β u Rv).re ≤ ψ2 + τ := by
    rw [Complex.add_re, Complex.ofReal_re]
    have := (Complex.re_le_norm (clusterInner L β u Rv))
    linarith
  exact mul_le_mul_of_nonneg_left hre hφ.le

/-- Energy of `T X_k` against the marked block, from self-adjointness and the boundary form. -/
private theorem energy_le_block_add {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hsa₀ : volumeBiased L β (fun K => (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2) < ⊤ →
      volumeBiasedComplex L β (fun _ K => conj (fourierMark θ K) *
        contactOperator L β (contactOperator L β (fourierMark θ)) K) =
      volumeBiasedComplex L β (fun _ K => conj (contactOperator L β (fourierMark θ) K) *
        contactOperator L β (fourierMark θ) K))
    (hI : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        (conj (fourierMark θ (cluster ω 0)) *
          (contactOperator L β (contactOperator L β (fourierMark θ)) (cluster ω 0) -
            markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ) (cluster ω 0))))
      (percolationMeasure L β))
    {ε : ℝ} (hε : ‖clusterInner L β (fourierMark θ) (fun A =>
        contactOperator L β (contactOperator L β (fourierMark θ)) A -
          markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ) A)‖ ≤ ε) :
    Auxiliary265.nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤ ∧
    (Auxiliary265.nsq L β (contactOperator L β (fourierMark θ))).toReal ≤
      (clusterInner L β (fourierMark θ)
        (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re + ε := by
  set f := fourierMark θ with hfdef
  set 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f with h𝓑
  have hG := Auxiliary243.flowG_pos hL hβ
  have hfb : ∀ B, ‖f B‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hb1 : ∀ K, ‖contactOperator L β f K‖ ≤ 1 * (flowG L β)⁻¹ :=
    Auxiliary417.contactOperator_bound' hL hβ f hfb
  have hb2 : ∀ K, ‖contactOperator L β (contactOperator L β f) K‖ ≤
      1 * (flowG L β)⁻¹ * (flowG L β)⁻¹ :=
    Auxiliary417.contactOperator_bound' hL hβ _ hb1
  have hcov1 : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), contactOperator L β f ((· + x) '' A) =
      mFourier x θ * contactOperator L β f A := fun x A =>
    Auxiliary417.contactOperator_fourierMark_cov hL hβ θ x A
  have hen : volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    have h1 : volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2) ≤
        ENNReal.ofReal ((flowG L β)⁻¹) ^ 2 * 1 := by
      rw [← Auxiliary265.volumeBiased_one hβ, ← volumeBiased_const_mul hβ]
      refine Auxiliary265.volumeBiased_mono' fun K => ?_
      have := Auxiliary417.nnnorm_le_ofReal (by simpa using hb1 K)
      exact (pow_le_pow_left' this 2).trans_eq (mul_one _).symm
    exact h1.trans_lt (by simp [ENNReal.ofReal_lt_top])
  have hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ :=
    (Auxiliary265.nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top
  have hsa := hsa₀ hen
  have hE : (Auxiliary265.nsq L β (contactOperator L β f)).toReal =
      (clusterInner L β f (fun K => contactOperator L β (contactOperator L β f) K)).re := by
    have e1 : volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) *
        contactOperator L β f K) =
        ((volumeBiasedReal L β (fun K => ‖contactOperator L β f K‖ ^ 2) : ℝ) : ℂ) := by
      rw [← volumeBiasedComplex_ofReal]
      congr 1
      funext _ K
      rw [Complex.conj_mul']
      push_cast
      rfl
    have e2 := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖contactOperator L β f K‖ ^ 2)
      (fun K => by positivity)
    have e3 : (volumeBiased L β fun K => ENNReal.ofReal (‖contactOperator L β f K‖ ^ 2)) =
        Auxiliary265.nsq L β (contactOperator L β f) := by
      refine congrArg (volumeBiased L β) (funext fun K => ?_)
      rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm]
    rw [e3] at e2
    show (Auxiliary265.nsq L β (contactOperator L β f)).toReal = (volumeBiasedComplex L β _).re
    rw [hsa, e1, Complex.ofReal_re, e2]
  have hmeas : AEStronglyMeasurable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) :=
    Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => (((K.encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f K) * contactOperator L β (contactOperator L β f) K)))
  have hT2int : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) := by
    refine Integrable.mono' ((Auxiliary49.integrable_root_card hβ).mul_const
      (1 * (flowG L β)⁻¹ * (flowG L β)⁻¹)) hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ‖f (cluster ω 0)‖ * ‖contactOperator L β (contactOperator L β f) (cluster ω 0)‖
        ≤ 1 * (1 * (flowG L β)⁻¹ * (flowG L β)⁻¹) := by
          gcongr
          · exact hfb _
          · exact hb2 _
      _ = 1 * (flowG L β)⁻¹ * (flowG L β)⁻¹ := by ring
  have hprod : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * 𝓑 (cluster ω 0))) (percolationMeasure L β) := by
    refine (hT2int.sub hI).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsplit : clusterInner L β f (fun K => contactOperator L β (contactOperator L β f) K) =
      clusterInner L β f 𝓑 + clusterInner L β f
        (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A) := by
    unfold clusterInner volumeBiasedComplex
    rw [← add_div, ← integral_add hprod hI]
    congr 2
    funext ω
    ring
  refine ⟨hen.ne, ?_⟩
  rw [hE, hsplit, Complex.add_re]
  have := (Complex.re_le_norm (clusterInner L β f
    (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)))
  linarith

private theorem psi_sq_le {x τ : ℝ} (hτ : 0 < τ) (hx : 6 / τ ≤ x) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) x)) ^ 2 ≤ τ ^ 2 / 3 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hn : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ = x := by
    exact (PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) (0 : Fin 6) x).trans
      (Real.norm_of_nonneg hx0.le)
  unfold profilePsi
  rw [hn]
  have hxτ : 6 ≤ x * τ := by
    have := mul_le_mul_of_nonneg_right hx hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  have h12 : 36 ≤ x ^ 2 * τ ^ 2 := by nlinarith
  have hpos : 0 < 1 + x ^ 2 / 12 := by positivity
  have h1 : 1 / (1 + x ^ 2 / 12) ≤ τ ^ 2 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  have h2 : 1 / (1 + x ^ 2 / 12) ≤ 1 := by
    rw [div_le_one hpos]; nlinarith
  have h3 : 0 ≤ 1 / (1 + x ^ 2 / 12) := by positivity
  nlinarith

end MarkContractionAtThreeFifths
end Auxiliary2989

/-- Conditional form of `mark_contraction_at_three_fifths`: each input is a leading hypothesis. -/
theorem mark_contraction_at_three_fifths_alt_of_inputs
    (h_contact_operator_boundary_form : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
      (_hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    (volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β) ∧
    boundaryMass L β =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (h_common_boundary_mass_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        boundaryMass L β ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (3 / 5 : ℝ)))
    (h_stopped_attachment_operator_approximation : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₁ : ℕ, ∀ τ > (0 : ℝ), ∃ L₀ ≥ L₁, ∀ L : ℕ,
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    (L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
    |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ) ∧
    (L₁ ≤ L → (∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst) → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
      |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2)) ∧
    (L₁ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
    (∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4)))
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (((A.encard : ℝ≥0∞).toReal : ℂ) *
                ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                ((mergeRate L A B).toReal : ℂ)) *
              (conj (f A) * g B)))
    (_h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)),
    volumeBiasedReal L β (fun A =>
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
      phi L β θ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ R > (0 : ℝ), ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τ Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      R ≤ torusFreqNorm θ * corrLength L β → a * flowLambda L β ^ (3 / 5 : ℝ) ≤ phi L β θ →
          ‖markRayleigh L β θ‖ ≤ τ := by
  obtain ⟨τe₀, hτe₀, hop⟩ := h_stopped_attachment_operator_approximation Cb CopAbs δ M c₀ K K' hδ hc₀
    hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨C₁, L₁, hmass⟩ := h_common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₀1
  refine ⟨τe₀, hτe₀, fun τ hτ hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨C, hC, Lop, hopτ⟩ := hop τ hτ hτle Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  have hτ3 : 0 < τ ^ 2 / 3 := by positivity
  obtain ⟨L₂, hL₂, hopL⟩ := hopτ (τ ^ 2 / 3) hτ3
  have hC₁' : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max (max Re 1) (6 / τ), lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)),
    max (max ae 1) (3 * max C₁ 0 / τ ^ 2 + 1),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)),
    max (max L₁ L₂) 1, fun L hL T hstand β hβ hs0 hsT θ hR ha => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLL₁ : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLL₂ : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hlam : 0 ≤ flowLambda L β ^ (3 / 5 : ℝ) :=
    Real.rpow_nonneg (Auxiliary274.flowLambda_nonneg L β
      (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal]))) _
  have hRe : Re ≤ max (max Re 1) (6 / τ) := (le_max_left _ _).trans (le_max_left _ _)
  have hae : ae ≤ max (max ae 1) (3 * max C₁ 0 / τ ^ 2 + 1) := (le_max_left _ _).trans (le_max_left _ _)
  rcases le_or_gt (flowTime L β) (entryS0 L) with hle | hgt
  · have hth := hstand.2.2.2.2.2.1
    have hs32 : entryS0 L / 32 ≤ flowTime L β := by
      have : 0 ≤ entryS0 L := by unfold entryS0; positivity
      linarith
    exact hth.2.2.2 β hβ hs32 hle θ (hRe.trans hR)
      (le_trans (mul_le_mul_of_nonneg_right hae hlam) ha)
  · have hs1 : entryS0 L ≤ flowTime L β := hgt.le
    have hmassL := hmass L (hLL₁) T hstand.1 β hβ hs1 hsT
    obtain ⟨-, -, -, herrAll⟩ := (hopL L).1 hLL₂ T hstand β hβ hs1 hsT
    have hfb : ∀ B, ‖fourierMark θ B‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
    have hcov := Auxiliary417.isCov_all θ
    have hf2 : volumeBiased L β (fun K => (‖fourierMark θ K‖₊ : ℝ≥0∞) ^ 2) < ⊤ :=
      (Auxiliary265.nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top
    obtain ⟨-, -, -, hd, hi, he, hm⟩ :=
      h_contact_operator_boundary_form L hL1 β hβ θ (fourierMark θ) hcov hf2
    beta_reduce at hd hi he hm
    rw [Auxiliary257.block_eq L β θ (fourierMark θ) hcov] at hd he
    have hmass_ne : boundaryMass L β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmassL
    have hε : ‖clusterInner L β (fourierMark θ) (fun A =>
        contactOperator L β (contactOperator L β (fourierMark θ)) A -
          markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ) A)‖ ≤ (boundaryMass L β).toReal := by
      refine le_trans (le_of_eq (congrArg norm he)) ?_
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
      refine ENNReal.toReal_mono hmass_ne ?_
      rw [hm]
      refine lintegral_mono fun q => ?_
      have hw : 0 ≤ 1 - Real.exp (-((β : ℝ) *
          (mergeRate L (q.1 : Set (Fin 6 → ℤ)) (q.2.1 ∩ q.2.2)).toReal)) := by
        have : Real.exp (-((β : ℝ) * (mergeRate L (q.1 : Set (Fin 6 → ℤ))
            (q.2.1 ∩ q.2.2)).toReal)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg β.coe_nonneg ENNReal.toReal_nonneg))
        linarith
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, RCLike.norm_conj]
      have h12 : ‖fourierMark θ q.2.1‖ * ‖fourierMark θ q.2.2‖ ≤ 1 :=
        (mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact mul_le_of_le_one_left hw h12
    have hsa₀ : volumeBiased L β (fun K => (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2) <
        ⊤ → volumeBiasedComplex L β (fun _ K => conj (fourierMark θ K) *
          contactOperator L β (contactOperator L β (fourierMark θ)) K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β (fourierMark θ) K) *
          contactOperator L β (fourierMark θ) K) := fun hen =>
      (h_contactOperator_self_adjoint L hL1 β hβ θ (fourierMark θ) (contactOperator L β (fourierMark θ))
        hcov (Auxiliary417.contactOperator_fourierMark_cov hL1 hβ θ) hf2 hen).1
    obtain ⟨hTfin, hE⟩ := Auxiliary2989.MarkContractionAtThreeFifths.energy_le_block_add hL1 hβ θ hsa₀ hd hε
    have hrs := Auxiliary265.rayleigh_sq_mul_le hβ θ hTfin
    obtain ⟨hn0, hφ0⟩ := Auxiliary265.nsq_fourierMark hβ θ
    rcases hφ0.eq_or_lt with h0 | hφpos
    · have hr0 : markRayleigh L β θ = 0 := by
        unfold markRayleigh
        rw [← h0]
        simp
      rw [hr0, norm_zero]
      exact hτ.le
    · have hu := Auxiliary265.normalizedMark_mem hβ θ hφpos
      have hsize : ((volumeBiased L β fun A => ‖normalizedMark L β θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ≤ 1 := by
        have := Auxiliary265.nsq_normalizedMark hβ θ hφpos
        change (Auxiliary265.nsq L β (normalizedMark L β θ)) ^ (1 / 2 : ℝ) ≤ 1
        rw [this]; simp
      have hherr : (Auxiliary265.nsq L β (fun K =>
          markedBlock L β (fun _ _ _ _ => 1) (normalizedMark L β θ) K -
          ((profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
            (torusFreqNorm θ * corrLength L β))) ^ 2 : ℝ) : ℂ) *
            markProjection L β θ (normalizedMark L β θ) K)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (τ ^ 2 / 3) := by
        refine le_trans ?_ (herrAll θ)
        refine le_trans ?_ (le_iSup_of_le ⟨normalizedMark L β θ, hu⟩ (le_iSup_of_le hsize le_rfl))
        refine le_of_eq ?_
        unfold Auxiliary265.nsq
        congr 2
      have hblock := Auxiliary2989.MarkContractionAtThreeFifths.block_re_le hβ θ hφpos hherr hτ3.le
      have hψ := Auxiliary2989.MarkContractionAtThreeFifths.psi_sq_le hτ ((le_max_right _ _).trans hR)
      have hεle : (boundaryMass L β).toReal ≤ max C₁ 0 * flowLambda L β ^ (3 / 5 : ℝ) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmassL
        rw [ENNReal.toReal_ofReal'] at h1
        refine h1.trans (max_le ?_ (mul_nonneg hC₁' hlam))
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlam
      have h3a : 3 * max C₁ 0 / τ ^ 2 ≤ max (max ae 1) (3 * max C₁ 0 / τ ^ 2 + 1) :=
        (by linarith : 3 * max C₁ 0 / τ ^ 2 ≤ 3 * max C₁ 0 / τ ^ 2 + 1).trans (le_max_right _ _)
      have haC : 3 * max C₁ 0 ≤ max (max ae 1) (3 * max C₁ 0 / τ ^ 2 + 1) * τ ^ 2 :=
        (div_le_iff₀ (by positivity)).1 h3a
      have h3ε : 3 * (boundaryMass L β).toReal ≤ τ ^ 2 * phi L β θ := by
        have h1 : 3 * (boundaryMass L β).toReal ≤ 3 * (max C₁ 0 * flowLambda L β ^ (3 / 5 : ℝ)) := by
          linarith
        have h2 := mul_le_mul_of_nonneg_right haC hlam
        have h5 := mul_le_mul_of_nonneg_left ha (sq_nonneg τ)
        nlinarith
      have hpsi := mul_le_mul_of_nonneg_left hψ hφpos.le
      have hmain : ‖markRayleigh L β θ‖ ^ 2 * phi L β θ ≤ τ ^ 2 * phi L β θ := by
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) hτ.le).1 (le_of_mul_le_mul_right hmain hφpos)

end Z6
