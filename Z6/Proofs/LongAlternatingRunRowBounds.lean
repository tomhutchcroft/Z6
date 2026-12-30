module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import all Z6.Proofs.LongAlternatingRunRowBoundsAux
import all Z6.Proofs.LongAlternatingRunRowBoundsAux2
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Foundations.FourierMarkNorm

/-!
# Long alternating run row bounds

The attachment variance controls the constant direction at zero frequency. The wide-ball operator
profile at zero frequency bounds the block away from the constants, and the operator norm at any
frequency is dominated by the one at zero frequency.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2974
namespace LongAlternatingRunRowBounds
open Auxiliary1208 (Shape Site prob Mark)
open Auxiliary386 (PosSub block)

variable {L : ℕ} {β : ℝ≥0}

private theorem contact_one (hL : 1 ≤ L) (b : PosSub L) (A : Shape) :
    contactOperator L b (fun _ => 1) A.1 = (attachRate L b 1 A.1 : ℂ) := by
  rw [← Auxiliary75.contact_zero hL b.property.2 A.1, contactOperator, contactOperator, finLift_coe,
    finLift_coe]
  congr 2
  funext ω
  apply tsum_congr
  intro B
  by_cases hb : B.1.Finite
  · have hn : B.1.Nonempty := by
      obtain ⟨x, _, hx⟩ := B.2
      exact ⟨x, hx ▸ mem_cluster_self _ _⟩
    simp [Auxiliary75.mark_zero B.1 hb hn]
  · simp [Set.Infinite.encard_eq hb]

private noncomputable def fluct (L : ℕ) (β : ℝ≥0) : Mark :=
  fun A => contactOperator L β (fun _ => 1) A - 1

private noncomputable def excess (L : ℕ) (β : ℝ≥0) (C : Shape) :=
  ‖fluct L β C.1‖ₑ + ‖contactOperator L β (fluct L β) C.1‖ₑ

private theorem fluct_cov (hL : 1 ≤ L) (b : PosSub L) : IsCovariant 0 (fluct L b) := by
  have hc := Auxiliary140.contact_covariant hL b.property.2 _ cov_one
    ((sq_one b).trans_lt ENNReal.one_lt_top)
  intro A hA z
  simp only [fluct, hc A hA z, fourier_at_zero, one_mul]

private theorem fluct_sq (hL : 1 ≤ L) (b : PosSub L) :
    Auxiliary1208.sq L b (fluct L b) = eta1 L b := by
  have hβ := b.property.2
  rw [Auxiliary1208.sq_sum hβ, eta1, (marked_attachment_means hL hβ).2.2, Auxiliary1208.volume_sum hβ]
  refine tsum_congr fun C => ?_
  rw [fluct, contact_one hL b C, finLift_coe, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

private theorem sum_sq_le (a b : ℝ≥0∞) :
    (a+b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add ha hb, ENNReal.toReal_add (by finiteness)
    (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  nlinarith [sq_nonneg (a.toReal - b.toReal)]

private theorem scaled {d c G : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ G) (hg' : G ≤ 1) :
    G⁻¹ * (2 * d + 2 * (G⁻¹ ^ 2 * d)) ≤ 4 / c ^ 3 := by
  have hg0 := lt_of_lt_of_le (by positivity) hg
  have h : d ≤ (d ^ (0.287 : ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast hd.le]
    exact (Real.rpow_one d).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num))
  have h₁ := pow_le_pow_left₀ (by positivity) hg 3
  rw [mul_pow] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^3)).trans h₁
  have h₃ : G ^ 2 * (c^3 * d) ≤ G ^ 3 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg0.le hg')).trans h₂
  field_simp
  nlinarith only [h₂, h₃]

-- The two parts of the row fluctuation are controlled by the attachment variance.
private theorem excess_sq (hL : 1 ≤ L) (b : PosSub L) {d : ℝ}
    (hd : 0 ≤ d) (heta : eta1 L b ≤ ENNReal.ofReal d) :
    (∑' S, prob L b S * excess L b S ^ 2) ≤
      ENNReal.ofReal (2 * d + 2 * ((flowG L b)⁻¹ ^ 2 * d)) := by
  have hg := (flowG_flowV_bounds hL b.property.2).1
  have h₁ := (fluct_sq hL b).le.trans heta
  have h₂ := (Auxiliary140.contact_sq_le hL b.property.2 _ (fluct_cov hL b)
    (h₁.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right h₁ _)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  refine le_trans ?_ (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _))
  rw [Auxiliary1208.sq_sum b.property.2, Auxiliary1208.volume_sum b.property.2, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun S => ?_
  rw [mul_left_comm 2 (prob ..), mul_left_comm 2 (prob ..), ← mul_add]
  exact mul_le_mul_right (sum_sq_le ..) _

private theorem excess_control (hL : 1 ≤ L) (b : PosSub L) {d c : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L b) (heta : eta1 L b ≤ ENNReal.ofReal d) :
    let err := ∑' S, prob L b S * excess L b S ^ 2
    err ≤ ENNReal.ofReal (4 / c ^ 3) ∧
      ENNReal.ofReal (flowG L b)⁻¹ * err ≤ ENNReal.ofReal (4 / c ^ 3) := by
  intro err
  obtain ⟨hG, hG', -⟩ := flowG_flowV_bounds hL b.property.2
  have hu := excess_sq hL b hd.le heta
  have hv : ENNReal.ofReal (flowG L b)⁻¹ * err ≤ ENNReal.ofReal (4 / c ^ 3) := by
    refine (mul_le_mul_right hu _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (scaled hd hd' hc hg hG')
  refine ⟨(le_mul_of_one_le_left' ?_).trans hv, hv⟩
  exact ENNReal.one_le_ofReal.mpr (one_le_inv₀ hG |>.mpr hG')

private theorem contact_comp_one (hL : 1 ≤ L) (b : PosSub L) (heta : eta1 L b < ⊤) :
    contactOperator L b (contactOperator L b (fun _ => 1)) =
      fun A => (1 + fluct L b A) + contactOperator L b (fluct L b) A := by
  have ha := Auxiliary140.contact_add hL b.property.2 _ _ cov_one (fluct_cov hL b)
    ((sq_one b).trans_lt ENNReal.one_lt_top) ((fluct_sq hL b).trans_lt heta)
  simp only [fluct, add_sub_cancel] at ha ⊢
  exact ha

private theorem mass_bound (hL : 1 ≤ L) (b : PosSub L) (C : Shape)
    (heta : eta1 L b < ⊤)
    (hr : ∃ R : Shape → ℂ, Summable R ∧ (∀ A, (R A).im = 0 ∧ 0 ≤ (R A).re) ∧
      block L b (fun _ => 1) C.1 =
      contactOperator L b (contactOperator L b (fun _ => 1)) C.1 - ∑' A, R A) :
    (∑' S, prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ) ≤ 1 + excess L b C := by
  obtain ⟨R, hs, hp, he⟩ := hr
  have hR : 0 ≤ (∑' A, R A).re := by rw [Complex.re_tsum hs]; exact tsum_nonneg fun A => (hp A).2
  have h : ‖block L b (fun _ => 1) C.1‖ ≤
      ‖contactOperator L b (contactOperator L b (fun _ => 1)) C.1‖ := by
    have hnn := block_nonneg hL b C
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, ← eq_sub_iff_add_eq.mp he, Complex.normSq_add]
    have hi : (∑' A, R A).im = 0 := by
      rw [Complex.im_tsum hs]
      simp only [fun A => (hp A).1, tsum_zero]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hi, neg_zero, mul_zero,
      sub_zero]
    nlinarith [Complex.normSq_nonneg (∑' A, R A), mul_nonneg hnn hR]
  rw [← column_mass hL, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [contact_comp_one hL b heta, ofReal_norm, excess, ← add_assoc]
  exact (eNorm_add_le ..).trans (add_le_add
    ((eNorm_add_le ..).trans_eq (by rw [eNorm_one])) le_rfl)

private noncomputable def pointConst (c : ℝ) : ℝ :=
  (2 + 4/c^3)^47 * Real.sqrt (2 * (1 + (2 + 4/c^3)))

private noncomputable def energyConst (c : ℝ) : ℝ :=
  ((2 + 4/c^3)^47)^2 * (2 * (1 + 4/c^3))

private theorem uniform_row (hL : 1 ≤ L) (b : PosSub L) {d c : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L b) (heta : eta1 L b ≤ ENNReal.ofReal d)
    (hk : ∀ A C, (Auxiliary77.kernel L b 0 A C).im = 0 ∧ 0 ≤ (Auxiliary77.kernel L b 0 A C).re ∧
      (Auxiliary77.kernel L b 0 A C).re ≤ (flowG L b)⁻¹ *
        min (attachRate L b 1 A.1) (attachRate L b 1 C.1))
    (hr : ∀ C : Shape, ∃ R : Shape → ℂ, Summable R ∧
      (∀ A, (R A).im = 0 ∧ 0 ≤ (R A).re) ∧
      block L b (fun _ => 1) C.1 =
      contactOperator L b (contactOperator L b (fun _ => 1)) C.1 - ∑' A, R A) :
    energy L b 47 ≤ ENNReal.ofReal (energyConst c / flowG L b) ∧
    ∀ A, row L b 0 47 A ≤ ENNReal.ofReal (pointConst c / flowG L b) := by
  obtain ⟨he, he'⟩ := excess_control hL b hd hd' hc hg heta
  have hG := (flowG_flowV_bounds hL b.property.2).1
  have hmass := fun C => mass_bound hL b C (heta.trans_lt ENNReal.ofReal_lt_top) (hr C)
  suffices hu : ∀ S C, ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤
      ENNReal.ofReal (flowG L b)⁻¹ * (1 + excess L b C) from
    ⟨energy_excess b (by positivity) hG hu hmass he he' 47,
      pointwise_excess b (by positivity) hu hmass he he' 47⟩
  intro S C
  have ht : ‖Auxiliary77.kernel L b 0 S C‖ = (Auxiliary77.kernel L b 0 S C).re :=
    congrArg Complex.re (kernel_dom b 0 S C).2
  rw [← ofReal_norm, ht]
  refine (ENNReal.ofReal_le_ofReal ((hk S C).2.2.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  have h : ENNReal.ofReal (attachRate L b 1 C.1) ≤
      ‖contactOperator L b (fun _ => 1) C.1‖ₑ := by
    rw [contact_one hL b C, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine h.trans ?_
  conv_lhs => rw [show contactOperator L b (fun _ => 1) C.1 = 1 + fluct L b C.1 by
    rw [fluct, add_sub_cancel]]
  exact (eNorm_add_le ..).trans (by rw [eNorm_one]; exact add_le_add le_rfl (le_add_right le_rfl))

private theorem eta_on_history {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
    eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
  have hhalf : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (by unfold entryS0; positivity)).trans hs
  have h := (H.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hhalf ht).2.2.2.1
  rw [Real.toNNReal_coe] at h
  exact le_trans (le_add_right (le_add_right le_rfl)) h

set_option linter.unusedVariables false
variable
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    (h_positive_two_contact_kernel_and_boundary : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C)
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
    (h_unmarked_run_frequency_integral : ∀ (q : ℕ) (hq : 352 ≤ q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
          (sq (B v.val)) ^ (1 / 2 : ℝ)
        let lam := flowLambda L β
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ lam ^ (-1 / 128 : ℝ)}
        let ν := nuMeasure L β
        let h := fun θ => op θ ^ q
        (∫⁻ θ in ball, h θ ∂ν) ≤ ENNReal.ofReal (C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128))) ∧
        (∫⁻ θ in ballᶜ, h θ ∂ν) ≤ ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288)) ∧
        C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ C' ∧
        (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C')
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
set_option linter.unusedVariables true
set_option linter.unusedSectionVars false

include h_stopped_scale_window in
private theorem scale_input
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β := by
  obtain ⟨c, hc, _, _, _, _, _, _, L₀, h⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  refine ⟨c, hc, L₀, ?_⟩
  intro L hL T H β hβ hs ht
  have hhalf : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (by unfold entryS0; positivity)).trans hs
  exact ((h L hL T H).2.2 β hβ hhalf ht).2.2.2.1

/-- The cycle profiles at order zero follow from those at any order. -/
private theorem cycle_profiles_zero {Klook : ℝ} {m : ℕ} {C Cmark : ℝ} {Cform : ℕ → ℝ} {L : ℕ}
    (h : EntryCycleProfiles Klook m C Cmark Cform L) : EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro β hβ h1 h2
  obtain ⟨a, b, c, d, e, g, i, f⟩ := h β hβ h1 h2
  exact ⟨a, b, c, d, e, g, i, fun k hk => f k (hk.trans (Nat.zero_le _))⟩

set_option linter.unusedVariables false in
private theorem core
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (S : ℕ → ℝ → Prop)
    (hS : ∀ L T, S L T → EntryHistory L δ M c₀ K K' T) (hc₀ : 0 < c₀)
    (hkern :
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        energy L β 0 ≤ ENNReal.ofReal (C₀ / flowG L β) ∧
        (∀ A C, (Auxiliary77.kernel L β 0 A C).im = 0 ∧ 0 ≤ (Auxiliary77.kernel L β 0 A C).re ∧
          (Auxiliary77.kernel L β 0 A C).re ≤ (flowG L β)⁻¹ *
            min (attachRate L β 1 A.1) (attachRate L β 1 C.1)) ∧
        (∀ C : Shape, ∃ R : Shape → ℂ, Summable R ∧
          (∀ A, (R A).im = 0 ∧ 0 ≤ (R A).re) ∧
          block L β (fun _ => 1) C.1 =
            contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - ∑' A, R A) ∧
        (∀ C, (residualMass L β C).im = 0 ∧ 0 ≤ (residualMass L β C).re) ∧
        (∑' C, prob L β C * ‖residualMass L β C‖ₑ) ≤
          ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)))
    (hscale : ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hint : ∃ D > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → (∫⁻ θ, op L β θ ^ 352 ∂nuMeasure L β) ≤ ENNReal.ofReal D)
    (herr : ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → F22.operatorProfileError L β 0 ≤
          ENNReal.ofReal (a * max (flowLambda L β ^ (1/288 : ℝ)) (flowG L β ^ (1/94 : ℝ)))) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n → ∃ Cn > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (j : ℕ) => (append θ)^[j] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ j A C, Summable (productTerm θ (power θ j) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C' := by
  obtain ⟨C₀, hC₀, Lk, hk⟩ := hkern
  obtain ⟨c, hc, Ls, hscale'⟩ := hscale
  obtain ⟨D, hD, Ld, hdi⟩ := hint
  obtain ⟨a, ha, Lw, hw⟩ := herr
  obtain ⟨Lj, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := 1) one_pos
  let C := max (pointConst c) ((4 * (1 + a) ^ 2) ^ 47 * (1 + max (C₀ / c) C₀))
  have hC : 0 < C := lt_of_lt_of_le (by unfold pointConst; positivity) (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro n hn
  refine ⟨(1 + a) ^ (n - 96 - 352) * D, by positivity,
    max 1 (max Lk (max Ls (max Lj (max Ld Lw)))), ?_⟩
  intro L hL T H β hβ hs ht
  simp only [max_le_iff] at hL
  obtain ⟨hl, hlk, hls, hlj, hld, hlw⟩ := hL
  have H' := hS L T H
  obtain ⟨hhalf, hdl⟩ := Auxiliary269.lambda_le_of_stopped hl H' hβ hs ht
  obtain ⟨-, hd₀, -⟩ := Auxiliary269.stopped_facts hl hβ hhalf
  have hd₁ := hdl.trans (hsmall L hlj hl)
  let b : PosSub L := ⟨β, by exact_mod_cast (show 0 < (β : ℝ) by linarith), hβ⟩
  obtain ⟨hhs, hb, hr, -, -⟩ := hk L hlk T H β hβ hs ht
  have hG := hscale' L hls T H' β hβ hs ht
  have he := eta_on_history H' hβ hs ht
  obtain ⟨-, hp⟩ := uniform_row hl b hd₀ hd₁ hc hG he hb hr
  have hblock : (fun θ A C => ∑' z, term L β θ A C z) = Auxiliary77.kernel L β :=
    funext fun θ => funext fun A => funext fun C => term_eq ..
  intro Sh p G χ normBlock τ B
  have hB : B = Auxiliary77.kernel L β := hblock
  rw [hB]
  obtain ⟨hGpos, hGone, -⟩ := flowG_flowV_bounds hl hβ
  have herr' := hw L hlw T H β hβ hs ht
  have hu : ∀ A, row L β 0 47 A ≤ ENNReal.ofReal (C / flowG L β) := fun A =>
    (hp A).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left ..) hGpos.le))
  have hmax : max (flowLambda L β ^ (1/288 : ℝ)) (flowG L β ^ (1/94 : ℝ)) ≤ 1 :=
    max_le (Real.rpow_le_one hd₀.le hd₁ (by norm_num)) (Real.rpow_le_one hGpos.le hGone (by norm_num))
  have herr1 : F22.operatorProfileError L β 0 ≤ ENNReal.ofReal a :=
    herr'.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha.le hmax))
  have hint' := integral_of_352 hl b ha.le herr1 (n - 96) (by omega) (hdi L hld T H β hβ hs ht)
  refine ⟨term_sum hβ, run_sum hl b, ?_, ?_, integral_bound hl b n hn hint'⟩
  · exact (mean_row_bound hl b ha hd₀ hd₁ hc hC₀ hG hGone herr' hhs).trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..))
  · intro A
    exact (hu A).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC.le
      (pow_pos hGpos 2) (pow_le_of_le_one hGpos.le hGone (by decide : (2 : ℕ) ≠ 0))))

include h_wide_ball_operator_profile in
private theorem err_input (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (Cb CopAbs Klook Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (S : ℕ → ℝ → Prop)
    (hS : ∀ L T, S L T → EntryHistory L δ M c₀ K K' T ∧
      EntryOperatorProfiles Cb CopAbs Klook Cop L ∧ EntryCycleProfiles Klook 0 Cprofile Cmark Cform L) :
    ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → F22.operatorProfileError L β 0 ≤
          ENNReal.ofReal (a * max (flowLambda L β ^ (1/288 : ℝ)) (flowG L β ^ (1/94 : ℝ))) := by
  obtain ⟨Cw, hCw, Lw, hw⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook
    Cop Cprofile Cmark Cform
  refine ⟨Cw, hCw, max 1 Lw, ?_⟩
  intro L hL T H β hβ hs ht
  simp only [max_le_iff] at hL
  obtain ⟨H1, H2, H3⟩ := hS L T H
  obtain ⟨hhalf, -⟩ := Auxiliary269.lambda_le_of_stopped hL.1 H1 hβ hs ht
  obtain ⟨-, hd₀, -⟩ := Auxiliary269.stopped_facts hL.1 hβ hhalf
  have h0 : torusFreqNorm (0 : UnitAddTorus (Fin 6)) = 0 := by simp [torusFreqNorm]
  have h := hw L hL.2 T H1 H2 H3 β hβ hs ht 0 (by
    rw [h0, zero_mul]
    exact mul_nonneg two_pos.le (Real.rpow_nonneg hd₀.le _))
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left ..) hCw.le))

include h_wide_ball_operator_profile h_positive_two_contact_kernel_and_boundary
  h_stopped_scale_window h_unmarked_run_frequency_integral
  h_attachment_row_marginal_and_loss_bounds in
theorem _root_.Z6.long_alternating_run_row_bounds_of_inputs (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n → ∃ Cn > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (j : ℕ) => (append θ)^[j] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ j A C, Summable (productTerm θ (power θ j) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C' := by
  obtain ⟨τk, hτk, hkern⟩ := h_positive_two_contact_kernel_and_boundary Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τu, hτu, hunm⟩ := h_unmarked_run_frequency_integral 352 le_rfl Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τk τu, lt_min hτk hτu, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₁, hC₁, Lk, hk⟩ := hkern τe hτe (hτ.trans (min_le_left _ _)) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₂, hC₂, D, hD, Lu, hu⟩ := hunm τe hτe (hτ.trans (min_le_right _ _)) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine core δ M c₀ K K'
    (fun L T => EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst)
    (fun L T H => H.1) hc₀
    (kernel_input _ ⟨C₁, hC₁, Lk, hk⟩)
    (scale_input h_stopped_scale_window δ M c₀ K K' hc₀ hc₁)
    ⟨D, hD, Lu, fun L hL T H β hβ hs ht => (hu L hL T H β hβ hs ht).2.2.2⟩
    (err_input h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook Cop Cprofile Cmark
      Cform _ fun L T H => ⟨H.1, H.2.2.2.2.1, cycle_profiles_zero H.2.2.2.2.2.2.2⟩)

end LongAlternatingRunRowBounds
end Auxiliary2974
end Z6
