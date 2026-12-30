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
import all Z6.Proofs.LongAlternatingRunRowBoundsAux
import all Z6.Proofs.LongAlternatingRunRowBoundsAux2
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux2
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Foundations.FourierMarkNorm

/-!
# Long alternating run rows on a history: row estimates from the history block

The final assembly `endpoint_runs_core` follows the proof of `core` in the same plain file, with
the window scale replaced by the history scale j (lam is comparable to j, and the scale comparison
gives c0 below G directly).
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

set_option linter.unusedVariables false in
/-- The kernel facts at one subcritical intensity, from the unit-frequency norm bound. -/
private theorem kernel_at_beta (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hη : eta1 L β ≤ 1)
    (hop : F22.clusterOperatorNorm L β 0 (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32) :
    energy L β 0 ≤ ENNReal.ofReal (6 / flowG L β) ∧
    (∀ A C, (Auxiliary77.kernel L β 0 A C).im = 0 ∧ 0 ≤ (Auxiliary77.kernel L β 0 A C).re ∧
      (Auxiliary77.kernel L β 0 A C).re ≤ (flowG L β)⁻¹ *
        min (attachRate L β 1 A.1) (attachRate L β 1 C.1)) ∧
    (∀ C : Shape, ∃ R : Shape → ℂ, Summable R ∧
      (∀ A, (R A).im = 0 ∧ 0 ≤ (R A).re) ∧
      block L β (fun _ => 1) C.1 =
        contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - ∑' A, R A) := by
  have hmean := (moment_generator hL hβ).2.1
  have hbd : volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β := by
    have h := volumeBiased_boundaryOverlapWeight_mul hβ (fun _ => 1) (fun _ _ => rfl)
    simp only [mul_one, one_mul] at h
    exact h.trans rfl
  have hop2 := Z6.Auxiliary2975.PositiveTwoContactKernelAndBoundary.blockOne_energy hβ hop
  obtain ⟨hk, hhs, hr, hrow, hmass, -, hprod⟩ :=
    Z6.Auxiliary2975.PositiveTwoContactKernelAndBoundary.fixed_time_kernel hL hβ hmean hη hop2 hbd
  have hterm (A C : Shape) : Auxiliary77.kernel L β 0 A C = ∑' z, term L β 0 A C z :=
    (term_eq ..).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [energy_zero]
    simp_rw [hterm]
    exact hhs
  · intro A C
    rw [hterm]
    exact hk A C
  · let R₀ (C A : Shape) : ℂ := ∑' p : Site × Shape,
      let A' := p.1 +ᵥ A.val
      let E := p.2.val
      let μ := percolationMeasure L β {ω | (E : Set Site) ∈ clustersOff (C.val ∪ A') ω}
      let wt := μ * mergeRate L C.val E * mergeRate L E A'
      let extra := Real.exp ((β : ℝ) * (mergeRate L E (C.val ∩ A')).toReal) - 1
      mFourier p.1 0 * (1 : ℂ) * (wt.toReal : ℂ) * (extra : ℂ) /
        ((flowG L β ^ 2 * chiReal L β * C.val.card * A.val.card : ℝ) : ℂ)
    have hR₀ C A : (R₀ C A).im = 0 ∧ 0 ≤ (R₀ C A).re := ⟨(hr C A).1, (hr C A).2.1⟩
    let R C A := ((prob L β A).toReal : ℂ) * R₀ C A
    have hR (C : Shape) : Summable (R C) ∧
        block L β (fun _ => 1) C.1 =
          contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - ∑' A, R C A := by
      simpa only [mul_one, one_mul, R, R₀, block] using (hprod 0 0 (fun _ => 1) (fun _ => 1) 1 1
        (by simp) (by rw [sub_zero]; exact cov_one) cov_one).2 C
    have hpos C A : (R C A).im = 0 ∧ 0 ≤ (R C A).re := by
      simp only [R, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        (hR₀ C A).1, mul_zero, zero_mul, add_zero, sub_zero]
      exact ⟨trivial, mul_nonneg ENNReal.toReal_nonneg (hR₀ C A).2⟩
    exact fun C => ⟨R C, (hR C).1, hpos C, (hR C).2⟩

/-- The row estimates at one intensity of the history block: attachment variance, unit-frequency norm,
zero-frequency profile, scale comparison and the integrated power of the operator norm. -/
theorem _root_.Z6.endpoint_runs_core_on_history (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (j D Cn : ℝ) (n : ℕ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → (1 / 2 : ℝ) ≤ β → 0 < j → j ≤ 1 → C₀ * j ≤ 1 →
      c₀ ≤ flowG L β → eta1 L β ≤ ENNReal.ofReal (C₀ * j) →
      F22.clusterOperatorNorm L β 0 (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32 →
      F22.operatorProfileError L β 0 ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ)) →
      0 < D → 448 ≤ n → Cn = (1 + C₀) ^ (n - 96 - 352) * D →
      (∫⁻ θ, (⨆ (v : clusterHilbert L β θ)
          (_ : volumeBiased L β (fun A => ‖v.val A‖ₑ ^ 2) ≤ 1),
        (volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v.val A‖ₑ ^ 2)) ^
          (1 / 2 : ℝ)) ^ 352 ∂nuMeasure L β) ≤ ENNReal.ofReal D →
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
        let power := fun θ (jp : ℕ) => (append θ)^[jp] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ jp A C, Summable (productTerm θ (power θ jp) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C' := by
  let Cc := max (pointConst c₀) ((4 * (1 + C₀) ^ 2) ^ 47 * (1 + max (6 / c₀) 6))
  have hCc : 0 < Cc := lt_of_lt_of_le (by unfold pointConst; positivity) (le_max_left ..)
  refine ⟨Cc, hCc, ?_⟩
  intro L β j D Cn n hl hβ hhalf hj hj1 hCj hG heta hop herr hD hn hCn hint
  subst hCn
  let b : PosSub L := ⟨β, by exact_mod_cast (show 0 < (β : ℝ) by linarith), hβ⟩
  have hη1 : eta1 L β ≤ 1 := heta.trans (ENNReal.ofReal_le_one.mpr hCj)
  obtain ⟨hhs, hb, hr⟩ := kernel_at_beta hl hβ hη1 hop
  obtain ⟨hGpos, hGone, -⟩ := flowG_flowV_bounds hl hβ
  have hd₀ : 0 < C₀ * j := by positivity
  have hscale : c₀ * (C₀ * j) ^ (0.287 : ℝ) ≤ flowG L β :=
    (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hd₀.le hCj (by norm_num))).trans hG
  obtain ⟨-, hp⟩ := uniform_row hl b hd₀ hCj hc₀ hscale heta hb hr
  have hscale' : c₀ * j ^ (0.287 : ℝ) ≤ flowG L β :=
    (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hj.le hj1 (by norm_num))).trans hG
  have herr' : F22.operatorProfileError L β 0 ≤
      ENNReal.ofReal (C₀ * max (j ^ (1 / 288 : ℝ)) (flowG L β ^ (1 / 94 : ℝ))) :=
    herr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left ..) hC₀.le))
  have herr1 : F22.operatorProfileError L β 0 ≤ ENNReal.ofReal C₀ :=
    herr.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hC₀.le (Real.rpow_le_one hj.le hj1 (by norm_num))))
  have hmean := mean_row_bound hl b hC₀ hj hj1 hc₀ (show (0 : ℝ) < 6 by norm_num) hscale' hGone
    herr' hhs
  have hint' := integral_of_352 hl b hC₀.le herr1 (n - 96) (by omega) hint
  have hu : ∀ A, row L β 0 47 A ≤ ENNReal.ofReal (Cc / flowG L β) := fun A =>
    (hp A).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left ..) hGpos.le))
  have hblock : (fun θ A C => ∑' z, term L β θ A C z) = Auxiliary77.kernel L β :=
    funext fun θ => funext fun A => funext fun C => term_eq ..
  intro Sh p G χ normBlock τ B
  have hB : B = Auxiliary77.kernel L β := hblock
  rw [hB]
  refine ⟨term_sum hβ, run_sum hl b, ?_, ?_, integral_bound hl b n hn hint'⟩
  · exact hmean.trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
  · intro A
    exact (hu A).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hCc.le
      (pow_pos hGpos 2) (pow_le_of_le_one hGpos.le hGone (by decide : (2 : ℕ) ≠ 0))))

end LongAlternatingRunRowBounds
end Auxiliary2974
end Z6
