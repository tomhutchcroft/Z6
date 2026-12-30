module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Analysis.Interpolation
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Assembly.CurvatureIdentity
import Z6.Assembly.PhiBounds
import Z6.Combinatorics.PivotalMonotone
import Z6.External.Russo
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.Generator
import Z6.Proofs.EntryCenteredSpatialCurvatureGainAux
import Z6.Proofs.EntryCenteredSpatialCurvatureGainAux3
import Z6.Proofs.EntryCorrelationLengthDominatesInteractionRange
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Proofs.SpatialForcingIdentity
import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Spatial.MarkProfileDerivativeBoundsAux

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-!
# Negligible centered forcing: the spatial curvature gain

`F(w) = φ_k A_k` is the axial transform of the signed lattice measure `μ * κ - σ * σ`, whose parts
are dominated by `G⁻² J*J * μ^(*4)`. The sixth moment of `J*J * μ^(*4)` at scale `ξ` (sixth moment
of `μ` from the input, range of `J` from
`entry_correlation_length_dominates_interaction_range_of_inputs`) bounds `F⁽⁶⁾`; the input bounds
`F` by `C j²`; interpolation with `m = 3` gives `F''(0) = O(j^(4/3))`, and the curvature identity
transfers this to `Γ`.
-/

public section

namespace Z6
namespace Auxiliary601

private theorem norm_add_pow_le (x y : Site) (j : ℕ) :
    ENNReal.ofReal (‖latticeEuclid (x + y)‖ ^ j) ≤
      2 ^ j * (ENNReal.ofReal (‖latticeEuclid x‖ ^ j) + ENNReal.ofReal (‖latticeEuclid y‖ ^ j)) := by
  rw [Auxiliary523.latticeEuclid_add]
  set a := ‖latticeEuclid x‖
  set b := ‖latticeEuclid y‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h1 : ‖latticeEuclid x + latticeEuclid y‖ ^ j ≤ (2 * max a b) ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (by linarith [le_max_left a b, le_max_right a b])) j
  have h2 : max a b ^ j ≤ a ^ j + b ^ j := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      linarith [pow_nonneg ha j]
    · rw [max_eq_left h]
      linarith [pow_nonneg hb j]
  calc _ ≤ ENNReal.ofReal (2 ^ j * (a ^ j + b ^ j)) :=
        ENNReal.ofReal_le_ofReal (h1.trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)))
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_pow (by norm_num)]
        norm_num

private theorem moment_conv_lt_top {f g : Site → ℝ≥0∞} (hf0 : ∑' z, f z ≠ ⊤)
    (hg0 : ∑' z, g z ≠ ⊤)
    (hf : ∀ j : ℕ, (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * f z) < ⊤)
    (hg : ∀ j : ℕ, (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * g z) < ⊤) (j : ℕ) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * (f ⋆ᵣ₊ g) z) < ⊤ := by
  let w := fun z : Site => ENNReal.ofReal (‖latticeEuclid z‖ ^ j)
  have key : ∑' z, w z * (f ⋆ᵣ₊ g) z ≤
      2 ^ j * ((∑' z, w z * f z) * ∑' z, g z + (∑' z, f z) * ∑' z, w z * g z) := by
    simp_rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have : ∀ y : Site, ∑' z, w z * (f y * g (z - y)) =
        ∑' x, w (y + x) * (f y * g x) := fun y => by
      rw [← (Equiv.addLeft y).tsum_eq]
      exact tsum_congr fun x => by simp
    simp_rw [this]
    calc _ ≤ ∑' y, ∑' x, 2 ^ j * ((w y * f y) * g x + f y * (w x * g x)) :=
          tsum_le_tsum fun y => tsum_le_tsum fun x => by
            calc w (y + x) * (f y * g x) ≤ (2 ^ j * (w y + w x)) * (f y * g x) :=
                  mul_le_mul_left (norm_add_pow_le y x j) _
              _ = _ := by ring
      _ = _ := by
          simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_right]
  refine key.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (hf j) hg0.lt_top,
      ENNReal.mul_lt_top hf0.lt_top (hg j)⟩))

private theorem gamma_integrable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => finLift (fun A =>
        ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
            ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) :=
  (spatial_forcing_identity_of_inputs.{0}
    (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
    (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
    (fun _ hl _ hb₀ hb => spatial_forcing_definition_identity hl hb₀ hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb)
    (fun _ hl _ hb => spatial_mass_first_derivative_of_inputs.{0}
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
      box_truncation (fun _ hl' _ hb' => subcritical_uniform_integrability hl' hb') hl hb)
    hL hβ0 hβ).2.2.1

private theorem dom_moments {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : ∀ z : Fin 6 → ℤ, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    {C3 : ℝ} (hC3 : 0 < C3)
    (hs6 : Summable fun z => ‖latticeEuclid z‖ ^ 6 * normalizedTwoPoint L β z)
    (hle6 : twoPointMoment L β 6 ≤ C3 * corrLength L β ^ 6) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
    let μ2 := μ ⋆ᵣ₊ μ
    let dom := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (μ2 ⋆ᵣ₊ μ2)
    (∀ j : ℕ, (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * dom z) < ⊤) ∧
      mom3 dom ≤ ENNReal.ofReal (32 * (64 + 4096 * C3) * corrLength L β ^ 6) := by
  intro J μ μ2 dom
  -- moments of the kernels
  have hJmass : ∑' z, J z = 1 := jE_mass hL1
  have hμmass : ∑' z, μ z = 1 := muE_mass hβ
  have hJmom (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * J z) ≤
      ENNReal.ofReal (corrLength L β ^ j) := by
    rw [← mul_one (ENNReal.ofReal _), ← hJmass, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : 0 < interaction L z
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hr z hz) j)) _
    · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hz)]
  have hJfin (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * J z) < ⊤ :=
    (hJmom j).trans_lt ENNReal.ofReal_lt_top
  have hμfin (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * μ z) < ⊤ := by
    simpa [Auxiliary103.radial] using Auxiliary103.twoPoint_weighted hL1 hβ j
  have h1ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hJJm : ∑' z, (J ⋆ᵣ₊ J) z = 1 := by rw [Auxiliary523.tsum_conv, hJmass, one_mul]
  have hμ2m : ∑' z, μ2 z = 1 := by rw [Auxiliary523.tsum_conv, hμmass, one_mul]
  have hμ4m : ∑' z, (μ2 ⋆ᵣ₊ μ2) z = 1 := by rw [Auxiliary523.tsum_conv, hμ2m, one_mul]
  have hdomm : ∑' z, dom z = 1 := by rw [Auxiliary523.tsum_conv, hJJm, hμ4m, one_mul]
  have hJJf := moment_conv_lt_top (by rw [hJmass]; exact h1ne) (by rw [hJmass]; exact h1ne)
    hJfin hJfin
  have hμ2f := moment_conv_lt_top (by rw [hμmass]; exact h1ne) (by rw [hμmass]; exact h1ne)
    hμfin hμfin
  have hμ4f := moment_conv_lt_top (by rw [hμ2m]; exact h1ne) (by rw [hμ2m]; exact h1ne)
    hμ2f hμ2f
  have hdomf := moment_conv_lt_top (by rw [hJJm]; exact h1ne) (by rw [hμ4m]; exact h1ne)
    hJJf hμ4f
  -- sixth moments
  have hJ6 : mom3 J ≤ ENNReal.ofReal (1 * corrLength L β ^ 6) := by
    rw [one_mul, mom3_eq]
    exact hJmom 6
  have hμ6 : mom3 μ ≤ ENNReal.ofReal (C3 * corrLength L β ^ 6) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hle6)
    rw [mom3_eq]
    unfold twoPointMoment
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (normalizedTwoPoint_nonneg L β z)) hs6]
    refine tsum_congr fun z => ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  have hJJ6 := mom3_conv_unit hJmass hJmass zero_le_one zero_le_one hJ6 hJ6
  have hμ26 := mom3_conv_unit hμmass hμmass hC3.le hC3.le hμ6 hμ6
  have hμ46 := mom3_conv_unit hμ2m hμ2m (by positivity) (by positivity) hμ26 hμ26
  have hdom6 := mom3_conv_unit hJJm hμ4m (by positivity) (by positivity) hJJ6 hμ46
  have hdom6' : mom3 dom ≤ ENNReal.ofReal (32 * (64 + 4096 * C3) * corrLength L β ^ 6) := by
    refine hdom6.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    ring
  exact ⟨hdomf, hdom6'⟩

private theorem profile_bounds {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hGpos : 0 < flowG L β) (hG2 : 1 / 2 ≤ flowG L β)
    (hξ : 0 < corrLength L β)
    (hr : ∀ z : Fin 6 → ℤ, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    {C3 : ℝ} (hC3 : 0 < C3)
    (hs6 : Summable fun z => ‖latticeEuclid z‖ ^ 6 * normalizedTwoPoint L β z)
    (hle6 : twoPointMoment L β 6 ≤ C3 * corrLength L β ^ 6) :
    let G := flowG L β
    let F := markProfileF L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
    let μ2 := μ ⋆ᵣ₊ μ
    let dom := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (μ2 ⋆ᵣ₊ μ2)
    (∃ signed : (Fin 6 → ℤ) → ℝ, Summable signed ∧
        (∀ z, ENNReal.ofReal |signed z| ≤ ENNReal.ofReal (2 / G ^ 2) * dom z) ∧
        ∀ w, F w = (∑' z, (signed z : ℂ) * mFourier z (axisFrequency L β w)).re) ∧
      ContDiff ℝ 6 F ∧ ∀ w, |iteratedDeriv 6 F w| ≤ 8 * (32 * (64 + 4096 * C3)) := by
  intro G F J μ μ2 dom
  obtain ⟨hdomf, hdom6'⟩ := dom_moments hL1 hβ hr hC3 hs6 hle6
  -- the signed measure
  obtain ⟨P, N, hP, hN, hid⟩ := signed_profile hL1 hβ hGpos
  let cc := ENNReal.ofReal ((flowG L β ^ 2)⁻¹)
  have hc4 : cc ≤ ENNReal.ofReal 4 := by
    refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) ?_)
    have : (1 / 2 : ℝ) ^ 2 ≤ flowG L β ^ 2 := pow_le_pow_left₀ (by norm_num) hG2 2
    norm_num at this ⊢
    exact this
  have hPm (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * P z) ≤
      cc * ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * dom z := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hP z) _
  have hNm (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * N z) ≤
      cc * ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * dom z := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hN z) _
  have hPf (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid (id z)‖ ^ j) * P z) < ⊤ :=
    (hPm j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdomf j))
  have hNf (j : ℕ) : (∑' z, ENNReal.ofReal (‖latticeEuclid (id z)‖ ^ j) * N z) < ⊤ :=
    (hNm j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdomf j))
  have hPfin : ∑' z, P z ≠ ⊤ := by simpa using (hPf 0).ne
  have hNfin : ∑' z, N z ≠ ⊤ := by simpa using (hNf 0).ne
  obtain ⟨hPC, hPD⟩ := axial_fourier_bounds hξ id P hPf
  obtain ⟨hNC, hND⟩ := axial_fourier_bounds hξ id N hNf
  have hFeq : F = fun w =>
      (∑' z, (P z).toReal • mFourier (id z) (axisFrequency L β w)).re -
        (∑' z, (N z).toReal • mFourier (id z) (axisFrequency L β w)).re := by
    funext w
    exact hid (axisFrequency L β w)
  have hcont : ContDiff ℝ 6 F := by
    rw [hFeq]
    exact (hPC.sub hNC).of_le (WithTop.coe_le_coe.2 le_top)
  have hsix (w : ℝ) : |iteratedDeriv 6 F w| ≤ 8 * (32 * (64 + 4096 * C3)) := by
    have hb (Q : Site → ℝ≥0∞) (hQ : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 6) * Q z) ≤
        cc * ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 6) * dom z) :
        (∑' z, ENNReal.ofReal (‖latticeEuclid (id z)‖ ^ 6) * Q z).toReal /
          corrLength L β ^ 6 ≤ 4 * (32 * (64 + 4096 * C3)) := by
      rw [div_le_iff₀ (by positivity)]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine hQ.trans ((mul_le_mul' hc4 ((mom3_eq dom).symm.trans_le hdom6')).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hFeq, iteratedDeriv_fun_sub (hPC.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hNC.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt]
    calc _ ≤ |iteratedDeriv 6 (fun w => (∑' z, (P z).toReal •
            mFourier (id z) (axisFrequency L β w)).re) w| +
          |iteratedDeriv 6 (fun w => (∑' z, (N z).toReal •
            mFourier (id z) (axisFrequency L β w)).re) w| := abs_sub _ _
      _ ≤ 4 * (32 * (64 + 4096 * C3)) + 4 * (32 * (64 + 4096 * C3)) := add_le_add ((hPD 6 w).trans (hb P (hPm 6)))
          ((hND 6 w).trans (hb N (hNm 6)))
      _ = _ := by ring
  -- the signed conjunct
  have hsm (Q : Site → ℝ≥0∞) (hQ : Summable fun z => (Q z).toReal) (θ : UnitAddTorus (Fin 6)) :
      Summable fun z => (Q z).toReal • mFourier z θ := by
    refine (hQ.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_).of_norm
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ z)
  have hPs : Summable fun z => (P z).toReal := ENNReal.summable_toReal hPfin
  have hNs : Summable fun z => (N z).toReal := ENNReal.summable_toReal hNfin
  have hsigned : ∃ signed : (Fin 6 → ℤ) → ℝ, Summable signed ∧
      (∀ z, ENNReal.ofReal |signed z| ≤ ENNReal.ofReal (2 / G ^ 2) * dom z) ∧
      ∀ w, F w = (∑' z, (signed z : ℂ) * mFourier z (axisFrequency L β w)).re := by
    refine ⟨fun z => (P z).toReal - (N z).toReal, hPs.sub hNs, fun z => ?_, fun w => ?_⟩
    · have hPz : P z ≠ ⊤ := ne_top_of_le_ne_top hPfin (le_tsum P z)
      have hNz : N z ≠ ⊤ := ne_top_of_le_ne_top hNfin (le_tsum N z)
      have h0 := ENNReal.toReal_nonneg (a := P z)
      have h0' := ENNReal.toReal_nonneg (a := N z)
      calc ENNReal.ofReal |(P z).toReal - (N z).toReal|
          ≤ ENNReal.ofReal ((P z).toReal + (N z).toReal) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_le]
            constructor <;> linarith
        _ = P z + N z := by
            rw [ENNReal.ofReal_add h0 h0', ENNReal.ofReal_toReal hPz, ENNReal.ofReal_toReal hNz]
        _ ≤ cc * dom z + cc * dom z := add_le_add (hP z) (hN z)
        _ = _ := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            ring
    · rw [hFeq]
      simp only [id]
      rw [← Complex.sub_re, ← (hsm P hPs _).tsum_sub (hsm N hNs _)]
      congr 1
      refine tsum_congr fun z => ?_
      rw [Complex.real_smul, Complex.real_smul, ← sub_mul, Complex.ofReal_sub]
  exact ⟨hsigned, hcont, hsix⟩

private theorem second_bound3 {B K : ℝ} (hB : 0 < B) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℝ, 0 < j → j ≤ 1 → ∀ F : ℝ → ℝ,
      ContDiff ℝ 6 F → (∀ w, |iteratedDeriv 6 F w| ≤ K) →
      (∀ w, |F w| ≤ B * j ^ 2) → |iteratedDeriv 2 F 0| ≤ D * j ^ (4 / 3 : ℝ) := by
  obtain ⟨CI, interp⟩ := interpolation_bound.{0} (m := 3) (by decide)
  refine ⟨|CI| * (B + B ^ (2 / 3 : ℝ) * K ^ (1 / 3 : ℝ)), by positivity, ?_⟩
  intro j hj hj₁ F hcont hsix hF
  have hfun := interp ℝ F (B * j ^ 2) K (by simpa using hcont.contDiffOn)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hF t) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hcont.contDiffAt ht, Real.norm_eq_abs]
      exact hsix t)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hcont.of_le (by norm_num)).contDiffAt (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num),
    Real.norm_eq_abs] at hfun
  norm_num at hfun
  have hj43 : j ^ 2 ≤ j ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)
  have hpow : (B * j ^ 2) ^ (2 / 3 : ℝ) = B ^ (2 / 3 : ℝ) * j ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hj.le]
    norm_num
  refine hfun.trans ?_
  rw [hpow]
  calc CI * (B * j ^ 2 + B ^ (2 / 3 : ℝ) * j ^ (4 / 3 : ℝ) * K ^ (1 / 3 : ℝ))
      ≤ |CI| * (B * j ^ (4 / 3 : ℝ) + B ^ (2 / 3 : ℝ) * j ^ (4 / 3 : ℝ) * K ^ (1 / 3 : ℝ)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left
            (mul_le_mul_of_nonneg_left hj43 hB.le) _) (abs_nonneg _))
    _ = _ := by ring

end Auxiliary601

open Auxiliary601
/-- Conditional on `entry_coarse_early_regime`, used for: the window constants, `G ≥ 1/2` and `G > 0`,
the bound `η₁ + sup A_k ≤ C j²`, and the sixth moment of `μ`; it also feeds
`entry_correlation_length_dominates_interaction_range_of_inputs` (range of `J` at most `ξ`). -/
theorem entry_centered_spatial_curvature_gain_of_inputs
    (h_entry_coarse_early_regime :
        ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let J := fun z => ENNReal.ofReal (interaction L z)
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
            let d := fun θ => 1 - (Jhat θ).re
            0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
            eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
            (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
        (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
            twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :

    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      let F := markProfileF L β
      let J := fun z => ENNReal.ofReal (interaction L z)
      let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
      let μ2 := μ ⋆ᵣ₊ μ
      let dom := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (μ2 ⋆ᵣ₊ μ2)
      0 < G ∧ 0 < χ ∧ spatialSecondMoment L β < ⊤ ∧ 0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      (∃ signed : (Fin 6 → ℤ) → ℝ, Summable signed ∧
        (∀ z, ENNReal.ofReal |signed z| ≤ ENNReal.ofReal (2 / G ^ 2) * dom z) ∧
        ∀ w, F w = (∑' z, (signed z : ℂ) * mFourier z (axisFrequency L β w)).re) ∧
      ContDiff ℝ 6 F ∧ (∀ w, |iteratedDeriv 6 F w| ≤ C) ∧
      (∀ w, |F w| ≤ C * entryJ L ^ 2) ∧
      |iteratedDeriv 2 F 0| ≤ C * entryJ L ^ (4 / 3 : ℝ) ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L ^ (4 / 3 : ℝ) := by
  obtain ⟨Cr, hCr, Lr, -, hr⟩ :=
    entry_correlation_length_dominates_interaction_range_of_inputs h_entry_coarse_early_regime
  obtain ⟨Cb, C, c, hCb, hC, -, L₀, hL₀, hmain, -, -, hmom⟩ := h_entry_coarse_early_regime
  obtain ⟨C3, hC3, L3, -, hm3⟩ := hmom 3
  let K6 : ℝ := 8 * (32 * (64 + 4096 * C3))
  have hK6 : 0 < K6 := by positivity
  obtain ⟨D, hD, hsecond⟩ := second_bound3 hC hK6
  let Cf : ℝ := K6 + 13 * D + 3 * C
  refine ⟨max Cb Cr, Cf, lt_max_of_lt_left hCb, by positivity, max L₀ (max Lr L3),
    le_max_of_le_left hL₀, ?_⟩
  intro L hL β hβ h1 h2 G χ ξ2 gammaTerm Γ F J μ μ2 dom
  have hLL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hLLr : Lr ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLL3 : L3 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := hL₀.trans hLL0
  have hR : 0 < entryR L := by
    rw [entryR_eq]
    have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL1
    linarith [Real.log_nonneg this]
  have h1a : Cb * entryR L ≤ flowTime L β :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le).trans h1
  have h1b : Cr * entryR L ≤ flowTime L β :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le).trans h1
  obtain ⟨hEG, -, -, hwin⟩ := hmain L hLL0
  have hG2 : 1 / 2 ≤ G := hEG β hβ h1a h2
  have hw := hwin β hβ h1a h2
  dsimp only at hw
  obtain ⟨hGpos, -, -, -, -, -, -, -, -, -, hvar, -⟩ := hw
  have hβ0 : 0 < β := by
    rcases eq_or_ne β 0 with h | h
    · exfalso
      rw [h, NNReal.coe_zero, Auxiliary774.flowTime_zero] at h1a
      linarith [mul_pos hCb hR]
    · exact pos_iff_ne_zero.mpr h
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hj := entryJ_pos hL1
  have hj₁ : entryJ L ≤ 1 :=
    inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ rangeCount L by exact_mod_cast rangeCount_pos hL1)
  -- ξ > 0 from a site of positive interaction
  let e : Fin 6 → ℤ := Pi.single 0 1
  have he : 0 < interaction L e := by
    have hlt : 1 < (2 * L + 1) ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
    have hcond : e ≠ 0 ∧ ∀ i, |e i| ≤ (L : ℤ) := by
      refine ⟨fun h => by simpa [e] using congrFun h 0, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi
        simp only [e, Pi.single_eq_same, abs_one]
        exact_mod_cast hL1
      · simp [e, Pi.single_eq_of_ne hi]
    unfold interaction
    split_ifs
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt))
  have hξ : 0 < corrLength L β := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h => ?_) (hr L hLLr β hβ h1b h2 e he)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) h
    simp [latticeEuclid, e] at this
  have hξ2 : 0 < ξ2 := by
    rw [show ξ2 = corrLength L β ^ 2 from (corrLength_sq L β).symm]
    positivity
  obtain ⟨hs6, hle6⟩ := hm3 L hLL3 β hβ h1a h2
  norm_num at hs6 hle6
  obtain ⟨hsigned, hcont, hsix⟩ := profile_bounds hL1 hβ hGpos hG2 hξ
    (fun z hz => hr L hLLr β hβ h1b h2 z hz) hC3 hs6 hle6
  -- the uniform bound on `F`
  have hvariance (θ : UnitAddTorus (Fin 6)) : (markVariance L β θ).toReal ≤ C * entryJ L ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((le_iSup (markVariance L β) θ).trans le_add_self).trans hvar)
  have hF (w : ℝ) : |F w| ≤ C * entryJ L ^ 2 := by
    obtain ⟨hp, hp₁, _, _⟩ := phi_bounds hL1 hβ (axisFrequency L β w)
    rw [show F = markProfileF L β from rfl, markProfileF,
      abs_of_nonneg (mul_nonneg hp ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hp₁).trans (hvariance _)
  have hJ43 : 0 ≤ entryJ L ^ (4 / 3 : ℝ) := by positivity
  have hj43 : entryJ L ^ 2 ≤ entryJ L ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)
  have hF2 : |iteratedDeriv 2 F 0| ≤ D * entryJ L ^ (4 / 3 : ℝ) :=
    hsecond (entryJ L) hj hj₁ F hcont hsix hF
  -- the curvature identity
  have heta : (eta1 L β).toReal ≤ C * entryJ L ^ (4 / 3 : ℝ) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (le_self_add.trans hvar)).trans
      (mul_le_mul_of_nonneg_left hj43 hC.le)
  let den := G ^ 2 * χ ^ 3 * ξ2
  have hden : 0 < den := by dsimp only [den]; positivity
  have hid : -6 * iteratedDeriv 2 F 0 = (eta1 L β).toReal + Γ / (2 * den) := by
    rw [show 2 * den = 2 * G ^ 2 * χ ^ 3 * ξ2 by dsimp only [den]; ring]
    exact curvature_identity hL1 hβ0 hβ
  have heq : Γ / den = -12 * iteratedDeriv 2 F 0 - 2 * (eta1 L β).toReal := by
    rw [show Γ / den = 2 * (Γ / (2 * den)) by field_simp]
    linarith only [hid]
  have hΓ : |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ Cf * entryJ L ^ (4 / 3 : ℝ) := by
    change |Γ| / den ≤ _
    rw [← abs_of_nonneg hden.le, ← abs_div, heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (eta1 L β).toReal),
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    simp only [Cf]
    nlinarith [hF2, heta, mul_nonneg hK6.le hJ43, mul_nonneg hC.le hJ43, mul_nonneg hD hJ43]
  refine ⟨hGpos, hχ, spatialSecondMoment_lt_top hβ, hξ2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gamma_integrable hL1 hβ0 hβ
  · exact hsigned
  · exact hcont
  · have hKC : K6 ≤ Cf := by simp only [Cf]; linarith
    exact fun w => (hsix w).trans hKC
  · have hCC : C ≤ Cf := by simp only [Cf]; linarith
    exact fun w => (hF w).trans (mul_le_mul_of_nonneg_right hCC (sq_nonneg _))
  · have hDC : D ≤ Cf := by simp only [Cf]; linarith
    exact hF2.trans (mul_le_mul_of_nonneg_right hDC hJ43)
  · exact hΓ

end Z6
