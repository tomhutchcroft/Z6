module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.SquareDiagramProfileRateAux
import Z6.Proofs.SquareProfileOnInitialHistoryAux5
import Z6.Proofs.SquareProfileOnInitialHistoryAux6

/-!
# Square diagram rate on a window

The profile on the ball, the tail outside it, and the comparison of the torus integral with its
Euclidean profile.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2980

/-- The correlation length at the end of the window is large. -/
theorem omega_le_pi_xi {L : ℕ} (hL : 1 ≤ L) {β₀ β : ℝ≥0} (hββ : β₀ ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβpos : 0 < (β : ℝ))
    {H j K : ℝ} (hH : 1 ≤ H) (hj0 : 0 < j) (hj1 : j < 1) (hK : 1 ≤ K)
    (htime : flowTime L β - flowTime L β₀ = K * Real.log (1 / j))
    (hlamU : flowLambda L β ≤ H * j) (hV : H⁻¹ ≤ flowV L β)
    (c4 : H ^ 3 * j ≤ Real.pi ^ 6 * continuumC4) :
    j ^ (-(1 / 200 : ℝ)) ≤ Real.pi * corrLength L β := by
  have hH0 : 0 < H := by linarith
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ₀' : ENNReal.ofReal (β₀ : ℝ) < criticalIntensity L :=
    by simpa using (lt_of_le_of_lt (by exact_mod_cast hββ) hβ : (β₀ : ℝ≥0∞) < _)
  have hS := flowS_pos hL hβpos hβ'
  have hχ := chiReal_pos hβ'
  have hVpos : 0 < flowV L β := (inv_pos.mpr hH0).trans_le hV
  have hS3 : continuumC4 / (H ^ 3 * j) ≤ flowS L β ^ 3 := by
    have hl : flowLambda L β = continuumC4 * (flowV L β ^ 2 / flowS L β ^ 3) := rfl
    rw [hl] at hlamU
    have hS3p : 0 < flowS L β ^ 3 := by positivity
    have h1 : continuumC4 * flowV L β ^ 2 ≤ H * j * flowS L β ^ 3 := by
      have := (mul_div_assoc continuumC4 (flowV L β ^ 2) (flowS L β ^ 3)).symm ▸ hlamU
      rw [mul_div_assoc] at this
      rw [← mul_div_assoc, div_le_iff₀ hS3p] at this
      exact this
    rw [div_le_iff₀ (by positivity)]
    have hV2 : (H⁻¹) ^ 2 ≤ flowV L β ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hH0.le) hV 2
    calc continuumC4 = continuumC4 * (H⁻¹) ^ 2 * H ^ 2 := by field_simp
      _ ≤ continuumC4 * flowV L β ^ 2 * H ^ 2 := by gcongr
      _ ≤ H * j * flowS L β ^ 3 * H ^ 2 := by gcongr
      _ = _ := by ring
  have hχ1 : 1 / j ≤ chiReal L β := by
    have h1 := one_le_chiReal hβ₀'
    have h2 : chiReal L β = chiReal L β₀ * Real.exp (K * Real.log (1 / j)) := by
      rw [← exp_flowTime hβ', ← exp_flowTime hβ₀', ← Real.exp_add]
      congr 1
      linarith
    rw [h2]
    have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj0]; linarith)
    have h3 : 1 / j ≤ Real.exp (K * Real.log (1 / j)) := by
      calc 1 / j = Real.exp (Real.log (1 / j)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
    calc 1 / j = 1 * (1 / j) := by ring
      _ ≤ _ := mul_le_mul h1 h3 (by positivity) (by linarith)
  have hxi6 : corrLength L β ^ 6 = flowS L β ^ 3 * chiReal L β ^ 3 := by
    have : xiSqReal L β = flowS L β * chiReal L β := by unfold flowS; field_simp
    rw [show corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 by ring, corrLength_sq, this, mul_pow]
  have hΩ6 : (j ^ (-(1 / 200 : ℝ))) ^ 6 ≤ 1 / j := by
    have e : (j ^ (-(1 / 200 : ℝ))) ^ 6 = j ^ (-(3 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
      norm_num
    rw [e, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hj0 hj1.le (by norm_num)
  have hlow : 1 / j ≤ Real.pi ^ 6 * corrLength L β ^ 6 := by
    rw [hxi6]
    have hc3 : (1 / j) ^ 3 ≤ chiReal L β ^ 3 := pow_le_pow_left₀ (by positivity) hχ1 3
    have hj3 : H ^ 3 * j ^ 3 ≤ Real.pi ^ 6 * continuumC4 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hj0.le hj1.le (by norm_num)) (by positivity)) c4
    calc 1 / j ≤ Real.pi ^ 6 * (continuumC4 / (H ^ 3 * j)) * (1 / j) ^ 3 := by
          rw [show Real.pi ^ 6 * (continuumC4 / (H ^ 3 * j)) * (1 / j) ^ 3 =
            (Real.pi ^ 6 * continuumC4) / (H ^ 3 * j ^ 3) * (1 / j) by field_simp]
          rw [le_mul_iff_one_le_left (by positivity), one_le_div (by positivity)]
          exact hj3
      _ ≤ Real.pi ^ 6 * flowS L β ^ 3 * chiReal L β ^ 3 := by
          rw [mul_assoc, mul_assoc]
          gcongr
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg Real.pi_pos.le (corrLength_nonneg L β)) (by decide : 6 ≠ 0)).1 ?_
  rw [mul_pow]
  exact hΩ6.trans hlow

theorem jpow_eq {j : ℝ} (hj0 : 0 < j) (r : ℝ) :
    j ^ r = Real.exp (-(r * Real.log (1 / j))) := by
  rw [Real.rpow_def_of_pos hj0, one_div, Real.log_inv]
  congr 1
  ring

/-- The window length used for the tail cutoff. -/
theorem real_params {H j K : ℝ} (hH : 1 ≤ H) (hj0 : 0 < j) (hj1 : j < 1) (hK : 1 ≤ K)
    (c2 : 3 * H * j ≤ 1 / 12) (c3 : 20 < j ^ (-(1 / 400 : ℝ))) :
    ∃ h : ℝ, 0 < h ∧ h ≤ K * Real.log (1 / j) ∧
      20 * Real.exp ((1 + 3 * H * j) * h / 2) = j ^ (-(1 / 200 : ℝ)) ∧
      -h / 3 + 3 * H * j * h ≤ -Real.log (1 / j) / 1600 := by
  have hH0 : 0 < H := by linarith
  have hlogpos : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj0]; linarith)
  set t := Real.log (1 / j) with ht
  have hΩ : j ^ (-(1 / 200 : ℝ)) = Real.exp (t / 200) := by
    rw [jpow_eq hj0]; congr 1; ring
  have hΩ20 : 20 < Real.exp (t / 200) := by
    rw [← hΩ]
    exact c3.trans_le (Real.rpow_le_rpow_of_exponent_ge hj0 hj1.le (by norm_num))
  have hlog20 : Real.log 20 ≤ t / 400 := by
    have h1 : (20 : ℝ) ≤ Real.exp (t / 400) := by
      have := c3.le
      rwa [jpow_eq hj0, show -(-(1 / 400 : ℝ) * t) = t / 400 by ring] at this
    exact (Real.log_le_iff_le_exp (by norm_num)).2 h1
  have hlog20p : 0 < Real.log 20 := Real.log_pos (by norm_num)
  set Lg := Real.log (Real.exp (t / 200) / 20) with hLg
  have hLg' : Lg = t / 200 - Real.log 20 := by
    rw [hLg, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have hLgpos : 0 < Lg := by
    rw [hLg]; exact Real.log_pos ((one_lt_div (by norm_num)).2 hΩ20)
  have hden : 0 < 1 + 3 * H * j := by positivity
  have hden1 : 1 ≤ 1 + 3 * H * j := by
    have : 0 ≤ 3 * H * j := by positivity
    linarith
  refine ⟨2 * Lg / (1 + 3 * H * j), by positivity, ?_, ?_, ?_⟩
  · have h1 : 2 * Lg / (1 + 3 * H * j) ≤ 2 * Lg := by
      rw [div_le_iff₀ hden]; nlinarith
    have : 2 * Lg ≤ t / 100 := by rw [hLg']; linarith
    nlinarith
  · have : (1 + 3 * H * j) * (2 * Lg / (1 + 3 * H * j)) / 2 = Lg := by field_simp
    rw [this, hLg, Real.exp_log (by positivity), hΩ]
    field_simp
  · have hge : Lg ≤ 2 * Lg / (1 + 3 * H * j) := by
      rw [le_div_iff₀ hden]; nlinarith
    set h := 2 * Lg / (1 + 3 * H * j)
    have hh0 : 0 < h := by positivity
    have : 3 * H * j * h ≤ h / 12 := by nlinarith
    rw [hLg'] at hge
    linarith

/-- Pure real arithmetic of the square rate. -/
theorem z_bound {t j Cs Iv Bt Ct Z : ℝ} (ht : 0 < t)
    (hjt : Real.sqrt j = Real.exp (-(t / 2))) (hCs : 0 ≤ Cs) (hI0 : 0 ≤ Iv)
    (hBle : Bt ≤ 3 * Ct * Real.exp (-t / 1600))
    (hZ : Z ≤ (4 * (Real.pi ^ 3 / 6) * Real.exp (t / 200) ^ 6 *
        (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j) + 4 / Real.exp (t / 200) * Iv) /
          (2 * Real.pi) ^ 6 + Bt) :
    Z ≤ ((4 * (Real.pi ^ 3 / 6) * Cs + 4 * Iv) / (2 * Real.pi) ^ 6 + 3 * Ct) *
      Real.exp (-t / 1600) := by
  set e := Real.exp (-t / 1600) with he
  have hπ : 0 < (2 * Real.pi) ^ 6 := by positivity
  have hA : Real.exp (t / 200) ^ 6 * (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j) ≤ Cs * e := by
    calc Real.exp (t / 200) ^ 6 * (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j)
        = Cs * (Real.exp (t / 200) ^ 6 * Real.exp (t / 200) ^ 4) * Real.sqrt j := by ring
      _ = Cs * Real.exp (6 * (t / 200) + 4 * (t / 200) + -(t / 2)) := by
          rw [hjt, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]
          push_cast; ring
      _ ≤ Cs * e := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCs
  have hB4 : 4 / Real.exp (t / 200) * Iv ≤ 4 * Iv * e := by
    have h1 : 4 / Real.exp (t / 200) = 4 * Real.exp (-(t / 200)) := by
      rw [Real.exp_neg]; ring
    have h2 : Real.exp (-(t / 200)) ≤ e := Real.exp_le_exp.mpr (by linarith)
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 hI0
    linarith
  refine hZ.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 4 * (Real.pi ^ 3 / 6))
  have h2 : (4 * (Real.pi ^ 3 / 6) * Real.exp (t / 200) ^ 6 *
        (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j) + 4 / Real.exp (t / 200) * Iv) ≤
      (4 * (Real.pi ^ 3 / 6) * Cs + 4 * Iv) * e := by
    have : 4 * (Real.pi ^ 3 / 6) * Real.exp (t / 200) ^ 6 *
        (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j) =
        4 * (Real.pi ^ 3 / 6) * (Real.exp (t / 200) ^ 6 *
        (Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j)) := by ring
    rw [this]
    linarith
  have h3 := div_le_div_of_nonneg_right h2 hπ.le
  rw [mul_div_right_comm] at h3
  linarith

/-- Square rate from the profile on the ball and the tail outside it. -/
theorem square_core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβpos : 0 < (β : ℝ)) {j Cs t Bt Ct : ℝ} (hj0 : 0 < j) (hCs : 0 ≤ Cs)
    (ht : 0 < t) (hjt : Real.sqrt j = Real.exp (-(t / 2)))
    (hjt2 : j ^ (1 / 4000000 : ℝ) = Real.exp (-(1 / 4000000 * t))) (hCt : 0 ≤ Ct)
    (hlampos : 0 < flowLambda L β)
    (hΩξ : Real.exp (t / 200) ≤ Real.pi * corrLength L β)
    (hBt0 : 0 ≤ Bt) (hBle : Bt ≤ 3 * Ct * Real.exp (-t / 1600))
    (hprof' : ∀ k, torusFreqNorm k * corrLength L β < Real.exp (t / 200) →
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤
        Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j)
    (htail : (∫⁻ k in {k | Real.exp (t / 200) ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Bt) :
    (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)) < ⊤ ∧
    |flowV L β ^ 2 * (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)).toReal /
        chiReal L β / flowLambda L β - 1| ≤
      (((4 * (Real.pi ^ 3 / 6) * Cs + 4 * (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ))) /
        (2 * Real.pi) ^ 6 + 3 * Ct) / continuumC4) * j ^ (1 / 4000000 : ℝ) := by
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hξpos : 0 < corrLength L β :=
    (mul_pos_iff_of_pos_left Real.pi_pos).1 ((Real.exp_pos _).trans_le hΩξ)
  have hZ := Auxiliary434.fourier_integral_error hβ hL hξpos (Real.exp_pos (t / 200)) hΩξ hprof' htail hBt0
  set Iv := ∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ) with hIv
  have hI0 : 0 ≤ Iv := integral_nonneg fun w => by dsimp [profilePsi]; positivity
  have hZb := z_bound ht hjt hCs hI0 hBle hZ
  have hβ0 : 0 < β := NNReal.coe_pos.mp hβpos
  have hnorm := square_diagram_normalization hL hβ0 hβ
  refine ⟨square_lt_top hβ, ?_⟩
  rw [hnorm]
  have hid : flowLambda L ↑β / continuumC4 * (∫ θ, phi L β θ ^ 4 ∂nuMeasure L β) /
      flowLambda L ↑β - 1 = ((∫ k, phi L β k ^ 4 ∂nuMeasure L β) - continuumC4) / continuumC4 := by
    field_simp
  rw [hid, abs_div, abs_of_pos hC4, div_le_iff₀ hC4]
  have hje : Real.exp (-t / 1600) ≤ j ^ (1 / 4000000 : ℝ) := by
    rw [hjt2]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hM : 0 ≤ (4 * (Real.pi ^ 3 / 6) * Cs + 4 * Iv) / (2 * Real.pi) ^ 6 + 3 * Ct := by
    positivity
  calc _ ≤ ((4 * (Real.pi ^ 3 / 6) * Cs + 4 * Iv) / (2 * Real.pi) ^ 6 + 3 * Ct) *
        Real.exp (-t / 1600) := hZb
    _ ≤ ((4 * (Real.pi ^ 3 / 6) * Cs + 4 * Iv) / (2 * Real.pi) ^ 6 + 3 * Ct) *
        j ^ (1 / 4000000 : ℝ) := mul_le_mul_of_nonneg_left hje hM
    _ = _ := by field_simp

/-- The square diagram rate on a window. -/
theorem square_part
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (_hfCov : IsCovariant θ f) (_hgCov : IsCovariant θ g)
    (_hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (_hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    {L : ℕ} (hL : 1 ≤ L) {β₀ β : ℝ≥0} (hββ : β₀ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {H j K Cs : ℝ} (hH : 1 ≤ H) (hj0 : 0 < j) (hj1 : j < 1) (hK : 1 ≤ K) (hCs : 0 ≤ Cs)
    (htime : flowTime L β - flowTime L β₀ = K * Real.log (1 / j))
    (hsmall : H * j ^ (1 / 288 : ℝ) ≤ 1 / 200) (c2 : 3 * H * j ≤ 1 / 12)
    (c3 : 20 < j ^ (-(1 / 400 : ℝ))) (c4 : H ^ 3 * j ≤ Real.pi ^ 6 * continuumC4)
    (hlam : ∀ b ∈ Icc β₀ β, j / H ≤ flowLambda L b)
    (hlamU : ∀ b ∈ Icc β₀ β, flowLambda L b ≤ H * j)
    (hG : ∀ b ∈ Icc β₀ β, H⁻¹ ≤ flowG L b)
    (hV : ∀ b ∈ Icc β₀ β, H⁻¹ ≤ flowV L b)
    (hu : ∀ b ∈ Icc β₀ β, |uRate L b| ≤ H * j)
    (hbd : ∀ b ∈ Icc β₀ β, boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)))
    (hphi : ∀ b ∈ Icc β₀ β,
      (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H)
    (herr : ∀ b ∈ Icc β₀ β, ∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
      F22.clusterOperatorNorm L b k (fun f => markedBlock L b (fun _ _ _ _ => 1) f -
        (F22.psiAtFrequency L b k ^ 2) • markProjection L b k f) ≤
          ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)))
    (hhigh : ∀ b ∈ Icc β₀ β, ∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
      F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)))
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    (hprof : ∀ θ : UnitAddTorus (Fin 6),
      max 1 (torusFreqNorm θ * corrLength L β) ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        Cs * max 1 (torusFreqNorm θ * corrLength L β) ^ 4 * Real.sqrt j) :
    (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)) < ⊤ ∧
    |flowV L β ^ 2 * (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)).toReal /
        chiReal L β / flowLambda L β - 1| ≤
      (((4 * (Real.pi ^ 3 / 6) * Cs + 4 * (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ))) /
        (2 * Real.pi) ^ 6 + 3 * (H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2))) /
          continuumC4) * j ^ (1 / 4000000 : ℝ) := by
  have hH0 : 0 < H := by linarith
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hwβ : β ∈ Icc β₀ β := ⟨hββ, le_rfl⟩
  have hβpos : 0 < (β : ℝ) :=
    NNReal.coe_pos.mpr (Auxiliary447.positive_of_lambda ((div_pos hj0 hH0).trans_le (hlam β hwβ))).1
  have hlogpos : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj0]; linarith)
  obtain ⟨h, hhpos, hhK, hh20, hhexp⟩ := real_params hH hj0 hj1 hK c2 c3
  set t := Real.log (1 / j) with ht
  have hΩ : j ^ (-(1 / 200 : ℝ)) = Real.exp (t / 200) := by
    rw [jpow_eq hj0]; congr 1; ring
  rw [hΩ] at hh20
  have hΩge : Real.exp (t / 200) ≥ 1 := Real.one_le_exp (by positivity)
  have hset : {k : UnitAddTorus (Fin 6) | 20 * Real.exp ((1 + 3 * H * j) * h / 2) ≤
      torusFreqNorm k * corrLength L β} =
      {k | Real.exp (t / 200) ≤ torusFreqNorm k * corrLength L β} := by
    ext k
    simp only [Set.mem_ofPred_eq, hh20]
  have htail := tail_part h_bounded_marks_boundary_pairing h_fourier_attachment_second_evolution
    hL hββ hβ hH hj0 hj1 hK htime hsmall hlam hG hu hbd hphi herr hhigh hin hhpos hhK
  rw [hset] at htail
  have hΩξ : Real.exp (t / 200) ≤ Real.pi * corrLength L β := by
    rw [← hΩ]
    exact omega_le_pi_xi hL hββ hβ hβpos hH hj0 hj1 hK htime (hlamU β hwβ) (hV β hwβ) c4
  have hξpos : 0 < corrLength L β :=
    (mul_pos_iff_of_pos_left Real.pi_pos).1 ((Real.exp_pos _).trans_le hΩξ)
  set Ct := H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2) with hCt
  have hCt0 : 0 < Ct := by positivity
  have hexpb : Real.exp (-t / 1600) = Real.exp (-t / 1600) := rfl
  have hq1 : Real.exp (-h / 3 + 3 * H * j * h) ≤ Real.exp (-t / 1600) :=
    Real.exp_le_exp.mpr hhexp
  have hq2 : Real.exp (-(K * t)) ≤ Real.exp (-t / 1600) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hq3 : j ^ (1 / 8 : ℝ) ≤ Real.exp (-t / 1600) := by
    rw [jpow_eq hj0]; exact Real.exp_le_exp.mpr (by nlinarith)
  set Bt := Ct * (Real.exp (-h / 3 + 3 * H * j * h) + Real.exp (-(K * t)) + j ^ (1 / 8 : ℝ)) with hBt
  have hBt0 : 0 ≤ Bt := by positivity
  have hBle : Bt ≤ 3 * Ct * Real.exp (-t / 1600) := by
    rw [hBt]; nlinarith [hq1, hq2, hq3]
  have hprof' : ∀ k, torusFreqNorm k * corrLength L β < Real.exp (t / 200) →
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤
        Cs * Real.exp (t / 200) ^ 4 * Real.sqrt j := by
    intro k hk
    have hx0 : 0 ≤ torusFreqNorm k * corrLength L β := by
      unfold torusFreqNorm; positivity
    have hRΩ : max 1 (torusFreqNorm k * corrLength L β) ≤ Real.exp (t / 200) :=
      max_le hΩge hk.le
    have hΩ128 : Real.exp (t / 200) ≤ 4 * j ^ (-(1 / 128 : ℝ)) := by
      rw [← hΩ]
      have : j ^ (-(1 / 200 : ℝ)) ≤ j ^ (-(1 / 128 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hj0 hj1.le (by norm_num)
      have hp : 0 < j ^ (-(1 / 128 : ℝ)) := Real.rpow_pos_of_pos hj0 _
      linarith
    refine (hprof k (hRΩ.trans hΩ128)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hRΩ 4) hCs) (Real.sqrt_nonneg _)
  refine square_core hL hβ hβpos hj0 hCs hlogpos (by rw [Real.sqrt_eq_rpow, jpow_eq hj0]; congr 1; ring)
    (by rw [jpow_eq hj0]) hCt0.le (lt_of_lt_of_le (div_pos hj0 hH0) (hlam β hwβ)) hΩξ hBt0 hBle hprof' htail

end Auxiliary2980
end Z6
