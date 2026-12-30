module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint

/-! # Scalar comparison on the initial history -/

public section

open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary447

open Auxiliary383

section

variable
    (hrec : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
    DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
    timeDeriv L a β =
      (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
    timeDeriv L reciprocal β = reciprocal β + (1 - a β))
    (hsecond : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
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
    (hone : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
    (hmom : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)

include hone hmom in
private theorem midpoint_taylor {L : ℕ} (hL : 1 ≤ L) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {M : ℝ}
    (hM : twoPointMoment L s 4 + sigmaMoment L s 4 ≤ M * corrLength L s ^ 4) :
    let z := (torusFreqNorm θ * corrLength L s) ^ 2 / 12
    let w := (∑' x, (sigmaLaw L s x : ℂ) • mFourier x θ).re
    |phi L s θ - 1 + z| ≤ 432 * (|M| + 1) * z ^ 2 ∧
    |w - 1 + (2 + uRate L s) * z| ≤ 432 * (|M| + 1) * z ^ 2 := by
  intro z w
  have f0 := hmom L hL s hs0 hs 0
  have f2 := hmom L hL s hs0 hs 2
  have f4 := hmom L hL s hs0 hs 4
  have hsum := sigmaMoment_zero hs0 hs f0.2.2.2.1
  have tp := phi_taylor hs θ f2.1 f4.1
  have tw := omega_taylor hs θ f0.2.1 hsum f2.2.1 f4.2.1
  have hz : z = torusFreqNorm θ ^ 2 * xiSqReal L s / 12 := by
    unfold z
    rw [mul_pow, corrLength_sq]
  have hbound (m : ℝ) (hm : m ≤ M * corrLength L s ^ 4) :
      3 * torusFreqNorm θ ^ 4 * m ≤ 432 * (|M| + 1) * z ^ 2 := by
    have h := hm.trans (mul_le_mul_of_nonneg_right
      (show M ≤ |M| + 1 by linarith [le_abs_self M]) (by positivity))
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * torusFreqNorm θ ^ 4 by positivity)).trans_eq
      (by unfold z; ring)
  rw [f2.2.2.2.2.1, ← hz] at tp
  rw [f2.2.2.2.2.2.1, show torusFreqNorm θ ^ 2 * ((2 + uRate L s) * xiSqReal L s) / 12 =
    (2 + uRate L s) * z by rw [hz]; ring] at tw
  have hsign : 0 ≤ phi L s θ - 1 + z := by
    rw [hz]
    linarith only [hone L hL s hs θ]
  rw [abs_of_nonneg hsign] at tp ⊢
  exact ⟨tp.trans (hbound _ (by linarith only [hM, sigmaMoment_nonneg' hs 4])),
    tw.trans (hbound _ (by linarith only [hM, twoPointMoment_nonneg' L s 4]))⟩

include hrec hsecond hmom in
private theorem before_crossing {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {j H R : ℝ}
    (hj : 0 < j) (hH : 0 < H) (hR : 1 ≤ R)
    (hg : |gRate L b| ≤ H * j)
    (hv : eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j))
    (hp : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < phi L b θ) :
    let ω (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
    let a (x : ℝ) := ω x / phi L x.toNNReal θ ^ 2
    |timeDeriv L a b| ≤ 216 * H * R ^ 4 * j := by
  intro ω a
  obtain ⟨hs, -, -, -, -, ha, -⟩ := hrec L hL b hb θ
  obtain ⟨-, -, -, -, -, -, -, hℓ, hzero⟩ := hsecond L hL b hb θ
  rw [hzero] at hℓ
  obtain ⟨hV, hE⟩ := coeff_bounds (mul_pos hH hj).le hv θ
  have hw : |ω b| ≤ 1 := by
    have f0 := hmom L hL b hb0 hb 0
    have hmass : ∑' z, sigmaLaw L b z = 1 := by
      simpa [sigmaMoment] using sigmaMoment_zero hb0 hb f0.2.2.2.1
    have hnn := sigmaLaw_nonneg' L b (flowG_nonneg (by simpa using hb))
    have hsum : Summable (sigmaLaw L b) := by simpa using f0.2.1
    refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs.norm).trans ?_)
    refine le_trans ?_ hmass.le
    apply hs.norm.tsum_le_tsum _ hsum
    intro z
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact mul_le_of_le_one_right (hnn z) (Auxiliary23.norm_mFourier_apply_le θ z)
  change |timeDeriv L (fun x : ℝ => ω x / phi L x.toNNReal θ ^ 2) b| ≤ _
  rw [ha]
  exact derivative_bound hj hH hR hp hV ENNReal.toReal_nonneg hE hg hℓ hw

include hrec hsecond in
private theorem endpoint {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {j H C R : ℝ}
    (hj : 0 < j) (hH : 1 ≤ H) (hC : 216 * H ≤ C) (hR : 1 ≤ R)
    (hG : 0 < flowG L b)
    (hv : eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j))
    (hsm : C * R ^ 4 * Real.sqrt j < 1 / 4) :
    let r := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ω (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
    let a (x : ℝ) := ω x / phi L x.toNNReal θ ^ 2
    let ψ := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L b)))
    r ≤ R ^ 2 / 12 →
    |(phi L b θ)⁻¹ - 1 - r| ≤ C * R ^ 4 * Real.sqrt j →
    |a b - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) →
    ψ / C ≤ phi L b θ ∧ phi L b θ ≤ C * ψ ∧ ‖markRayleigh L b θ‖ ≤ C * ψ := by
  intro r ω a ψ hrR hq ha
  obtain ⟨-, -, -, -, -, hd, -⟩ := hrec L hL b hb θ
  obtain ⟨-, -, hN, hdφ, hdω, hφ, hω, -, -⟩ := hsecond L hL b hb θ
  have hr : 0 ≤ r := by unfold r; positivity
  have hp : 0 < phi L b θ := inv_pos.mp (by linarith only [hr, hsm, (abs_le.mp hq).1])
  have hsub : ENNReal.ofReal b < criticalIntensity L := by simpa using hb
  have hclock := (derivWithin_flowTime b.coe_nonneg hsub).trans_ne (mul_pos hG
    (chiReal_pos hsub)).ne'
  let φ (x : ℝ) := phi L x.toNNReal θ
  have hφb : φ b = phi L b θ := by simp [φ]
  have he := energy (V := (markVariance L b θ).toReal) (ω := ω) (φ := φ) (NNReal.coe_pos.mpr hb0) hclock
    (by rw [hφb]; exact hp) hdφ hdω (by rw [hφb]; exact hφ) hω
    (by rw [hφb]; exact hd)
  change _ = _ + a b ^ 2 * φ b ^ 3 at he
  rw [hφb] at he
  have hV := (coeff_bounds (mul_pos (zero_lt_one.trans_le hH) hj).le hv θ).1
  have hm := Auxiliary265.rayleigh_sq_mul_le hb θ hN.ne
  have hψ : ψ = 1 / (1 + r) := by
    let x := torusFreqNorm θ * corrLength L b
    have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ =
        ‖x‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 x
    unfold ψ profilePsi
    rw [hnorm, Real.norm_eq_abs, sq_abs]
  rw [hψ]
  exact profile_bounds hj hH hC hR hr hrR hsm hq ha hV he hm

include hrec hsecond hone hmom in
private theorem half_window {L : ℕ} (hL : 1 ≤ L) {s b : ℝ≥0}
    (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {H M j c A D C : ℝ} (hH : 1 ≤ H) (hj : 0 < j) (hj1 : j ≤ 1)
    (hlog : 1 ≤ Real.log (1 / j))
    (hc : c = 432 * (|M| + 1)) (hA : A = (12 * c + 8) * H)
    (hD : D = 216 * H) (hC : C = 2 * (3 * A + 3 * D))
    (ht : flowTime L s = flowTime L b - Real.log (1 / j) / 2)
    (hX : 0 < xiSqReal L b)
    (hsc : |xiSqReal L s / xiSqReal L b / Real.exp (flowTime L s - flowTime L b) - 1| ≤
      216 * H * j * Real.log (1 / j))
    (hf : ∀ x ∈ Icc s b, 0 < x ∧ 0 < flowG L x ∧ |gRate L x| ≤ H * j ∧
      |uRate L x| ≤ H * j ∧
      eta1 L x + eta2 L x + (⨆ k, markVariance L x k) ≤ ENNReal.ofReal (H * j) ∧
      twoPointMoment L x 4 + sigmaMoment L x 4 ≤ M * corrLength L x ^ 4)
    (θ : UnitAddTorus (Fin 6)) (R : ℝ) (hR : 1 ≤ R)
    (hfreq : torusFreqNorm θ * corrLength L b ≤ R)
    (hsm : C * R ^ 4 * Real.sqrt j < 1 / 4) :
    let ω (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
    let a (x : ℝ) := ω x / phi L x.toNNReal θ ^ 2
    let ψ := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L b)))
    Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧
    |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
      C * R ^ 4 * Real.sqrt j ∧
    |a b - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) ∧
    ψ / C ≤ phi L b θ ∧ phi L b θ ≤ C * ψ ∧ ‖markRayleigh L b θ‖ ≤ C * ψ := by
  intro ω a ψ
  have hH0 := zero_lt_one.trans_le hH
  have hc1 : 1 ≤ c := by linarith only [hc, abs_nonneg M]
  have hA0 : 0 < A := by rw [hA]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hU : (3 * A + 3 * D) * R ^ 4 * Real.sqrt j < 1 := by
    rw [hC] at hsm
    linarith only [hsm]
  have he : Real.exp (flowTime L b - flowTime L s) = (Real.sqrt j)⁻¹ := by
    rw [ht, sub_sub_cancel, Real.exp_half, Real.exp_log (by positivity),
      one_div, Real.sqrt_inv]
  have he' : Real.exp (flowTime L s - flowTime L b) = Real.sqrt j := by
    rw [← neg_sub, Real.exp_neg, he, inv_inv]
  let q (x : ℝ) := (phi L x.toNNReal θ)⁻¹ - 1
  have hq (x : ℝ≥0) : q x = (phi L x θ)⁻¹ - 1 := by simp only [q, Real.toNNReal_coe]
  let ρ (x : ℝ≥0) := (torusFreqNorm θ * corrLength L x) ^ 2 / 12
  have hr (x : ℝ≥0) : 0 ≤ ρ x := by unfold ρ; positivity
  have hrR : ρ b ≤ R ^ 2 / 12 := by
    have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg hk (corrLength_nonneg L b)) hfreq 2) (by norm_num)
  rw [← hD] at hsc
  have hscale := scale_error (k := torusFreqNorm θ) hj hD0 hX he' hsc
  obtain ⟨hs0, -, -, hu, -, hM⟩ := hf s (left_mem_Icc.mpr hs)
  obtain ⟨hp, hw⟩ := midpoint_taylor hone hmom hL hs0 ((ENNReal.coe_le_coe.mpr hs).trans_lt hb)
    θ hM
  rw [← hc] at hp hw
  obtain ⟨hq₀, ha₀⟩ := initial_ratio hH hj hD0 hR hc1 hA hC (hr b) hrR (hr s)
    hscale hsm hp hw hu
  have has : |a s - 1| ≤ A * (j * ρ s + ρ s ^ 2) := by
    simp only [a, Real.toNNReal_coe]
    exact ha₀
  rw [← hq] at hq₀
  have hi := initial_bound hA0 hD0 hj hj1 hR (hr b) hrR (hr s) hscale hq₀ has hU
  have hcmp : |q b - ρ b| ≤ (3 * A + 3 * D) * R ^ 4 * Real.sqrt j ∧
      |a b - a s| ≤ (flowTime L b - flowTime L s) * (D * R ^ 4 * j) := by
    apply window_comparison (q := q) (a := a) hs hb hj (hr b) hrR (by positivity) he hi hU
    · intro x hx
      have hsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
      obtain ⟨-, -, -, ha, hq', -, heq⟩ := hrec L hL x hsub θ
      exact ⟨NNReal.coe_pos.mpr (hf x hx).1, (hf x hx).2.1, ha, hq', heq⟩
    · intro x hx hsafe
      obtain ⟨hx0, -, hg, -, hv, -⟩ := hf x hx
      rw [hD]
      apply before_crossing hrec hsecond hmom hL hx0 ((ENNReal.coe_le_coe.mpr hx.2).trans_lt hb)
        θ hj hH0 hR hg hv
      simpa only [hq, sub_add_cancel, inv_inv] using hsafe x ⟨hx.1, le_rfl⟩
  obtain ⟨hqb, hv⟩ := hcmp
  rw [ht, sub_sub_cancel] at hv
  have hab := variation_bound hj hlog hA0 hD0 hi hv
  rw [← hC] at hab
  rw [hq] at hqb
  have hq' := hqb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 3 * A + 3 * D ≤ C by linarith only [hC, hA0, hD0]) (show 0 ≤ R ^ 4 by positivity))
    (Real.sqrt_nonneg j))
  obtain ⟨hb0, hG, -, -, hV, -⟩ := hf b (right_mem_Icc.mpr hs)
  exact ⟨(hrec L hL b hb θ).1, hq', hab, endpoint hrec hsecond hL hb0 hb θ hj hH
    (by linarith only [hD, hA0, hD0, hC]) hR hG hV hsm hrR hq' hab⟩

end

end Auxiliary447

open Auxiliary447

set_option linter.unusedVariables false in
theorem scalar_profile_on_initial_history_of_inputs
    (h_fourier_attachment_reciprocal_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
    DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
    timeDeriv L a β =
      (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
    timeDeriv L reciprocal β = reciprocal β + (1 - a β))
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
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
    (h_one_sub_phi_le : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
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
    (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ) :
  ∃ N : ℕ, ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ j ∈ Set.Ioo 0 j₀, ∀ L : ℕ, 1 ≤ L → ∀ β₀ β : ℝ≥0,
    β₀ ≤ β → (β : ℝ≥0∞) < criticalIntensity L →
    flowTime L β - flowTime L β₀ = K * Real.log (1 / j) →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ b ∈ Set.Icc β₀ β,
      j / H ≤ flowLambda L b ∧ flowLambda L b ≤ H * j ∧
      H⁻¹ ≤ flowG L b ∧ flowG L b ≤ H ∧ H⁻¹ ≤ flowV L b ∧ flowV L b ≤ H ∧
      |gRate L b| + |vRate L b| + |uRate L b| ≤ H * j ∧
      |timeDeriv L (flowLambda L) b| ≤ H * j ^ 2 ∧
      eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        volumeMoment L b n ≤ ENNReal.ofReal (Mv n * chiReal L b * zetaReal L b ^ (n - 1)) ∧
        twoPointMoment L b (2 * n) + sigmaMoment L b (2 * n) ≤ Ms n * corrLength L b ^ (2 * n)) ∧
      boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
      (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H ∧
      (∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        err b k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
        op b k (B b) ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, op b k (B b) ≤ 33 / 32) ∧
      (∫⁻ k, hsB b k ∂nuMeasure L b) ≤ ENNReal.ofReal (H / flowG L b ^ 4)) →
    (∀ b ∈ Set.Icc β₀ β,
      |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * j * Real.log (1 / j)) ∧
    ∀ θ : UnitAddTorus (Fin 6), let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
    |a β - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) ∧
    ψ β θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ β θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ β θ := by
  -- The entry-history comparison is stated for a different history. As in the
  -- paper, its argument is applied here using just the pointwise bounds.
  let c := 432 * (|Ms 2| + 1)
  let A := (12 * c + 8) * H
  let D := 216 * H
  let C := 2 * (3 * A + 3 * D)
  have hH0 := zero_lt_one.trans_le hH
  have hc : 0 < c := by unfold c; positivity
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  have hDC : 216 * H ≤ C := by
    change D ≤ C
    unfold C
    linarith only [hA, hD]
  obtain ⟨j₀, hj₀, hsmall⟩ := Auxiliary447.small C hC
  refine ⟨2, 1, le_rfl, C, hC, j₀, hj₀, ?_⟩
  intro j hj L hL β₀ β hβ₀ hβ ht Mark size op B ψ err hsB hist
  rw [one_mul] at ht
  have hj0 := hj.1
  have hj1 := (hj.2.trans hj₀.2).le
  obtain ⟨hlog, hsm, hfreq⟩ := hsmall j hj
  have hlog0 := zero_le_one.trans hlog
  have herr : H * j * Real.log (1 / j) ≤ 1 := by
    rw [mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (Auxiliary383.mul_log_le hj0) hH0.le
    have hle := mul_le_mul_of_nonneg_right hDC (Real.sqrt_nonneg j)
    linarith only [hh, hle, hsm]
  have hf (x : ℝ≥0) (hx : x ∈ Icc β₀ β) :
      0 < x ∧ 0 < flowG L x ∧ |gRate L x| ≤ H * j ∧ |uRate L x| ≤ H * j ∧
      eta1 L x + eta2 L x + (⨆ k, markVariance L x k) ≤ ENNReal.ofReal (H * j) ∧
      twoPointMoment L x 4 + sigmaMoment L x 4 ≤ Ms 2 * corrLength L x ^ 4 := by
    obtain ⟨hl, -, hG, -, -, -, hg, -, hv, hM, -⟩ := hist x hx
    have hx0 := (positive_of_lambda ((div_pos hj0 hH0).trans_le hl)).1
    refine ⟨hx0, (inv_pos.mpr hH0).trans_le hG, ?_, ?_, hv, (hM 2 (by decide) le_rfl).2⟩
    · linarith only [hg, abs_nonneg (vRate L x), abs_nonneg (uRate L x)]
    · linarith only [hg, abs_nonneg (gRate L x), abs_nonneg (vRate L x)]
  have hX (x : ℝ≥0) (hx : x ∈ Icc β₀ β) : 0 < xiSqReal L x :=
    (positive_of_lambda ((div_pos hj0 hH0).trans_le (hist x hx).1)).2
  obtain ⟨⟨s, hs, hst⟩, hscale⟩ := scale_window hβ₀ hβ hj0 hH0 ht herr (by
    intro x hx
    obtain ⟨hx0, hG, -, hu, -⟩ := hf x hx
    have hsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hβ
    obtain ⟨-, -, hd, he, he₂, hσ, -⟩ := h_spatial_moment_flow L hL x hx0 hsub 2
    refine ⟨hx0, hG, hX x hx, hu, hd, ?_, he₂⟩
    linarith only [he, he₂, hσ])
  constructor
  · intro x hx
    exact (hscale x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDC hj0.le) hlog0)
  intro θ R hR
  have hR1 : 1 ≤ R := le_max_left _ _
  exact half_window h_fourier_attachment_reciprocal_evolution
    h_fourier_attachment_second_evolution h_one_sub_phi_le h_spatial_moment_flow
    (c := c) (A := A) (D := D) (M := Ms 2) hL hs.2 hβ hH hj0 hj1 hlog rfl rfl rfl rfl
    hst (hX β (right_mem_Icc.mpr hβ₀)) (hscale s hs)
    (fun x hx => hf x ⟨hs.1.trans hx.1, hx.2⟩) θ R hR1 (le_max_right _ _) (hfreq R hR1 hR)

end Z6
