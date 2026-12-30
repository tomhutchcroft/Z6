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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Assembly.PhiBounds
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ScalarFourierProfileComparison

/-!
# Profile for the volume-marked kernel ratio

On the part of the logarithmic window before entry, the operator and cycle profiles supply the
scalar lower bound and the marked evolution error. After entry we use the corresponding stopped
estimates.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1202

private theorem marked_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    |(markedKernelHat L b θ).re| ≤ 1 := by
  obtain ⟨hs, hm⟩ := Auxiliary75.marked_mass hb
  exact (Complex.abs_re_le_norm _).trans (((Auxiliary269.fourier_facts _ (fun _ =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hs).2.2 θ).trans_eq hm)

private theorem small_scales {A W d : ℝ} (hA : 0 < A) (hW : 0 < W)
    (hd : 0 < d) (hs : d ≤ min (1 / 64) (min ((1 / A) ^ 2) ((1 / (4 * W)) ^ 2))) :
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    d ≤ 1 ∧ 1 ≤ Ω ∧ 8 * Ω ^ 2 * d ≤ 1 ∧ W * d * Real.log (1 / d) ≤ 1 / 2 ∧
      ∀ x : ℝ, 0 < x → x ≤ A * d → Ω ≤ x ^ (-(1 / 128 : ℝ)) := by
  intro Ω
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.mp hs
  have hd₁ : d ≤ 1 := by linarith
  have hΩ : 1 ≤ Ω := by
    rw [← Real.rpow_zero d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  refine ⟨hd₁, hΩ, ?_, ?_, ?_⟩
  · have ht : Ω ^ 2 * d ≤ Real.sqrt d := by
      unfold Ω
      rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add_one hd.ne', Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
    have hroot : Real.sqrt d ≤ 1 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  · have ht := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow, one_div d, Real.sqrt_inv] at ht
    have hroot : Real.sqrt d ≤ 1 / (4 * W) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (le_min_iff.mp hs₂).2⟩
    rw [one_div d]
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ W * d)).trans ?_
    rw [show W * d * ((Real.sqrt d)⁻¹ / (1 / 2)) = 2 * W * (d / Real.sqrt d) by ring,
      Real.div_sqrt]
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * W)).mp hroot]
  · intro x hx hxd
    have hroot : Real.sqrt d ≤ 1 / A :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (le_min_iff.mp hs₂).1⟩
    have hxr : x ≤ Real.sqrt d := by
      have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hA).mp hroot) (Real.sqrt_nonneg d)
      nlinarith only [hxd, h, congrArg (· * A) (Real.sq_sqrt hd.le)]
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hx hxr (by norm_num : -(1 / 128 : ℝ) ≤ 0))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)

private theorem scale {L : ℕ} {β b : ℝ≥0} {k Ω h ε : ℝ}
    (hx : 0 < corrLength L β) (hk : 0 ≤ k) (hf : k * corrLength L β ≤ 2 * Ω)
    (hs : |xiSqReal L b / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε) (he : ε ≤ 1 / 2) :
    (k * corrLength L b) ^ 2 ≤ 8 * Ω ^ 2 * Real.exp (-h) := by
  have hx' : 0 < xiSqReal L β := by rw [← corrLength_sq]; positivity
  have hξ : xiSqReal L b ≤ 2 * (xiSqReal L β * Real.exp (-h)) :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [(abs_le.mp hs).2, he])
  rw [mul_pow, corrLength_sq]
  calc
    _ ≤ k ^ 2 * (2 * (xiSqReal L β * Real.exp (-h))) := by gcongr
    _ = 2 * (k * corrLength L β) ^ 2 * Real.exp (-h) := by rw [← corrLength_sq]; ring
    _ ≤ 2 * (2 * Ω) ^ 2 * Real.exp (-h) := by gcongr
    _ = _ := by ring

private theorem profile {d Ω A x r p e P E D B : ℝ}
    (hΩ : 1 ≤ Ω) (hA : 0 < A) (hxd : x ≤ A * d)
    (hr : r ^ 2 ≤ 8 * Ω ^ 2) (hp : 0 < p)
    (hl : profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) r)) / P ≤ p)
    (hu : p ≤ P * profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) r)))
    (he : |e| ≤ E * Real.sqrt x) (hP : P ≤ D) (hE : E ≤ B) (hB : 0 ≤ B) :
    Ω ^ (-2 : ℤ) / (2 * D) ≤ p ∧ |e| ≤ B * Real.sqrt A * Real.sqrt d := by
  rw [Auxiliary460.psi_eq] at hl hu
  have hP₀ : 0 < P := pos_of_mul_pos_left (hp.trans_le hu) (by positivity)
  have hD : 0 < D := hP₀.trans_le hP
  have hΩ₀ : 0 < Ω := by linarith
  constructor
  · apply le_trans _ hl
    rw [zpow_neg, zpow_ofNat, ← one_div, ← one_div (1 + r ^ 2 / 12), div_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hs : 1 + r ^ 2 / 12 ≤ 2 * Ω ^ 2 := by nlinarith
    calc
      _ ≤ 2 * Ω ^ 2 * D := by gcongr
      _ = _ := by ring
  · refine he.trans ((mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg x)).trans ?_)
    rw [mul_assoc, ← Real.sqrt_mul hA.le]
    gcongr

private theorem rate {v l δ d : ℝ} (hl : 0 < l) (hld : l ≤ 2 * d)
    (hδ : δ ≤ 1e-8) (hv : |v / l + 6| ≤ δ) : |v| ≤ 20 * d := by
  have h : |v / l| ≤ 10 := by
    rw [abs_le] at hv ⊢
    constructor <;> linarith
  rw [abs_div, abs_of_pos hl] at h
  linarith [(div_le_iff₀ hl).mp h]

private theorem derivative {d Ω D E v q p e u : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hΩ : 1 ≤ Ω) (hD : 0 < D)
    (hv : |v| ≤ 20 * d) (hq : |q| ≤ 1) (hp : Ω ^ (-2 : ℤ) / D ≤ p)
    (he : |e| ≤ E * Real.sqrt d) (hu : u = -v * (q / p ^ 2) + e / p ^ 2) :
    |u| ≤ ((20 + E) * D ^ 2) * Ω ^ 4 * Real.sqrt d := by
  have ho : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
  rw [zpow_neg, zpow_ofNat, ← one_div, div_div] at hp
  have hp₀ := lt_of_lt_of_le (by positivity : 0 < 1 / (Ω ^ 2 * D)) hp
  have hm : 1 ≤ p * (Ω ^ 2 * D) := (div_le_iff₀ (by positivity)).mp hp
  have hn : |-v * q + e| ≤ (20 + E) * Real.sqrt d := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_neg, add_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hq).trans (hv.trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith : d ^ 2 ≤ d))
        (by norm_num)))) he
  rw [hu, ← mul_div_assoc, ← add_div, abs_div, abs_of_pos (by positivity : 0 < p ^ 2)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (20 + E) * Real.sqrt d := hn
    _ ≤ (20 + E) * Real.sqrt d * (p * (Ω ^ 2 * D)) ^ 2 :=
      le_mul_of_one_le_right ((abs_nonneg _).trans hn) (one_le_pow₀ hm)
    _ = _ := by ring

private theorem initial {q p V G g b z Ω d : ℝ}
    (hV : 0 < V) (hV₁ : V ≤ 1) (hG : 0 < G) (hb : 1 / 2 ≤ b)
    (hg : |g / G - 1| ≤ 1 / 2) (hv : b ^ 2 * g ^ 2 ≤ V)
    (hz : 0 ≤ z) (hz' : z ≤ 8 * Ω ^ 2 * d) (hs : 8 * Ω ^ 2 * d ≤ 1)
    (hp : 1 - p ≤ z / 12) (hp₁ : p ≤ 1) (hq : 0 ≤ 1 - q)
    (hq' : 1 - q ≤ 2 * z / V) :
    |q / p ^ 2 - 1| ≤ 1024 * Ω ^ 2 * d / G ^ 2 := by
  have hg₀ : G / 2 ≤ g := by
    have he : (1 / 2 : ℝ) ≤ g / G := by linarith only [(abs_le.mp hg).1]
    linarith [(le_div_iff₀ hG).mp he]
  have hGV : G ^ 2 ≤ 16 * V := by
    have : (1 / 2 : ℝ) ^ 2 * (G / 2) ^ 2 ≤ b ^ 2 * g ^ 2 := by gcongr
    linarith
  have hp₀ : 1 / 2 ≤ p := by linarith
  have hp₂ : 1 / 4 ≤ p ^ 2 := by nlinarith
  have hp₂' : 0 < p ^ 2 := by linarith
  have hq₂ : |q - p ^ 2| ≤ 2 * z / V := by
    have hl : 2 * z ≤ 2 * z / V := le_div_self (by positivity) hV hV₁
    rw [abs_le]
    constructor <;> nlinarith
  rw [div_sub_one hp₂'.ne', abs_div, abs_of_pos hp₂']
  apply le_trans (div_le_div_of_nonneg_right hq₂ hp₂'.le)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : G ^ 2 ≤ 64 * (V * p ^ 2) := by nlinarith
  calc
    _ ≤ 2 * (8 * Ω ^ 2 * d) * (64 * (V * p ^ 2)) := by gcongr; exact mul_nonneg (by norm_num) (hz.trans hz')
    _ = _ := by ring

private theorem motion {L : ℕ} (hL : 1 ≤ L) {s β : ℝ≥0} (hs : 0 < (s : ℝ))
    (hsβ : s ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {R : ℝ → ℝ} {B : ℝ}
    (hR : ∀ b : ℝ≥0, b ≤ β → flowTime L s ≤ flowTime L b →
      DifferentiableWithinAt ℝ R (Ici 0) b ∧ |timeDeriv L R b| ≤ B) :
    |R β - R s| ≤ (flowTime L β - flowTime L s) * B := by
  rcases hsβ.eq_or_lt with rfl | h
  · simp
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd (x : ℝ) (hx : x ∈ Icc (s : ℝ) β) :
      DifferentiableAt ℝ R x ∧ |timeDeriv L R x| ≤ B ∧ 0 < flowG L x := by
    have hx₀ := hs.trans_le hx.1
    let b : ℝ≥0 := ⟨x, hx₀.le⟩
    have hb : b ≤ β := hx.2
    have hbc := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
    have hsb : s ≤ b := hx.1
    obtain ⟨hd, he⟩ := hR b hb (Auxiliary269.time_mono hsb (susceptibility_lt_top hbc).ne)
    exact ⟨hd.differentiableAt (Ici_mem_nhds hx₀), he, (flowG_flowV_bounds hL hbc).1⟩
  obtain ⟨x, hx, he⟩ := Auxiliary755.exists_mvt (f := R) hs (NNReal.coe_lt_coe.mpr h) hβ'
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).1)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).2.2)
  have ht := sub_nonneg.mpr (Auxiliary269.time_mono h.le (susceptibility_lt_top hβ).ne)
  rw [he, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hd x (Ioo_subset_Icc_self hx)).2.1 ht

private theorem terminal {c B G d x y : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hG : c * d ^ (0.287 : ℝ) ≤ G)
    (hi : |y - 1| ≤ 1024 * (d ^ (-(1 / 1000000 : ℝ))) ^ 2 * d / G ^ 2)
    (hm : |x - y| ≤ Real.log (1 / d) *
      (B * (d ^ (-(1 / 1000000 : ℝ))) ^ 4 * Real.sqrt d)) :
    |x - 1| ≤ (4 * B + 1024 / c ^ 2) * d ^ (1 / 32 : ℝ) := by
  apply (abs_sub_le x y 1).trans
  rw [add_mul]
  apply add_le_add
  · apply hm.trans
    have hl := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [one_div d, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at hl
    rw [one_div d]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le]
    calc
      _ = 4 * B * d ^ (-(1 / 4 : ℝ) + (-(1 / 1000000 : ℝ) * ↑(4 : ℕ)) + 1 / 2) := by
        rw [Real.rpow_add hd, Real.rpow_add hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)
  · apply hi.trans
    have hg : 0 < c * d ^ (0.287 : ℝ) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hg 2)
      (pow_le_pow_left₀ hg.le hG 2)).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le]
    calc
      _ = 1024 / c ^ 2 * d ^ ((-(1 / 1000000 : ℝ) * ↑(2 : ℕ) + 1) - 0.287 * ↑(2 : ℕ)) := by
        rw [Real.rpow_sub hd, Real.rpow_add_one hd.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)

private theorem cutoff {r Ω x : ℝ} (hΩ : 1 ≤ Ω) (hr : r ^ 2 ≤ 8 * Ω ^ 2)
    (hx : Ω ≤ x ^ (-(1 / 128 : ℝ))) : max 1 r ≤ 4 * x ^ (-(1 / 128 : ℝ)) := by
  have h : r ≤ 4 * Ω := by nlinarith
  exact max_le (by linarith) (by linarith)

end Auxiliary1202

open Auxiliary1202

set_option linter.unusedVariables false in
theorem marked_kernel_ratio_profile_of_inputs
    (h_marked_kernel_displacement_second_moment : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let m z := ‖latticeEuclid z‖ ^ 2 * markedKernel L β z
        Summable m ∧ (∑' z, m z) ≤ 4 * xiSqReal L β / flowV L β ∧
        ∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (markedKernel L β z : ℂ) • mFourier z θ) ∧
          0 ≤ 1 - (markedKernelHat L β θ).re ∧
          1 - (markedKernelHat L β θ).re ≤ 2 * torusFreqNorm θ ^ 2 * xiSqReal L β / flowV L β)
    (h_one_sub_phi_le : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
        1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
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
    (h_volume_marked_two_point_ratio_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let X := fourierMark θ
        let Z := normalizedVolume L β
        let D (j : ℕ) := finLift (attachRate L β j)
        let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
        let inner := clusterInner L β
        let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
        let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
        let q (b : ℝ) := (markedKernelHat L b.toNNReal θ).re
        let ratio (b : ℝ) := q b / phi L b.toNNReal θ ^ 2
        Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
        DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
        timeDeriv L ratio β = -vRate L β * ratio β + e₁ / phi L β θ ^ 2)
    (h_volume_marked_evolution_error_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let X := fourierMark θ
        let Z := normalizedVolume L β
        let D (j : ℕ) := finLift (attachRate L β j)
        let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
        let inner := clusterInner L β
        let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
        let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
        let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
        let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
        let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
          2 * (inner (ZX 2) (markResidual L β θ)).re
        Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
        Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
        Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
        |e₁| + |e₂| ≤ C * Real.sqrt (flowLambda L β))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let R (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
        Ω ^ (-2 : ℤ) / C ≤ phi L b θ ∧ |timeDeriv L R b| ≤ C * Ω ^ 4 * Real.sqrt d) ∧
    (∀ y : ℝ≥0, y ≤ β → flowTime L y = flowTime L β - H →
        |R y - 1| ≤ C * Ω ^ 2 * d / flowG L β ^ 2) ∧
    |R β - 1| ≤ C * d ^ (1 / 32 : ℝ) := by
  obtain ⟨P, hP, Lp, scalar⟩ :=
    h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨E, hE, Le, err⟩ := h_volume_marked_evolution_error_bound δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, _, -, W, hW, _, -, Lw, window⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  let A := 2 / c₀
  let D := max P Cop
  let F := max E Cmark
  let B := (20 + F * Real.sqrt A) * (2 * D) ^ 2
  let C := max (max (2 * D) B) (max 1024 (4 * B + 1024 / c ^ 2))
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := hP.trans_le (le_max_left _ _)
  have hF : 0 < F := hE.trans_le (le_max_left _ _)
  have hB : 0 < B := by unfold B; positivity
  have hDC : 2 * D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hiC : 1024 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have htC : 4 * B + 1024 / c ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let η := min (1 / 64) (min ((1 / A) ^ 2) ((1 / (4 * W)) ^ 2))
  obtain ⟨Ls, small⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < η by unfold η; positivity)
  refine ⟨C, hB.trans_le hBC, max (max Lp Le) (max Lw (max Ls 1)), ?_⟩
  intro L hL T hist op cyc β hβ hs ht d Ω H θ hf R
  obtain ⟨⟨hpL, heL⟩, hwL, hsL, hL₁⟩ := by
    simpa only [max_le_iff] using hL
  have hscalar := scalar L hpL T hist (Auxiliary1191.entry_sigma hL₁ hist)
  have herr := err L heL T hist
  obtain ⟨-, win, allb⟩ := window L hwL T hist
  obtain ⟨-, -, -, localScale, s, hsβ, hshalf, hst⟩ := win β hβ hs ht
  rw [one_mul] at hst
  have he0 := Auxiliary269.one_le_entryS0 hL₁
  have hβhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [he0, hs]
  obtain ⟨hb₀, -, -, hG, -⟩ := allb β hβ hβhalf ht
  obtain ⟨-, hd, hξ, -⟩ := Auxiliary269.stopped_facts hL₁ hβ hb₀
  change 0 < d at hd
  have hdη : d ≤ η := (Auxiliary269.lambda_le_of_stopped hL₁ hist hβ hs ht).2.trans (small L hsL hL₁)
  obtain ⟨hd₁, hΩ, hi, hε, hcut⟩ := small_scales hA hW hd hdη
  have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hsub (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have htime (b : ℝ≥0) (hb : b ≤ β) : flowTime L b ≤ flowTime L β :=
    Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne
  have half : entryS0 L / 2 ≤ flowTime L β - H := hshalf.trans_eq hst
  have data (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      flowLambda L b ≤ 2 * d ∧ |flowG L b / flowG L β - 1| ≤ 1 / 2 ∧
      (torusFreqNorm θ * corrLength L b) ^ 2 ≤
        8 * Ω ^ 2 * Real.exp (-(flowTime L β - flowTime L b)) := by
    obtain ⟨hl, hg, hx, -⟩ := localScale b hb (by rw [one_mul]; exact sub_le_comm.mp hw)
    exact ⟨hl, hg.trans hε, scale hξ hk hf hx hε⟩
  have start (y : ℝ≥0) (hy : y ≤ β) (hy' : flowTime L y = flowTime L β - H) :
      |R y - 1| ≤ 1024 * Ω ^ 2 * d / flowG L β ^ 2 := by
    have hyc := hsub y hy
    obtain ⟨-, hg, hz⟩ := data y hy hy'.ge
    have hex : Real.exp (-(flowTime L β - flowTime L y)) = d := by
      rw [hy', sub_sub_cancel, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / d),
        one_div, inv_inv]
    rw [hex, mul_pow, corrLength_sq] at hz
    obtain ⟨hy₀, -, -, -, hv, -⟩ := allb y hyc (half.trans hy'.ge) ((htime y hy).trans ht)
    obtain ⟨-, -, hV, hV₁⟩ := flowG_flowV_bounds hL₁ hyc
    obtain ⟨-, hq, hq'⟩ := (h_marked_kernel_displacement_second_moment L hL₁ y hyc).2.2 θ
    rw [mul_assoc 2] at hq'
    simp only [R, Real.toNNReal_coe]
    exact initial hV hV₁ (flowG_flowV_bounds hL₁ hβ).1 hy₀ hg hv
      (by rw [← corrLength_sq]; positivity) hz hi (h_one_sub_phi_le L hL₁ y hyc θ)
      (phi_bounds hL₁ hyc θ).2.1 hq hq'
  have along (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      Ω ^ (-2 : ℤ) / (2 * D) ≤ phi L b θ ∧ DifferentiableWithinAt ℝ R (Ici 0) b ∧
      |timeDeriv L R b| ≤ B * Ω ^ 4 * Real.sqrt d := by
    have hbc := hsub b hb
    have hhalf := half.trans hw
    have hbt := (htime b hb).trans ht
    obtain ⟨hl, -, hz⟩ := data b hb hw
    have hr : (torusFreqNorm θ * corrLength L b) ^ 2 ≤ 8 * Ω ^ 2 :=
      hz.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (htime b hb)))))
    have hbl := (Auxiliary269.stopped_facts hL₁ hbc (allb b hbc hhalf hbt).1).2.1
    have hpb := hist.1.2.2.2 (b : ℝ) b.coe_nonneg (by simpa using hbc) hhalf hbt
    have hv := rate hbl hl hδ hpb.2.1
    obtain ⟨-, -, hdiff, heq⟩ := h_volume_marked_two_point_ratio_flow L hL₁ b hbc θ
    simp only [Real.toNNReal_coe] at heq
    have hq := marked_bound hbc θ
    obtain ⟨-, -, hφ₀, hφ⟩ := phi_bounds hL₁ hbc θ
    have hpos := hφ₀.trans_le hφ
    have hD₂ : 0 < 2 * D := by positivity
    rcases le_total (entryS0 L) (flowTime L b) with hpost | hpre
    · have hx : flowLambda L b ≤ A * d :=
        hl.trans (mul_le_mul_of_nonneg_right (le_div_self (by norm_num) hc₀ hc₀₁) hd.le)
      obtain ⟨-, -, -, hlow, hup, -⟩ :=
        hscalar b hbc hpost hbt θ (cutoff hΩ hr (hcut _ hbl hx))
      obtain ⟨-, -, -, -, -, hsum⟩ := herr b hbc hpost hbt θ
      have he := (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
      obtain ⟨hp, he'⟩ := Auxiliary1202.profile hΩ hA hx hr hpos hlow hup he
        (le_max_left P Cop) (le_max_left E Cmark) hF.le
      exact ⟨hp, hdiff, Auxiliary1202.derivative hd hd₁ hΩ hD₂ hv hq hp he' heq⟩
    · have hj := (hist.2 b hbc hhalf hpre).2.1
      have hx : entryJ L ≤ A * d := by
        unfold A
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀, mul_comm (entryJ L)]
        exact hj.trans hl
      have hf' := cutoff hΩ hr (hcut _ (entryJ_pos hL₁) hx)
      have h32 : entryS0 L / 32 ≤ flowTime L b := by linarith only [he0, hhalf]
      obtain ⟨-, hlow, hup, -⟩ := (op b hbc h32 hpre).2.2.1 θ hf'
      obtain ⟨-, -, -, -, hsum⟩ := (cyc b hbc hhalf hpre).2.2.2.2.2.2.1 θ
      have he := (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
      obtain ⟨hp, he'⟩ := Auxiliary1202.profile hΩ hA hx hr hpos hlow hup he
        (le_max_right P Cop) (le_max_right E Cmark) hF.le
      exact ⟨hp, hdiff, Auxiliary1202.derivative hd hd₁ hΩ hD₂ hv hq hp he' heq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hw
    obtain ⟨hp, -, hu⟩ := along b hb hw
    refine ⟨le_trans ?_ hp, hu.trans ?_⟩
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDC
    · gcongr
  · intro y hy hy'
    apply (start y hy hy').trans
    gcongr
  · have hs₀ := (allb s (hsub s hsβ) hshalf ((htime s hsβ).trans ht)).1
    have hm := motion hL₁ (by linarith only [hs₀] : 0 < (s : ℝ)) hsβ hβ
      (R := R) (B := B * Ω ^ 4 * Real.sqrt d)
      (fun b hb hw => (along b hb (hst.ge.trans hw)).2)
    rw [hst, sub_sub_cancel] at hm
    exact (terminal hc hB hd hd₁ hG (start s hsβ hst) hm).trans
      (mul_le_mul_of_nonneg_right htC (by positivity))

end Z6

end
