module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Scalar Fourier profile comparison

Conditional on the reciprocal estimate, the attachment-ratio estimate and the joining-pair
transform. The only extra input is the smallness of the coupling `d = λ`, which comes from the
entry value and the monotonicity of `λ` on the stopped history.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary460

private theorem pow_bounds {d R : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR : 1 ≤ R)
    (hRd : R ≤ 4 * d ^ (-(1 / 128 : ℝ))) :
    R ^ 2 * Real.sqrt d ≤ 16 * d ^ (1 / 4 : ℝ) ∧
    R ^ 4 * Real.sqrt d ≤ 256 * d ^ (1 / 4 : ℝ) ∧
    R ^ 4 * d * Real.log (1 / d) ≤ 16384 * d ^ (1 / 4 : ℝ) := by
  have hR0 : 0 ≤ R := by linarith
  have hp : ∀ n : ℕ, R ^ n ≤ 4 ^ n * d ^ (-(n / 128 : ℝ)) := by
    intro n
    calc R ^ n ≤ (4 * d ^ (-(1 / 128 : ℝ))) ^ n := pow_le_pow_left₀ hR0 hRd n
      _ = 4 ^ n * d ^ (-(n / 128 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (d ^ (-(1 / 128 : ℝ))) n, ← Real.rpow_mul hd.le]
        congr 2
        ring
  have hs : Real.sqrt d = d ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow d
  have hmono : ∀ e : ℝ, 1 / 4 ≤ e → d ^ e ≤ d ^ (1 / 4 : ℝ) := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge hd hd1 he
  refine ⟨?_, ?_, ?_⟩
  · calc R ^ 2 * Real.sqrt d ≤ (4 ^ 2 * d ^ (-((2 : ℕ) / 128 : ℝ))) * d ^ (1 / 2 : ℝ) := by
          rw [hs]; exact mul_le_mul_of_nonneg_right (hp 2) (by positivity)
      _ = 16 * d ^ (-((2 : ℕ) / 128 : ℝ) + 1 / 2) := by
          rw [Real.rpow_add hd]; ring
      _ ≤ 16 * d ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_left (hmono _ (by push_cast; norm_num)) (by norm_num)
  · calc R ^ 4 * Real.sqrt d ≤ (4 ^ 4 * d ^ (-((4 : ℕ) / 128 : ℝ))) * d ^ (1 / 2 : ℝ) := by
          rw [hs]; exact mul_le_mul_of_nonneg_right (hp 4) (by positivity)
      _ = 256 * d ^ (-((4 : ℕ) / 128 : ℝ) + 1 / 2) := by
          rw [Real.rpow_add hd]; ring
      _ ≤ 256 * d ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_left (hmono _ (by push_cast; norm_num)) (by norm_num)
  · have hlog : Real.log (1 / d) ≤ 64 * d ^ (-(1 / 64 : ℝ)) := by
      have h := Real.log_le_rpow_div (one_div_nonneg.mpr hd.le) (by norm_num : (0 : ℝ) < 1 / 64)
      rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
      simpa [mul_comm] using h
    have hl0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd hd1)
    calc R ^ 4 * d * Real.log (1 / d)
        ≤ ((4 ^ 4 * d ^ (-((4 : ℕ) / 128 : ℝ))) * d) * (64 * d ^ (-(1 / 64 : ℝ))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (hp 4) hd.le) hlog hl0 (by positivity)
      _ = 16384 * d ^ (-((4 : ℕ) / 128 : ℝ) + 1 + -(1 / 64 : ℝ)) := by
          rw [Real.rpow_add hd, Real.rpow_add hd, Real.rpow_one]; ring
      _ ≤ 16384 * d ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_left (hmono _ (by push_cast; norm_num)) (by norm_num)

private theorem rpow_quarter_le {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (h : d ≤ ε ^ 4) :
    d ^ (1 / 4 : ℝ) ≤ ε := by
  calc d ^ (1 / 4 : ℝ) ≤ (ε ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hd.le h (by norm_num)
    _ = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num

private theorem sigma_transform_real (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re : ℂ) =
      ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ := by
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  have h (z : Fin 6 → ℤ) : conj ((sigmaLaw L β z : ℂ) • mFourier z θ) =
      (sigmaLaw L β (-z) : ℂ) • mFourier (-z) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg]
    simp only [sigmaLaw, twoPoint_neg]
  simp_rw [h]
  exact (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ)

private theorem psi_eq (x : ℝ) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) x)) = (1 + x ^ 2 / 12)⁻¹ := by
  have h : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ = |x| := by
    simp
  change 1 / (1 + ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ ^ 2 / 12) = _
  rw [h, sq_abs, one_div]

end Auxiliary460

theorem scalar_fourier_profile_comparison_of_inputs
    (h_scalar_fourier_reciprocal_estimate : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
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
        let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
        |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d)
    (h_scalar_fourier_attachment_ratio_estimate : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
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
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d))
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ) :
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
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ := by
  obtain ⟨C1, hC1, N1, H1⟩ := h_scalar_fourier_reciprocal_estimate δ M c₀ K K' hδ hc₀ hc₀₁ Cσ
  obtain ⟨C2, hC2, N2, H2⟩ := h_scalar_fourier_attachment_ratio_estimate δ M c₀ K K' hδ hc₀ hc₀₁ Cσ
  set ε : ℝ := min 1 (min (1 / (384 * C1)) (1 / (32768 * C2))) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ 1 / (384 * C1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / (32768 * C2) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N3, H3⟩ := Auxiliary269.exists_entryJ_small hc₀ (pow_pos hε 4)
  refine ⟨max C1 (max C2 3), by positivity, max (max N1 N2) (max N3 1), ?_⟩
  intro L hL T hist hσ β hβ h₀ hT θ d R hRle ω a ρ ψ
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL1, hL2⟩, hL3, hL4⟩ := hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβhalf, hdle⟩ := Auxiliary269.lambda_le_of_stopped hL4 hist hβ h₀ hT
  have hd : 0 < d := flowLambda_pos hL4 (by linarith) hβ'
  have hdε : d ≤ ε ^ 4 := hdle.trans (H3 L hL3 hL4)
  have hd1 : d ≤ 1 := hdε.trans (pow_le_one₀ hε.le hε1)
  have hq := Auxiliary460.rpow_quarter_le hd hε hdε
  have hR1 : 1 ≤ R := le_max_left _ _
  obtain ⟨hb2, hb4, hb5⟩ := Auxiliary460.pow_bounds hd hd1 hR1 hRle
  have e1 : |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C1 * R ^ 4 * Real.sqrt d :=
    H1 L hL1 T hist hσ β hβ h₀ hT θ hRle
  obtain ⟨e2s, e2⟩ : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      |a β - 1| ≤ C2 * R ^ 4 * d * Real.log (1 / d) :=
    H2 L hL2 T hist hσ β hβ h₀ hT θ hRle
  have hx0 : 0 ≤ torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm corrLength; positivity
  have hP : R ^ 2 / 12 ≤ 1 + ρ β := by
    have hρ : ρ β = (torusFreqNorm θ * corrLength L β) ^ 2 / 12 := rfl
    have hR2 : R ^ 2 ≤ 1 + (torusFreqNorm θ * corrLength L β) ^ 2 := by
      rcases le_total 1 (torusFreqNorm θ * corrLength L β) with h | h
      · have : R = torusFreqNorm θ * corrLength L β := max_eq_right h
        rw [this]; linarith [sq_nonneg (torusFreqNorm θ * corrLength L β)]
      · have : R = 1 := max_eq_left h
        rw [this]; linarith [sq_nonneg (torusFreqNorm θ * corrLength L β)]
    rw [hρ]; linarith [sq_nonneg (torusFreqNorm θ * corrLength L β)]
  have hk1 : 16 * C1 * ε ≤ 1 / 24 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 384 * C1)).mp hε2
    linarith
  have hk2 : 16384 * C2 * ε ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32768 * C2)).mp hε3
    linarith
  have hE1 : C1 * R ^ 4 * Real.sqrt d ≤ R ^ 2 / 24 := by
    calc C1 * R ^ 4 * Real.sqrt d = C1 * R ^ 2 * (R ^ 2 * Real.sqrt d) := by ring
      _ ≤ C1 * R ^ 2 * (16 * ε) :=
          mul_le_mul_of_nonneg_left (hb2.trans (by linarith)) (by positivity)
      _ = R ^ 2 * (16 * C1 * ε) := by ring
      _ ≤ R ^ 2 * (1 / 24) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = R ^ 2 / 24 := by ring
  have hE2 : C2 * R ^ 4 * d * Real.log (1 / d) ≤ 1 / 2 := by
    calc C2 * R ^ 4 * d * Real.log (1 / d) = C2 * (R ^ 4 * d * Real.log (1 / d)) := by ring
      _ ≤ C2 * (16384 * ε) :=
          mul_le_mul_of_nonneg_left (hb5.trans (by linarith)) hC2.le
      _ = 16384 * C2 * ε := by ring
      _ ≤ 1 / 2 := hk2
  have hPpos : 0 < 1 + ρ β := by
    have : 0 ≤ ρ β := by
      show 0 ≤ (torusFreqNorm θ * corrLength L β) ^ 2 / 12
      positivity
    linarith
  obtain ⟨e1l, e1u⟩ := abs_le.mp e1
  have hu_lo : (1 + ρ β) / 2 ≤ (phi L β θ)⁻¹ := by linarith [sq_nonneg R]
  have hu_hi : (phi L β θ)⁻¹ ≤ 3 * (1 + ρ β) / 2 := by linarith [sq_nonneg R]
  have hupos : 0 < (phi L β θ)⁻¹ := lt_of_lt_of_le (by positivity) hu_lo
  have hφpos : 0 < phi L β θ := inv_pos.mp hupos
  have hψ : ψ θ = (1 + ρ β)⁻¹ := Auxiliary460.psi_eq _
  have hφ_hi : phi L β θ ≤ 2 * (1 + ρ β)⁻¹ := by
    have := inv_anti₀ (by positivity) hu_lo
    rw [inv_inv] at this
    calc phi L β θ ≤ ((1 + ρ β) / 2)⁻¹ := this
      _ = 2 * (1 + ρ β)⁻¹ := by field_simp
  have hφ_lo : 2 / 3 * (1 + ρ β)⁻¹ ≤ phi L β θ := by
    have := inv_anti₀ hupos hu_hi
    rw [inv_inv] at this
    calc 2 / 3 * (1 + ρ β)⁻¹ = (3 * (1 + ρ β) / 2)⁻¹ := by field_simp
      _ ≤ phi L β θ := this
  have hC1C : C1 ≤ max C1 (max C2 3) := le_max_left _ _
  have hC2C : C2 ≤ max C1 (max C2 3) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3C : 3 ≤ max C1 (max C2 3) := (le_max_right _ _).trans (le_max_right _ _)
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd hd1)
  have hψ0 : 0 < ψ θ := by rw [hψ]; positivity
  have hae : |a β| ≤ 3 / 2 := by
    have := abs_le.mp (e2.trans hE2)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (e2.trans hE2)).1, (abs_le.mp (e2.trans hE2)).2]
  obtain ⟨-, hω, hr⟩ := h_sigma_transform_eq_rayleigh L β hβ θ
  have hreal := Auxiliary460.sigma_transform_real L β θ
  have hφc : (phi L β θ : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have ha : a β * phi L β θ ^ 2 = ω β := by
    change ω β / phi L (β : ℝ).toNNReal θ ^ 2 * phi L β θ ^ 2 = ω β
    rw [Real.toNNReal_coe]
    field_simp
  have hmr : markRayleigh L β θ = ((a β * phi L β θ : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hφc
    rw [← hr, ← hω, ← hreal, ← Complex.ofReal_mul]
    exact_mod_cast (by linear_combination -ha : ω β = a β * phi L β θ * phi L β θ)
  have hray : ‖markRayleigh L β θ‖ ≤ 3 * ψ θ := by
    rw [hmr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφpos]
    calc |a β| * phi L β θ ≤ 3 / 2 * phi L β θ :=
          mul_le_mul_of_nonneg_right hae hφpos.le
      _ ≤ 3 / 2 * (2 * ψ θ) := by rw [hψ]; linarith
      _ = 3 * ψ θ := by ring
  refine ⟨e2s, e1.trans ?_, e2.trans ?_, ?_, ?_, hray.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1C (by positivity))
      (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2C (by positivity)) hd.le) hlog
  · calc ψ θ / max C1 (max C2 3) ≤ ψ θ / 3 :=
          div_le_div_of_nonneg_left hψ0.le (by norm_num) hC3C
      _ ≤ phi L β θ := by rw [hψ]; linarith [inv_pos.mpr hPpos]
  · calc phi L β θ ≤ 2 * ψ θ := by rw [hψ]; exact hφ_hi
      _ ≤ max C1 (max C2 3) * ψ θ := by nlinarith
  · exact mul_le_mul_of_nonneg_right hC3C hψ0.le

end Z6

end
