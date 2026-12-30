module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The time derivative of the Fourier profile

The termwise one-sided derivative of the marked two-point sums (the box-to-lattice transfer for
this statement) is proved in `Z6.Proofs.PhiTimeDerivativeRayleighAux` from the fixed-set domain
derivative.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem phi_time_derivative_rayleigh_of_inputs
    (_h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
          ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
        phi L β θ)
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (_h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (_h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
      (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
  DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) (β : ℝ) ∧
  timeDeriv L (fun b : ℝ => phi L b.toNNReal θ) β =
    ((markRayleigh L β θ).re - 1) * phi L β θ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  obtain ⟨hs, hsig, hr⟩ := h_sigma_transform_eq_rayleigh L β hβ θ
  let d : ℝ := flowG L β * chiReal L β ^ 2
  have hd : 0 < d := mul_pos hG (sq_pos_of_pos hχ)
  have hdchi : d = derivWithin (chiReal L) (Ici 0) (β : ℝ) := by
    simp only [d, flowG]
    field_simp
  have hchi : HasDerivWithinAt (chiReal L) d (Ici 0) (β : ℝ) := by
    have h := Auxiliary825.hasDerivWithinAt_marked hL hβ (g := fun _ => (1 : ℝ)) (fun _ => by simp)
    have he : (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal *
        (fun _ : Auxiliary825.Site => (1 : ℝ)) z) = chiReal L := by
      funext t
      simp only [mul_one]
      rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L t.toNNReal), tsum_twoPoint, chiReal]
    rw [he] at h
    rw [hdchi, h.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
    exact h
  have hg : ∀ z : Auxiliary825.Site, ‖(mFourier z θ).re‖ ≤ 1 := fun z => Auxiliary23.abs_re_mFourier_le θ z
  have hF := Auxiliary825.hasDerivWithinAt_marked hL hβ hg
  have hpd (z : Auxiliary825.Site) : Auxiliary825.pointDeriv L β z = d * sigmaLaw L β z := by
    unfold sigmaLaw
    rw [Auxiliary825.pointDeriv_eq]
    simp only [d]
    field_simp
  have hs' : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) :=
    Summable.of_norm_bounded hs.norm fun z => by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ z)
  have hω : (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re =
      (markRayleigh L β θ).re * phi L β θ := by
    rw [hsig, hr]
    simp
  have hFd : ∑' z, Auxiliary825.pointDeriv L β z * (mFourier z θ).re =
      d * ((markRayleigh L β θ).re * phi L β θ) := by
    rw [← hω, Complex.re_tsum hs', ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [hpd, mul_assoc]
    simp
  rw [hFd] at hF
  have hsub : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
      continuous_const).mem_nhds (by simpa using hβ))
  have he (b : ℝ) (hbs : (b.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      phi L b.toNNReal θ = (∑' z, (twoPoint L b.toNNReal z).toReal * (mFourier z θ).re) /
        chiReal L b := by
    rw [Auxiliary23.phi_eq_tsum hbs, chiReal_coe]
    rfl
  have hAt : phi L β θ = (∑' z, (twoPoint L β z).toReal * (mFourier z θ).re) /
      chiReal L β := by
    simpa only [Real.toNNReal_coe] using he β (by simpa using hβ)
  have hval : (∑' z, (twoPoint L β z).toReal * (mFourier z θ).re) = phi L β θ * chiReal L β :=
    (div_eq_iff hχ.ne').mp hAt.symm
  have hd1 := hF.div hchi hχ.ne'
  have hd' : HasDerivWithinAt (fun b : ℝ => phi L b.toNNReal θ)
      (((d * ((markRayleigh L β θ).re * phi L β θ)) * chiReal L β -
        (phi L β θ * chiReal L β) * d) / chiReal L β ^ 2) (Ici 0) (β : ℝ) := by
    refine (hd1.congr_of_eventuallyEq (f₁ := fun b : ℝ => phi L b.toNNReal θ) ?_ ?_).congr_deriv ?_
    · filter_upwards [hsub] with b hbs using he b hbs
    · simp only [Pi.div_apply, Real.toNNReal_coe]
      exact hAt
    · simp only [Real.toNNReal_coe]
      rw [hval]
  refine ⟨hd'.differentiableWithinAt, ?_⟩
  rw [timeDeriv_eq _ β.coe_nonneg hb, hd'.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
  simp only [d]
  field_simp

end Z6
