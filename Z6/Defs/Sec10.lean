module

public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Statements.ISEMomentTransform
import Z6.Foundations.ContinuumIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# Definitions for spatial transport and cluster moment measures

The lattice frequency is `θ = k/(2π)` on the unit torus. The intensity `β` supplies the
observables at time `log χ(β)`. Cluster expectations use the per-site and volume-biased brackets.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal RealInnerProductSpace

namespace Z6

/-! ### Raw terms of the labelled generator -/

noncomputable def labelledPhasedClockH (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (φ : ℕ → ℂ) : ℂ :=
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
      ∑' x : {v : Fin 6 → ℤ // v ∉ F}, ∑' y : {v : Fin 6 → ℤ // v ∉ F},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            mFourier (y' - x') θ * (vertexDeficit L β F x x' y y' : ℂ)

/-- The logarithmic intensity derivative of `τ̂(k) = χ φ_k` on the indicated scaled ball, with the
nonnegative-intensity derivative convention of `flowG`. -/
noncomputable def logTwoPointFourierDeriv (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (_hθ : torusFreqNorm θ * corrLength L β ≤ 1) : ℝ :=
  derivWithin (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ)) (Set.Ici 0) β

/-- The configuration-level term `𝒥_x^F(f;y)` uses the clusters off `F`, excludes `K_x^F`, and keeps
the displacement from the appended-cluster mark to the second exterior mark. -/
noncomputable def labelledRootAttachment (L : ℕ) (β : ℝ≥0) (F : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (x y : {v : Fin 6 → ℤ // v ∉ F}) (f : (Fin 6 → ℤ) → ℂ) : ℂ :=
  finLift (fun A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clustersOff F ω ∧ C ≠ (A : Set (Fin 6 → ℤ))},
      ((mergeRate L (A : Set (Fin 6 → ℤ)) C).toReal : ℂ) *
        finLift (fun B => ∑ w ∈ B, ∑' y' : Fin 6 → ℤ,
          f (y' - w) * ((twoPointOff L β F y y').toReal -
            (twoPointOff L β (F ∪ A) y y').toReal : ℝ)) C) (clusterOff F ω x)

/-- The first-root attachment term `𝒜_x[f;φ]`, with an independent off-seed expectation and the
per-site seed bracket. Each contact contributes one factor of the bond rate. -/
noncomputable def labelledAttachmentX (L : ℕ) (β : ℝ≥0)
    (f : (Fin 6 → ℤ) → ℂ) (φ : ℕ → ℂ) : ℂ :=
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
      ∑' x : {v : Fin 6 → ℤ // v ∉ F}, ∑' y : {v : Fin 6 → ℤ // v ∉ F},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) *
          (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∫ ω', labelledRootAttachment L β F ω' x y f ∂percolationMeasure L β

/-- The second-root attachment term `𝒜_y[f;φ]`. Relabelling the pair of contacts and roots reverses
the displacement and preserves the separating-bond count. -/
noncomputable def labelledAttachmentY (L : ℕ) (β : ℝ≥0)
    (f : (Fin 6 → ℤ) → ℂ) (φ : ℕ → ℂ) : ℂ :=
  labelledAttachmentX L β (fun z => f (-z)) φ

/-- The domain-loss term `𝒟₊[f;φ]` takes the difference of the two contact contractions inside the
off-seed expectation under their merger rate, with no cycle-unit divisor.
Each vertex deficit uses the zero extension in its own deleted domain. -/
noncomputable def labelledDomainLoss (L : ℕ) (β : ℝ≥0)
    (f : (Fin 6 → ℤ) → ℂ) (φ : ℕ → ℂ) : ℂ :=
  let contracted (U : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) :=
    ∑' x : {v : Fin 6 → ℤ // v ∉ U}, ∑' y : {v : Fin 6 → ℤ // v ∉ U},
      (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
        ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
          f (y' - x') * (vertexDeficit L β U x x' y y' : ℂ)
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
      ∫ ω', (∑' C : clustersOff F ω', ((mergeRate L F C).toReal : ℂ) *
        finLift (fun A => contracted F b c - contracted (F ∪ A) b c) C) ∂percolationMeasure L β

/-- The internal-bond term `ℐ[f;φ]` weights the change in the clock test by the opening rate of each
closed unordered bond in the seed. The exterior displacement factor is unchanged. -/
noncomputable def labelledInternalOpening (L : ℕ) (β : ℝ≥0)
    (f : (Fin 6 → ℤ) → ℂ) (φ : ℕ → ℂ) : ℂ :=
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F,
      (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
        (bondRate L e : ℂ) *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) *
        ∑' x : {v : Fin 6 → ℤ // v ∉ F}, ∑' y : {v : Fin 6 → ℤ // v ∉ F},
          (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
            ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
              f (y' - x') * (vertexDeficit L β F x x' y y' : ℂ)

/-! ### Continuum cycle profiles -/

/-- The untested two-frequency cycle profile `c_R`. The seed arc carries `p`, the other carries `p+w`,
and the two exterior pendants contribute `ψ(w)²`. Use the normalized continuum measure. -/
noncomputable def twoFrequencyCycleProfile (R : ℕ) (_hR : 2 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  profilePsi w ^ 2 * ∫ p, profilePsi p ^ R * profilePsi (p + w) ^ 2 ∂omegaMeasure

private theorem continuous_profilePsi : Continuous profilePsi := by
  unfold profilePsi
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

private theorem profilePsi_nonneg (w : EuclideanSpace ℝ (Fin 6)) : 0 ≤ profilePsi w := by
  unfold profilePsi
  positivity

/-- The two-frequency integrand is integrable for every rank `R ≥ 2` and shift `w`. -/
theorem integrable_twoFrequencyCycleProfile (R : ℕ) (hR : 2 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) :
    Integrable (fun p => profilePsi p ^ R * profilePsi (p + w) ^ 2) omegaMeasure := by
  have hpow (r : ℕ) (hr : 3 < r) :
      Integrable (fun p : EuclideanSpace ℝ (Fin 6) => profilePsi p ^ r) := by
    simpa only [Real.rpow_natCast] using
      (continuum_integrals.1 (r : ℝ) (by exact_mod_cast hr)).1
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin 6) => (profilePsi p ^ R) ^ 2) := by
    simpa only [pow_mul] using hpow (R * 2) (by omega)
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin 6) => (profilePsi (p + w) ^ 2) ^ 2) := by
    simpa only [pow_mul] using (hpow (2 * 2) (by decide)).comp_add_right w
  have hp : Integrable (fun p => profilePsi p ^ R * profilePsi (p + w) ^ 2) := by
    refine ((h1.add h2).div_const 2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((continuous_profilePsi.pow R).mul
        ((continuous_profilePsi.comp (continuous_id.add continuous_const)).pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg (profilePsi_nonneg p) _) (pow_nonneg (profilePsi_nonneg (p + w)) _))]
      change profilePsi p ^ R * profilePsi (p + w) ^ 2 ≤
        ((profilePsi p ^ R) ^ 2 + (profilePsi (p + w) ^ 2) ^ 2) / 2
      nlinarith [sq_nonneg (profilePsi p ^ R - profilePsi (p + w) ^ 2)]
  exact hp.smul_measure ENNReal.ofReal_ne_top

/-- Auxiliary for: clk:two-frequency-profile, clk:spatial-profile.
The radial resolvent has a nonvanishing denominator on the closed unit interval. This covers the
real nonnegative parameters and a neighbourhood of the complex disk. -/
def F22.IsRadialClockParameter {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : Prop :=
  ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 + z * (r : 𝕜)) ≠ 0

/-- Nonnegative real part gives an admissible radial clock parameter. -/
theorem F22.isRadialClockParameter_of_re_nonneg {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : 0 ≤ RCLike.re z) : F22.IsRadialClockParameter z := by
  intro r hr h
  have hRe := congrArg RCLike.re h
  simp only [map_add, RCLike.one_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    mul_zero, sub_zero, map_zero] at hRe
  linarith [mul_nonneg hz hr.1]

private theorem continuousOn_radialClockKernel {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : F22.IsRadialClockParameter z) :
    ContinuousOn (fun r : ℝ => (1 + z * (r : 𝕜))⁻¹) (Set.Icc 0 1) :=
  (continuous_const.add (continuous_const.mul RCLike.continuous_ofReal)).continuousOn.inv₀ hz

/-- The tested profile `T_R(w,z)` multiplies the untested integrand by `g_z(ψ(p))` on the seed arc at
frequency `p`. The displacement phase between the exterior marks fixes the other arc `p+w`. -/
noncomputable def testedTwoFrequencyCycleProfile {𝕜 : Type*} [RCLike 𝕜] (R : ℕ) (_hR : 2 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) (z : 𝕜) (_hz : F22.IsRadialClockParameter z) : 𝕜 :=
  (↑(profilePsi w ^ 2) : 𝕜) * ∫ p,
    (↑(profilePsi p ^ R * profilePsi (p + w) ^ 2) : 𝕜) * (1 + z * (profilePsi p : 𝕜))⁻¹ ∂omegaMeasure

/-- The radial test preserves integrability throughout its domain. -/
theorem integrable_testedTwoFrequencyCycleProfile {𝕜 : Type*} [RCLike 𝕜] (R : ℕ) (hR : 2 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) {z : 𝕜} (hz : F22.IsRadialClockParameter z) :
    Integrable (fun p => (↑(profilePsi p ^ R * profilePsi (p + w) ^ 2) : 𝕜) *
      (1 + z * (profilePsi p : 𝕜))⁻¹) omegaMeasure := by
  have hψ (p : EuclideanSpace ℝ (Fin 6)) : profilePsi p ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨profilePsi_nonneg p, ?_⟩
    rw [profilePsi, one_div]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hk := continuousOn_radialClockKernel hz
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine ((integrable_twoFrequencyCycleProfile R hR w).mul_const M).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((RCLike.continuous_ofReal.comp ((continuous_profilePsi.pow R).mul
      ((continuous_profilePsi.comp (continuous_id.add continuous_const)).pow 2))).mul
      (hk.comp_continuous continuous_profilePsi hψ)).aestronglyMeasurable
  · have hp := mul_nonneg (pow_nonneg (profilePsi_nonneg p) R)
      (pow_nonneg (profilePsi_nonneg (p + w)) 2)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hM _ (hψ p)) hp

/-- The test at clock parameter zero gives the untested cycle profile. -/
theorem testedTwoFrequencyCycleProfile_zero {𝕜 : Type*} [RCLike 𝕜] (R : ℕ) (hR : 2 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) :
    testedTwoFrequencyCycleProfile R hR w (0 : 𝕜) (fun _ _ => by simp) =
      (twoFrequencyCycleProfile R hR w : 𝕜) := by
  simp only [testedTwoFrequencyCycleProfile, zero_mul, add_zero, inv_one, mul_one, integral_ofReal,
    twoFrequencyCycleProfile]
  rw [RCLike.ofReal_mul]

/-- The stationary spatial profile `X_*` averages `r(1+2r)g_z(r)` with density `3(1-r)²` on the unit
interval and divides by three. -/
noncomputable def stationarySpatialClockProfile {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜)
    (_hz : F22.IsRadialClockParameter z) : 𝕜 :=
  (∫ r in (0 : ℝ)..1, (↑(3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : 𝕜) *
    (1 + z * (r : 𝕜))⁻¹) / 3

/-- The stationary integrand is interval-integrable throughout the radial resolvent domain. -/
theorem intervalIntegrable_stationarySpatialClockProfile {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : F22.IsRadialClockParameter z) :
    IntervalIntegrable (fun r : ℝ => (↑(3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : 𝕜) *
      (1 + z * (r : 𝕜))⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hweight : Continuous (fun r : ℝ => 3 * (1 - r) ^ 2 * (r * (1 + 2 * r))) := by fun_prop
  exact (RCLike.continuous_ofReal.comp hweight).continuousOn.mul
    (continuousOn_radialClockKernel hz)

/-- The stationary profile has zero-clock value `3/20`. -/
theorem stationarySpatialClockProfile_zero {𝕜 : Type*} [RCLike 𝕜] :
    stationarySpatialClockProfile (0 : 𝕜) (fun _ _ => by simp) = 3 / 20 := by
  simp only [stationarySpatialClockProfile, zero_mul, add_zero, inv_one, mul_one,
    RCLike.intervalIntegral_ofReal]
  have h : (∫ r in (0 : ℝ)..1, (3 * (1 - r) ^ 2) * (r * (1 + 2 * r))) =
      ∫ r in (0 : ℝ)..1, 3 * r - 9 * r ^ 3 + 6 * r ^ 4 := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hval : (∫ r in (0 : ℝ)..1, (3 * (1 - r) ^ 2) * (r * (1 + 2 * r))) = 9 / 20 := by
    rw [h]
    simp (disch := apply Continuous.intervalIntegrable; fun_prop)
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul 3 (fun x : ℝ => x)]
    norm_num
  rw [hval]
  norm_num [RCLike.ofReal_ofNat]

/-- The discrepancy `x(t)` centers `X(t,0)` at `3/20`. -/
noncomputable def spatialClockDiscrepancy (L : ℕ) (β : ℝ≥0) : ℝ :=
  (∑' d, ‖latticeEuclid d‖ ^ 2 * lossQDisp L β d) / (cycleUnitU L β 2 * xiSqReal L β) -
    2 * (lossQ L β / cycleUnitU L β 2) - 3 / 20

/-! ### Marked transforms and trivalent trees -/

/-- The mark test `X_I(A)` is the product of the per-vertex Fourier marks times `Z_A^(|I|-1)`. On a
nonempty cluster this gives the single denominator `|A| ζ^(|I|-1)`. -/
noncomputable def markedClusterTest (L : ℕ) (β : ℝ≥0) {ι : Type*}
    (h : ι → UnitAddTorus (Fin 6)) (I : Finset ι) (_hI : I.Nonempty)
    (A : Finset (Fin 6 → ℤ)) : ℂ :=
  (normalizedVolume L β (A : Set (Fin 6 → ℤ)) : ℂ) ^ (I.card - 1) *
    ∏ i ∈ I, fourierMark (h i) (A : Set (Fin 6 → ℤ))

/-- The transform `𝓕_(n+2)` of a zero-sum frequency tuple. Label `0` is the rooted mark. The
volume-biased expectation of the test on the other `n+1` labels cancels the factor `1/|A|` in that
test, leaving the normalization `1/(χ ζ^n)`. -/
noncomputable def markedTransform (L : ℕ) (β : ℝ≥0) {n : ℕ}
    (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (_hh : ∑ i, h i = 0) : ℂ :=
  volumeBiasedComplex L β fun _ =>
    finLift (markedClusterTest L β (fun i : Fin (n + 1) => h i.succ)
      Finset.univ Finset.univ_nonempty)

/-- The trivalent trees with `n+2` labelled leaves. Its full leaf set represents the edge at leaf `0`. -/
noncomputable def trivalentTrees (n : ℕ) : Finset (Finset (Finset (Fin (n + 1)))) :=
  binaryHierarchies (n + 1)

/-- The frequency on the edge `A`, summed on the side away from leaf `0`. For a zero-sum tuple the
opposite side gives its negative. -/
noncomputable def trivalentEdgeFrequency {n : ℕ} (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6))
    (T : ↥(trivalentTrees n)) (A : ↥T.1) : EuclideanSpace ℝ (Fin 6) :=
  ∑ i ∈ (A : Finset (Fin (n + 1))), w i.succ

/-! ### Volume-biased cluster measure -/

/-- Auxiliary for: ise:biased-limit#biased-cluster-measure
The rescaled Euclidean frequency `w/ξ` is represented on the unit torus by `w/(2πξ)`. -/
noncomputable def F19.rescaledTorusFrequency (ξ : ℝ) (w : EuclideanSpace ℝ (Fin 6)) :
    UnitAddTorus (Fin 6) :=
  fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)

private theorem phase_rescaledTorusFrequency {ξ : ℝ} (hξ : 0 < ξ)
    (w : EuclideanSpace ℝ (Fin 6)) (x : Fin 6 → ℤ) :
    mFourier x (F19.rescaledTorusFrequency ξ w) =
      Complex.exp (↑⟪ξ⁻¹ • latticeEuclid x, w⟫ * Complex.I) := by
  simp only [mFourier, F19.rescaledTorusFrequency, ContinuousMap.coe_mk,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

noncomputable def biasedClusterMeasure (L : ℕ) (β : ℝ≥0) (_hξ : 0 < corrLength L β)
    (A : Finset (Fin 6 → ℤ)) : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) :=
  ⟨(zetaReal L β)⁻¹.toNNReal • (∑ x ∈ A, Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)),
    inferInstance⟩

/-- A single Fourier mark of the realized measure has the weight `|A|/ζ`. -/
theorem charFun_biasedClusterMeasure {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (A : Finset (Fin 6 → ℤ)) (w : EuclideanSpace ℝ (Fin 6)) :
    charFun (biasedClusterMeasure L β hξ A : Measure _) w =
      (normalizedVolume L β (A : Set (Fin 6 → ℤ)) : ℂ) *
        fourierMark (F19.rescaledTorusFrequency (corrLength L β) w) (A : Set (Fin 6 → ℤ)) := by
  have hzeta : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  simp only [biasedClusterMeasure, FiniteMeasure.toMeasure, charFun_apply,
    integral_smul_nnreal_measure]
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac eNorm_lt_top)]
  simp_rw [integral_dirac, ← phase_rescaledTorusFrequency hξ]
  rw [normalizedVolume, fourierMark,
    Finset.tsum_subtype' A (fun x => mFourier x (F19.rescaledTorusFrequency (corrLength L β) w))]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr hzeta.le), Complex.real_smul]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    have hz : (zetaReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzeta.ne'
    push_cast
    field_simp

/-- The law of `μ̂_χ` under the volume bias. -/
noncomputable def biasedClusterLaw (L : ℕ) (β : ℝ≥0) (hξ : 0 < corrLength L β) :
    Measure (FiniteMeasure (EuclideanSpace ℝ (Fin 6))) :=
  Measure.map (finLift (biasedClusterMeasure L β hξ) ∘ Prod.fst) (rootedLaw L β)

/-- The cluster measure depends measurably on its cluster through the countable finite sets. -/
theorem measurable_biasedClusterMeasure (L : ℕ) (β : ℝ≥0) (hξ : 0 < corrLength L β) :
    Measurable (finLift (biasedClusterMeasure L β hξ)) := by
  refine Measurable.measurable_of_countable_ne
    (measurable_const (a := (0 : FiniteMeasure (EuclideanSpace ℝ (Fin 6))))) ?_
  refine Set.Countable.ofPred_finite.mono fun A hA => ?_
  by_contra h
  exact hA (by simp [finLift, show ¬ A.Finite from h])

/-- The law of the volume-biased cluster measure is a probability measure below the threshold. -/
theorem isProbabilityMeasure_biasedClusterLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β) :
    IsProbabilityMeasure (biasedClusterLaw L β hξ) := by
  rw [biasedClusterLaw, Measure.isProbabilityMeasure_map_iff
    ((measurable_biasedClusterMeasure L β hξ).comp measurable_fst).aemeasurable]
  exact isProbabilityMeasure_rootedLaw hβ

theorem lintegral_biasedClusterLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (f : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ m, f m ∂biasedClusterLaw L β hξ =
      volumeBiased L β (fun A => f (finLift (biasedClusterMeasure L β hξ) A)) := by
  rw [biasedClusterLaw, lintegral_map hf
    ((measurable_biasedClusterMeasure L β hξ).comp measurable_fst),
    lintegral_rootedLaw_eq_volumeBiased hβ]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  simp only [Function.comp_apply, ENNReal.tsum_set_const, ← mul_assoc,
    ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

private theorem biasedClusterLaw_eq_map {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β) :
    biasedClusterLaw L β hξ = (susceptibility L β)⁻¹ •
      ((percolationMeasure L β).withDensity (fun ω => (cluster ω 0).encard)).map
        (finLift (biasedClusterMeasure L β hξ) ∘ (cluster · 0)) := by
  have hmap := (measurable_biasedClusterMeasure L β hξ).comp (Bridge.measurable_cluster 0)
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_biasedClusterLaw hβ hξ _ (measurable_one.indicator hs),
    smul_apply, Measure.map_apply hmap hs, withDensity_apply _ (hmap hs), volumeBiased,
    ← lintegral_indicator (hmap hs), div_eq_mul_inv, mul_comm]
  congr 1
  refine lintegral_congr fun ω => ?_
  by_cases hm : finLift (biasedClusterMeasure L β hξ) (cluster ω 0) ∈ s <;>
    simp [hm]

/-- Complex integrals of the law are the corresponding volume-biased cluster averages. -/
theorem integral_biasedClusterLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (f : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) → ℂ) (hf : Measurable f) :
    ∫ m, f m ∂biasedClusterLaw L β hξ =
      volumeBiasedComplex L β (fun _ A => f (finLift (biasedClusterMeasure L β hξ) A)) := by
  have hmap := (measurable_biasedClusterMeasure L β hξ).comp (Bridge.measurable_cluster 0)
  rw [biasedClusterLaw_eq_map hβ hξ, integral_smul_measure,
    integral_map_of_stronglyMeasurable hmap hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_encard_cluster
      ((ae_encard_cluster_ne_top hβ).mono fun _ h => h.lt_top),
    volumeBiasedComplex, ENNReal.toReal_inv, ← chiReal_coe, Complex.real_smul, div_eq_inv_mul]
  push_cast
  simp only [Complex.real_smul, Function.comp_apply]

/-- The moment transform in terms of `𝓕_(j+2)`. Use `w_i/(2πξ)` for the free moment frequencies, one
final zero mark for the volume bias, and the negative of their sum at the root. -/
noncomputable def biasedClusterMomentTransform (L : ℕ) (β : ℝ≥0) (_hξ : 0 < corrLength L β)
    {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6)) : ℂ :=
  let h : Fin (j + 1) → UnitAddTorus (Fin 6) :=
    Fin.snoc (fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)) 0
  markedTransform L β (Fin.cons (-∑ i, h i) h) (by rw [Fin.sum_univ_succ]; simp)

private theorem fourierMark_zero_finite {A : Finset (Fin 6 → ℤ)} (hA : A.Nonempty) :
    fourierMark 0 (A : Set (Fin 6 → ℤ)) = 1 := by
  have hcard : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [fourierMark, Finset.tsum_subtype' A (fun x => mFourier x 0)]
  simp [mFourier, Set.encard_coe_eq_coe_finsetCard, hcard]

/-- At zero frequency the transform is the volume-biased normalized volume moment. -/
theorem markedTransform_zero {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    markedTransform L β (fun _ : Fin (n + 2) => 0) (by simp) =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A ^ n) : ℂ) := by
  rw [← volumeBiasedComplex_ofReal, markedTransform, volumeBiasedComplex, volumeBiasedComplex]
  congr 1
  refine integral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  have hfin := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 h)
  have hA : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
  simp only [finLift, dite_eq_left hfin, markedClusterTest, fourierMark_zero_finite hA,
    Finset.prod_const_one, mul_one, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  simp

/-- At order three, the volume normalization fixes the zero-frequency value at one. -/
theorem markedTransform_three_zero {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    markedTransform L β (fun _ : Fin 3 => 0) (by simp) = 1 := by
  simpa [volumeBiasedReal_normalizedVolume hβ] using markedTransform_zero hβ 1

private theorem markedClusterTest_snoc_eq_prod_charFun {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6))
    {A : Finset (Fin 6 → ℤ)} (hA : A.Nonempty) :
    markedClusterTest L β (Fin.snoc (fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)) 0)
      Finset.univ Finset.univ_nonempty A =
        ∏ i, charFun (biasedClusterMeasure L β hξ A : Measure _) (w i) := by
  rw [markedClusterTest, Fin.prod_univ_castSucc]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Fin.snoc_castSucc,
    Fin.snoc_last, fourierMark_zero_finite hA, mul_one, charFun_biasedClusterMeasure hβ hξ,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- The last zero-frequency mark turns the rooted transform into the volume-biased expectation
of the product of the realized cluster's characteristic functions. -/
theorem biasedClusterMomentTransform_eq_volumeBiased {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6)) :
    biasedClusterMomentTransform L β hξ w =
      volumeBiasedComplex L β (fun _ => finLift fun A =>
        ∏ i, charFun (biasedClusterMeasure L β hξ A : Measure _) (w i)) := by
  simp only [biasedClusterMomentTransform, markedTransform, Fin.cons_succ, volumeBiasedComplex]
  congr 1
  refine integral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  have hfin := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 h)
  have hA : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
  simp only [finLift, dite_eq_left hfin, markedClusterTest_snoc_eq_prod_charFun hβ hξ w hA]

private theorem measurable_finiteMeasure_integral_real (f : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hf : Measurable f) (hint : ∀ m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)),
      Integrable f (m : Measure (EuclideanSpace ℝ (Fin 6)))) :
    Measurable fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) => ∫ x, f x ∂(m : Measure _) := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _)]
  exact Measurable.sub
    ((Measure.measurable_lintegral hf.ennreal_ofReal).comp measurable_subtype_coe).ennreal_toReal
    ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp measurable_subtype_coe).ennreal_toReal

private theorem measurable_finiteMeasure_charFun (w : EuclideanSpace ℝ (Fin 6)) :
    Measurable fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) => charFun (m : Measure _) w := by
  let f := BoundedContinuousFunction.innerProbChar w
  have hint (m : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) := f.integrable (m : Measure _)
  apply measurable_of_re_im
  · have hre (m : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) :
        RCLike.re (charFun (m : Measure _) w) = ∫ x, (f x).re ∂(m : Measure _) := by
      rw [charFun_eq_integral_innerProbChar]
      exact (integral_re (hint m)).symm
    simp_rw [hre]
    exact measurable_finiteMeasure_integral_real _
      (Complex.continuous_re.measurable.comp f.continuous.measurable) (fun m => (hint m).re)
  · have him (m : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) :
        RCLike.im (charFun (m : Measure _) w) = ∫ x, (f x).im ∂(m : Measure _) := by
      rw [charFun_eq_integral_innerProbChar]
      exact (integral_im (hint m)).symm
    simp_rw [him]
    exact measurable_finiteMeasure_integral_real _
      (Complex.continuous_im.measurable.comp f.continuous.measurable) (fun m => (hint m).im)

/-- The moment transform of the law, in the same product-of-characteristic-functions convention
as `IsISELaw`. -/
theorem integral_charFun_biasedClusterLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6)) :
    (∫ m, ∏ i, charFun (m : Measure _) (w i) ∂biasedClusterLaw L β hξ) =
      biasedClusterMomentTransform L β hξ w := by
  rw [integral_biasedClusterLaw hβ hξ _
    (Finset.measurable_fun_prod _ fun i _ => measurable_finiteMeasure_charFun (w i)),
    biasedClusterMomentTransform_eq_volumeBiased hβ]
  unfold volumeBiasedComplex
  congr 1
  refine integral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  have hfin := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 h)
  simp only [finLift, dite_eq_left hfin]

end Z6

end
