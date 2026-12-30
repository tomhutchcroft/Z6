module

public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint.Translation
public import Z6.External.HausdorffYoung
public import Z6.External.YoungConvolution
public import TauCeti.Analysis.Convolution.Young
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Z6.Bridge.Law
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Two-point function, normalized transform, measures `ν` and `ω`, profile `ψ`

* `twoPoint L β x = τ(x) = P(0 ↔ x) = P(x ∈ K_0)`, and `normalizedTwoPoint = μ = τ/χ`.
* So `phiHat L β θ = μ̂(2πθ) = ∑_x μ(x) e^(2πiθ·x)` is `φ_k`, and it is real
  (`phiHat_eq_ofReal_phi`, from `τ(-x) = τ(x)`), with real part `phi`.
* `nuMeasure L β = ξ⁶ • volume` is `dν(k) = ξ⁶ dk/(2π)⁶` (`ξ = corrLength = √(ξ²)`).
* `profilePsi w = ψ(w) = 1/(1 + |w|²/12)` and `omegaMeasure = dw/((2π)⁶ C₄)` on `EuclideanSpace ℝ
(Fin 6)`.
* Scaled spatial norms `‖f‖_(p) = ξ^(6(1-1/p)) ‖f‖_(ℓ^p)`, Fourier norms under `ν` (`eLpNorm · q
  (nuMeasure L β)`), and the scaled Hausdorff–Young and lattice Young inequalities with constant
  1: `eLpNorm_tsum_smul_mFourier_nuMeasure_le`, `scaledNorm_mFourierCoeff_le`,
  `scaledNorm_convolution_le`.

Below `β_c` `μ` is summable with mass one (`tsum_normalizedTwoPoint`). Conventions off the carrier:
at `β ≥ β_c`, `χ = ∞`, `chiReal = 0`, so `μ = 0` and `φ = 0` in Lean (the paper does not define them
there); at `ξ = 0` (only `β = 0`) `ν = 0`, and the scaled inequalities still hold.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate Convolution

namespace Z6

/-! ### Definitions -/

/-- The two-point function `τ(x) = P(0 ↔ x)`. -/
noncomputable def twoPoint (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  percolationMeasure L β {ω | x ∈ cluster ω 0}

/-- The normalized two-point function `μ = τ/χ`. -/
noncomputable def normalizedTwoPoint (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ :=
  (twoPoint L β x).toReal / chiReal L β

/-- The normalized transform `φ_k = μ̂(k) = ∑_x μ(x) e^(ik·x)` at `k = 2πθ`, `θ ∈ (ℝ/ℤ)⁶`. -/
noncomputable def phiHat (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ

/-- The real value of `φ_k` (`phiHat` is real, `phiHat_eq_ofReal_phi`). -/
noncomputable def phi (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  (phiHat L β θ).re

/-- The correlation length `ξ = √(ξ²)`. -/
noncomputable def corrLength (L : ℕ) (β : ℝ≥0) : ℝ :=
  Real.sqrt (xiSqReal L β)

/-- The frequency measure `dν(k) = ξ⁶ dk/(2π)⁶` on the torus, in the variable `θ = k/(2π)`. -/
noncomputable def nuMeasure (L : ℕ) (β : ℝ≥0) : Measure (UnitAddTorus (Fin 6)) :=
  ENNReal.ofReal (corrLength L β ^ 6) • volume

/-- The continuum profile `ψ(w) = 1/(1 + |w|²/12)`. -/
noncomputable def profilePsi (w : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  1 / (1 + ‖w‖ ^ 2 / 12)

/-- The continuum measure `dω(w) = dw/((2π)⁶ C₄)`. -/
noncomputable def omegaMeasure : Measure (EuclideanSpace ℝ (Fin 6)) :=
  ENNReal.ofReal (1 / ((2 * Real.pi) ^ 6 * continuumC4)) • volume

/-- The scaled spatial norm `‖f‖_(p) = ξ^(6(1-1/p)) ‖f‖_(ℓ^p)`. -/
noncomputable def scaledNorm {E : Type*} [NormedAddCommGroup E] (L : ℕ) (β : ℝ≥0)
    (p : ℝ≥0∞) (f : (Fin 6 → ℤ) → E) : ℝ≥0∞ :=
  ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) * eLpNorm f p Measure.count

/-! ### The two-point function -/

theorem measurableSet_mem_cluster (x : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | x ∈ cluster ω 0} :=
  Bridge.measurable_cluster 0 (measurableSet_mem x)

instance isProbabilityMeasure_percolationMeasure (L : ℕ) (β : ℝ≥0) :
    IsProbabilityMeasure (percolationMeasure L β) := by
  unfold percolationMeasure
  infer_instance

theorem twoPoint_le_one (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : twoPoint L β x ≤ 1 :=
  prob_le_one

theorem twoPoint_ne_top (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : twoPoint L β x ≠ ⊤ :=
  measure_ne_top _ _

theorem twoPoint_eq_lintegral (L : ℕ) (β : ℝ≥0) (y : Fin 6 → ℤ) :
    twoPoint L β y = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | y ∈ A}.indicator 1 (cluster ω 0)
      ∂percolationMeasure L β := by
  classical
  rw [twoPoint, ← lintegral_indicator_one (measurableSet_mem_cluster y)]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- `χ = ∑_x τ(x)`. -/
theorem tsum_twoPoint (L : ℕ) (β : ℝ≥0) : ∑' x, twoPoint L β x = susceptibility L β := by
  have h : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) =
      ∑' x, {ω' : Bond → Bool | x ∈ cluster ω' 0}.indicator 1 ω := by
    intro ω
    classical
    rw [← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [susceptibility]
  simp_rw [h]
  rw [lintegral_tsum fun x => (measurable_one.indicator
    (measurableSet_mem_cluster x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_indicator_one (measurableSet_mem_cluster x), twoPoint]

/-- **Symmetry** `τ(-x) = τ(x)` (translation invariance and symmetry of connectivity). -/
theorem twoPoint_neg (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : twoPoint L β (-x) = twoPoint L β x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  have h := lintegral_cluster_add L β 0 x
    ({A : Set (Fin 6 → ℤ) | (0 : Fin 6 → ℤ) ∈ A}.indicator 1)
  rw [zero_add] at h
  calc ∫⁻ ω, {A : Set (Fin 6 → ℤ) | -x ∈ A}.indicator 1 (cluster ω 0) ∂percolationMeasure L β
      = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | (0 : Fin 6 → ℤ) ∈ A}.indicator 1 ((· + x) '' cluster ω 0)
          ∂percolationMeasure L β := by
        refine lintegral_congr fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.image_add_right,
          Set.mem_preimage, zero_add, Pi.one_apply]
    _ = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | (0 : Fin 6 → ℤ) ∈ A}.indicator 1 (cluster ω x)
          ∂percolationMeasure L β := h.symm
    _ = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | x ∈ A}.indicator 1 (cluster ω 0)
          ∂percolationMeasure L β := by
        refine lintegral_congr fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_cluster_comm ω x 0, Pi.one_apply]

theorem normalizedTwoPoint_nonneg (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    0 ≤ normalizedTwoPoint L β x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem normalizedTwoPoint_neg (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β (-x) = normalizedTwoPoint L β x := by
  rw [normalizedTwoPoint, normalizedTwoPoint, twoPoint_neg]

/-- `∑_x τ(x) = χ` for the real values, below `β_c`. -/
theorem summable_twoPoint_toReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable fun x => (twoPoint L β x).toReal :=
  ENNReal.summable_toReal (by rw [tsum_twoPoint]; exact (susceptibility_lt_top hβ).ne)

/-- `μ` is summable below `β_c`. -/
theorem summable_normalizedTwoPoint {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : Summable (normalizedTwoPoint L β) :=
  (summable_twoPoint_toReal hβ).div_const _

/-- **`μ` has mass one** below `β_c`. -/
theorem tsum_normalizedTwoPoint {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' x, normalizedTwoPoint L β x = 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  simp only [normalizedTwoPoint]
  rw [tsum_div_const, ← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint,
    ← chiReal_coe, div_self (chiReal_pos hβ').ne']

/-! ### The normalized transform -/

/-- `φ_k` is real: `conj φ_k = φ_k`. -/
theorem conj_phiHat (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    conj (phiHat L β θ) = phiHat L β θ := by
  rw [phiHat, Complex.conj_tsum]
  have h : ∀ x : Fin 6 → ℤ, conj ((normalizedTwoPoint L β x : ℂ) • mFourier x θ) =
      (normalizedTwoPoint L β (-x) : ℂ) • mFourier (-x) θ := by
    intro x
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg,
      normalizedTwoPoint_neg]
  simp_rw [h]
  exact (Equiv.neg (Fin 6 → ℤ)).tsum_eq fun x => (normalizedTwoPoint L β x : ℂ) • mFourier x θ

theorem phiHat_eq_ofReal_phi (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    phiHat L β θ = (phi L β θ : ℂ) :=
  (Complex.conj_eq_iff_re.1 (conj_phiHat L β θ)).symm

/-! ### The measures -/

theorem volume_univ_unitAddTorus : volume (Set.univ : Set (UnitAddTorus (Fin 6))) = 1 := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact measure_univ

theorem corrLength_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ corrLength L β :=
  Real.sqrt_nonneg _

theorem xiSqReal_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ xiSqReal L β :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem corrLength_sq (L : ℕ) (β : ℝ≥0) : corrLength L β ^ 2 = xiSqReal L β :=
  Real.sq_sqrt (xiSqReal_nonneg L β)

instance isProbabilityMeasure_volume_unitAddTorus :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 6))) :=
  ⟨volume_univ_unitAddTorus⟩

/-- The Haar probability measure of the torus is invariant under `θ ↦ -θ` (uniqueness of the
Haar probability measure on a compact group). -/
instance isNegInvariant_volume_unitAddTorus :
    (volume : Measure (UnitAddTorus (Fin 6))).IsNegInvariant := by
  constructor
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 6))).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, volume_univ_unitAddTorus]⟩
  have : (volume : Measure (UnitAddTorus (Fin 6))).neg.IsAddLeftInvariant :=
    ⟨fun g => by
      rw [show (g + ·) = (· + g) from funext fun x => add_comm g x]
      have : (volume : Measure (UnitAddTorus (Fin 6))).neg.IsAddRightInvariant :=
        Measure.neg.instIsAddRightInvariant
      exact map_add_right_eq_self _ g⟩
  have : (volume : Measure (UnitAddTorus (Fin 6))).neg.IsAddHaarMeasure := { }
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- `ν(𝕋⁶) = ξ⁶`. -/
theorem nuMeasure_univ (L : ℕ) (β : ℝ≥0) :
    nuMeasure L β Set.univ = ENNReal.ofReal (corrLength L β ^ 6) := by
  simp [nuMeasure]

instance isFiniteMeasure_nuMeasure (L : ℕ) (β : ℝ≥0) : IsFiniteMeasure (nuMeasure L β) :=
  ⟨by rw [nuMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Fourier norms under `ν`: `‖g‖_(q,ν) = ξ^(6/q) ‖g‖_(L^q)` for `ξ > 0`. -/
theorem eLpNorm_nuMeasure {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {F : Type*} [NormedAddCommGroup F] (g : UnitAddTorus (Fin 6) → F) (q : ℝ≥0∞) :
    eLpNorm g q (nuMeasure L β) =
      ENNReal.ofReal (corrLength L β ^ (6 * q.toReal⁻¹)) * eLpNorm g q volume := by
  rw [nuMeasure, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hξ 6)).ne',
    smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hξ.le 6) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hξ.le, one_div, ENNReal.toReal_inv]
  norm_num

/-! ### Scaled Hausdorff–Young and Young inequalities -/

theorem toReal_inv_add_toReal_inv {p q : ℝ≥0∞} [p.HolderConjugate q] :
    p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
  have h := ENNReal.HolderTriple.inv_add_inv_eq_inv p q 1
  rw [inv_one] at h
  have hp : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_self_add)
  have hq : q⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add hp hq, h,
    ENNReal.toReal_one]

theorem toReal_inv_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : p.toReal⁻¹ ≤ 1 := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · exact inv_le_one_of_one_le₀ (by
      simpa using ENNReal.toReal_mono hpt hp)

/-- **Scaled Hausdorff–Young**: `‖f̂‖_(q,ν) ≤ ‖f‖_(p)` for `1 ≤ p ≤ 2`, `1/p + 1/q = 1`, `f̂(θ) = ∑_x
f(x) e^(2πiθ·x)`. -/
theorem eLpNorm_tsum_smul_mFourier_nuMeasure_le (L : ℕ) (β : ℝ≥0)
    {f : (Fin 6 → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : p ≤ 2) :
    eLpNorm (fun θ => ∑' x, f x • mFourier x θ) q (nuMeasure L β) ≤ scaledNorm L β p f := by
  rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
  · rw [nuMeasure, ← h0]
    simp
  · rw [eLpNorm_nuMeasure hξ, scaledNorm]
    have hexp : 6 * q.toReal⁻¹ = 6 * (1 - p.toReal⁻¹) := by
      rw [← toReal_inv_add_toReal_inv (p := p) (q := q)]
      ring
    rw [hexp]
    gcongr
    exact eLpNorm_tsum_smul_mFourier_le hf hp

/-- **Scaled dual Hausdorff–Young**: `‖ǧ‖_(q) ≤ ‖g‖_(p,ν)` for the Fourier coefficients `ǧ(x) = ∫ g(θ)
e^(-2πiθ·x) dθ`, `1 ≤ p ≤ 2`, `1/p + 1/q = 1`. -/
theorem scaledNorm_mFourierCoeff_le (L : ℕ) (β : ℝ≥0) {g : UnitAddTorus (Fin 6) → ℂ}
    (hg : AEStronglyMeasurable g volume) {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp : p ≤ 2) :
    scaledNorm L β q (fun n => mFourierCoeff g n) ≤ eLpNorm g p (nuMeasure L β) := by
  have hexp : 6 * (1 - q.toReal⁻¹) = 6 * p.toReal⁻¹ := by
    rw [← toReal_inv_add_toReal_inv (p := p) (q := q)]
    ring
  rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
  · have h1p : 1 ≤ p := by
      have h := ENNReal.HolderTriple.inv_add_inv_eq_inv p q 1
      rw [inv_one] at h
      exact ENNReal.inv_le_one.1 (h ▸ le_self_add)
    have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
    have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1p).ne' hpt
    rw [scaledNorm, hexp, ← h0, Real.zero_rpow (by positivity)]
    simp
  · rw [eLpNorm_nuMeasure hξ, scaledNorm, hexp]
    gcongr
    exact eLpNorm_mFourierCoeff_le hg hp

/-- **Scaled Young inequality on `ℤ⁶`**: `‖f * g‖_(r) ≤ ‖f‖_(p) ‖g‖_(q)` for `1 ≤ p, q, r ≤ ∞`, `1 +
1/r = 1/p + 1/q`. -/
theorem scaledNorm_convolution_le (L : ℕ) (β : ℝ≥0) {𝕜 : Type*} [NormedField 𝕜]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    (f g : (Fin 6 → ℤ) → 𝕜) :
    scaledNorm L β r (fun x => ∑' y, f y * g (x - y)) ≤
      scaledNorm L β p f * scaledNorm L β q g := by
  have hinv : ∀ {s : ℝ≥0∞}, 1 ≤ s → s⁻¹ ≠ ⊤ := fun hs =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hs)
  have hreal : 1 + r.toReal⁻¹ = p.toReal⁻¹ + q.toReal⁻¹ := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (hinv hr), ENNReal.toReal_add (hinv hp) (hinv hq),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at this
  have hexp : 6 * (1 - r.toReal⁻¹) = 6 * (1 - p.toReal⁻¹) + 6 * (1 - q.toReal⁻¹) := by
    linarith
  have hpow : ENNReal.ofReal (corrLength L β ^ (6 * (1 - r.toReal⁻¹))) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - q.toReal⁻¹))) := by
    have h1 : 0 ≤ 6 * (1 - p.toReal⁻¹) := by linarith [toReal_inv_le_one hp]
    have h2 : 0 ≤ 6 * (1 - q.toReal⁻¹) := by linarith [toReal_inv_le_one hq]
    rw [hexp, Real.rpow_add_of_nonneg (corrLength_nonneg L β) h1 h2,
      ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _)]
  rw [scaledNorm, scaledNorm, scaledNorm, hpow]
  calc ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - q.toReal⁻¹))) *
        eLpNorm (fun x => ∑' y, f y * g (x - y)) r Measure.count
      ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - q.toReal⁻¹))) *
        (eLpNorm f p Measure.count * eLpNorm g q Measure.count) := by
        gcongr
        exact eLpNorm_convolution_le hp hq hr h f g
    _ = _ := by ring

end Z6

end
