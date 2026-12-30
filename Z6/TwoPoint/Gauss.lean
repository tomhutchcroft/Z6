module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Gauss.Long
public import Z6.TwoPoint.Gauss.Formulas
public import Z6.TwoPoint.Gauss.Inversion
public import Z6.TwoPoint.Gauss.Mesh

/-!
# Gauss: Gaussian integrals, the profiles and convolution

Statements on Euclidean space and on the lattice without percolation: a convolution bound for long
displacements, the heat kernel and its transforms, the profile `F`, and mesh sums.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:long`. -/
theorem longLeg (μ p : Pt → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : HasSum μ 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ μ x)
    (a B r D δ ℓ : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hD : 0 < D) (hd : 0 < δ) (hl : 0 < ℓ) (hw : WeakBound a B μ)
    (hdp : (∑' x, p x) ≤ δ)
    (hmax : ∀ x, r / 3 ≤ rad x → a * μ x ≤ D)
    (htail : (∑' x, if r / 3 ≤ rad x then μ x else 0) ≤ ℓ)
    (y : Pt) (hy : 2 * r / 3 ≤ rad y) :
    a * latticeConv p μ y ≤ D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ) ∧
    a * latticeConv μ μ y ≤ 2 * (1+B) * D^(3/4 : ℝ) * ℓ^(1/4 : ℝ) := by
  exact Gauss.longLeg_aux μ p hm hs hp a B r D δ ℓ ha hB hD hd hl hw hdp hmax htail y hy

/-- Source: `tp:gauss`. -/
theorem gaussianFormulas :
    (∀ d : ℝ, 0 < d → (∫ y : Vec, gauss d y) = 1 ∧
      (∀ y : Vec, invG d 0 y = (gauss d y : ℂ) ∧
        invG d 2 y = (smoothKernelH d ‖y‖ : ℂ)) ∧
      (∀ a : ℝ, 0 < a → ∀ y : Vec,
        (∫ u : Vec, gauss d u * gauss a (y-u)) =
          gauss (Real.sqrt (d^2+a^2)) y)) ∧
    (∫ u : Vec, profilePsi u ^ 4) / (2 * Real.pi)^6 = continuumC4 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Ioc (0 : ℝ) 1,
      (∫ u : Vec, (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * profilePsi u ^ 4) /
        (2 * Real.pi)^6 ≤ C * d^2 := by
  exact ⟨fun _ hd => ⟨Gauss.integral_gauss hd,
    fun y => ⟨Gauss.invG_zero hd y, Gauss.invG_two hd y⟩,
    fun _ ha y => Gauss.conv_gauss hd ha y⟩, Gauss.integral_psi_four, Gauss.error_psi_four⟩

/-- Source: `tp:heat`. -/
theorem heatInverse :
    profileF 0 = 3 / Real.pi^3 ∧ Continuous profileF ∧ (∀ z, 0 < profileF z) ∧
    AntitoneOn profileF (Ici 0) ∧ Tendsto profileF atTop (𝓝 0) ∧
    (∀ z : ℝ, 0 ≤ z → 2 * (∫ v in Ioi z, v^3 * kernelH v) = profileF z) ∧
    ContinuousOn kernelH (Ioi 0) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      TendstoUniformlyOn (fun d => smoothKernelH d) kernelH (𝓝[>] (0 : ℝ)) (Icc a b)) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℝ, 0 < r →
      kernelH r ≤ C / r^2 * Real.exp (-c*r) ∧ ∀ d ∈ Ioc (0 : ℝ) 1,
        0 < smoothKernelH d r ∧ smoothKernelH d r ≤ Real.exp (6*d^2) * kernelH r := by
  refine ⟨Gauss.profileF_zero, Gauss.continuous_profileF, Gauss.profileF_pos,
    Gauss.antitoneOn_profileF, Gauss.tendsto_profileF,
    fun _ hz => Gauss.inversion hz, Gauss.continuousOn_kernelH,
    fun _ _ ha _ => Gauss.tendstoUniformlyOn_smoothKernelH ha,
    18 / Real.pi ^ 3, 1, by positivity, one_pos, fun r hr => ⟨Gauss.kernelH_le hr, fun d _ =>
      ⟨Gauss.smoothKernelH_pos d hr, Gauss.smoothKernelH_le d hr⟩⟩⟩

/-- Source: `tp:mesh`. -/
theorem meshEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, d ∈ Ioc (0 : ℝ) 1 →
    (∀ h ∈ Ioc (0 : ℝ) d, ∀ f : Vec → ℝ,
      (f = gauss d ∨ ∃ b : Vec, f = fun x => gauss d x * gauss d (x + b)) →
      Summable (fun z : Pt => f (h • latticeEuclid z)) ∧
      |h^6 * (∑' z : Pt, f (h • latticeEuclid z)) - (∫ x, f x)| ≤ C*h/d^13) ∧
    (∀ D : ℝ, 1 ≤ D →
      (∫ u in {u : Vec | D < ‖u‖}, Real.exp (-(d^2) * ‖u‖^2 / 2)) ≤
        C / d^6 * Real.exp (-(d^2) * D^2 / 4)) := by
  exact Gauss.meshEstimate_aux

end Z6.TwoPoint
end
