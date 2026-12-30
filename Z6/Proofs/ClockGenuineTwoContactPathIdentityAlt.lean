module
public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockGenuineTwoContactPathIdentity
public import Z6.Proofs.ClockOrderedContactSwitchingAlt
public import Z6.Assembly.SwitchingLemma

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

public section
namespace Z6

/-- The genuine path uses the signed Fourier phase of the two endpoint volume marks, as in
cyc:tested-block. The derivative of the real Fourier transform equals the complex transform
derivative by symmetry. Positive β is required for the clock unit Gχ/aβ. -/
theorem clock_genuine_two_contact_path_identity
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (z : ℝ) (hz : 0 < z) (hzn : z ≤ clockScale L β) :
    let χ := chiReal L β
    let G := flowG L β
    let n := clockScale L β
    let graph := ContactGraph.path 2 false
    let a : Fin 3 → ℕ := ![1, 0, 1]
    let phase := fun (v : (i : Fin 3) → Fin (a i) → Site) =>
      mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ
    let component (part : ℂ → ℝ) :=
      exposureG L β graph (0 : Fin 3) a (fun η _ ℓ v =>
        ENNReal.ofReal (clockTest n z (pivotalDist (η (1 : Fin 3))
          (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1)) * ENNReal.ofReal (part (phase v)))
    let genuine := ((component Complex.re - component (fun w => -w.re) : ℝ) : ℂ) +
      Complex.I * ((component Complex.im - component (fun w => -w.im) : ℝ) : ℂ)
    let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
    let terms (x : Site) :=
      ((∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β : ℝ) : ℂ) *
        mFourier x θ
    let τhat (b : ℝ) := chiReal L b * phi L b.toNNReal θ
    let pathMass := exposureSum L β graph (0 : Fin 3)
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
    pathMass < ⊤ ∧
    (∀ x, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β)) ∧
    Summable terms ∧ DifferentiableAt ℝ τhat (β : ℝ) ∧
    (z : ℂ) ^ 2 * genuine =
      ((z * deriv τhat (β : ℝ) / (G * χ ^ 2) - phi L β θ : ℝ) : ℂ) +
        (∑' x, terms x) / (χ : ℂ) := by
  exact clock_genuine_two_contact_path_identity_of_inputs
    (fun L hL β hβ₀ => clock_ordered_contact_switching hL hβ₀)
    (fun L hL β hβ₀ hβ => switching_lemma hL hβ₀ hβ)
    L hL β hβ₀ hβ θ z hz hzn

end Z6
