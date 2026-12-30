module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-! # Signs of the labelled clock attachment, domain-loss and internal-opening terms -/

public section

namespace Z6

/-- Include absolute finiteness of the defining sums and expectations for arbitrary tests. The
vertex-resolved loss compares zero-extended kernels with their own deleted domains. The
internal-opening sign uses an antitone test because opening a seed bond cannot increase the
pivotal distance. -/
theorem labelled_clock_attachment_domain_and_internal_signs
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (hφ : ∀ n, 0 ≤ φ n) :
    let μ := percolationMeasure L β
    let vertexMass (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (weight (y' - x') * vertexDeficit L β U x x' y y')
    let contact (U : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          vertexMass U x y weight
    let attach (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
        (x y : {z : Fin 6 → ℤ // z ∉ F}) (weight : (Fin 6 → ℤ) → ℝ) : ℝ≥0∞ :=
      let A := clusterOff F ω x
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clustersOff F ω ∧ C ≠ A},
        mergeRate L A C * ∑' w : C.val, ∑' y' : Fin 6 → ℤ,
          ENNReal.ofReal (weight (y' - w.val)) * twoPointOff L β F y y'
    let attachMass (weight : (Fin 6 → ℤ) → ℝ) :=
      rootBracket L β (fun ω A => finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
          ∑' x : {z : Fin 6 → ℤ // z ∉ F}, ∑' y : {z : Fin 6 → ℤ // z ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω', attach F ω' x y weight ∂μ) A)
    let lossMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
        ∫⁻ ω', ∑' C : clustersOff F ω',
          mergeRate L F C * finLift (fun D => contact F b c f + contact (F ∪ D) b c f) C ∂μ) A)
    let openingMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, contact F b c f *
        ∑' e : {e : Bond // ω e = false ∧ ∀ z ∈ e.1, z ∈ F},
          ENNReal.ofReal (bondRate L e *
            |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)|)) A)
    (∀ U x y, vertexMass U x y f < ⊤) →
    attachMass f < ⊤ → attachMass (fun z => f (-z)) < ⊤ → lossMass < ⊤ →
    let F : (Fin 6 → ℤ) → ℂ := fun z => (f z : ℂ)
    let Φ : ℕ → ℂ := fun n => (φ n : ℂ)
    0 ≤ (labelledAttachmentX L β F Φ).re ∧
    0 ≤ (labelledAttachmentY L β F Φ).re ∧
    0 ≤ (labelledDomainLoss L β F Φ).re ∧
    (Antitone φ → openingMass < ⊤ → 0 ≤ (labelledInternalOpening L β F Φ).re) := by
  exact labelled_clock_attachment_domain_and_internal_signs_of_inputs
    (fun L β hβ U U' hUU' =>
      exterior_deficits_nonneg_and_domain_order L β hβ U U' hUU')
    L β hβ f φ hf hφ

end Z6
