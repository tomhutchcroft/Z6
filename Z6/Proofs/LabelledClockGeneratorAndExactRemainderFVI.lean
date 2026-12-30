module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

/-!
# Labelled clock generator and exact remainder

The target is the one-point case of the integrated lattice identity: apply the lattice identity
with both endpoints equal to the intensity, then identify the remainder and the logarithmic
derivative.
-/

open Filter MeasureTheory UnitAddTorus
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology RealInnerProductSpace

public section

namespace Z6

theorem labelled_clock_generator_and_exact_remainder_of_inputs_v3
    (h_labelled_clock_finite_volume_generator_identity :
      ∀ (L : ℕ), 1 ≤ L → ∀ (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ),
        BddAbove (Set.range fun N => ‖φ N‖) → ∀ (n : ℕ),
        open Classical in
        let θ := F19.rescaledTorusFrequency 1 k
        let phase : Site → ℂ := fun d => mFourier d θ
        let box : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
        let cfg : (Bond → Bool) → Bond → Bool := fun ω e =>
          if ∀ u ∈ (e : Bond).1, u ∈ box then ω e else false
        let P (t : ℝ≥0) (S : Set (Bond → Bool)) : ℝ :=
          (percolationMeasure L t {ω | cfg ω ∈ S}).toReal
        let E (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) : ℂ :=
          ∫ ω : Bond → Bool, Φ (cfg ω) ∂percolationMeasure L t
        let τ (t : ℝ≥0) (U : Finset Site) (x y : Site) : ℝ := P t {ω | y ∈ clusterOff U ω x}
        let D (t : ℝ≥0) (U : Finset Site) (x x' y y' : Site) : ℝ :=
          τ t U x x' * τ t U y y' -
            P t {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}
        let g (t : ℝ≥0) (U : Finset Site) (f : Site → ℂ) (b c : Site) : ℂ :=
          ∑ x ∈ box \ U, ∑ y ∈ box \ U,
            (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
              ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (D t U x x' y y' : ℂ)
        let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
          (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
            finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
        let μ (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * g t F phase b c
        let source (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
              (P t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
                attachWeight L A b * attachWeight L A' c *
                  (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
                ∑ x' ∈ A, ∑ y' ∈ A', phase (y' - x')
        let attachX (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            ∑ x ∈ box \ F, ∑ y ∈ box \ F,
              (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
                E t fun ω' => finLift (fun A =>
                  ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                      (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
                    ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
                      ∑ w ∈ C, ∑ y' ∈ box,
                        f (y' - w) * ((τ t F y y' - τ t (F ∪ A) y y' : ℝ) : ℂ))
                  (clusterOff F ω' x)
        let domainLoss (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            E t fun ω' =>
              ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                  (C : Set Site) ∈ clustersOff F ω'),
                ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
                  (g t F f b c - g t (F ∪ C) f b c)
        let internal (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F,
            (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
              (bondRate L e : ℂ) *
                (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
              g t F f b c
        let rawDrift (t : ℝ≥0) : ℂ :=
          (switchingFactor L t : ℂ) * μ t (clockGeneratorTest φ) + source t φ +
            attachX t phase φ + attachX t (fun z => phase (-z)) φ -
            domainLoss t phase φ + internal t phase φ
        ∀ β : ℝ≥0, 0 < β → HasDerivAt (fun b : ℝ => μ b.toNNReal φ) (rawDrift β) (β : ℝ))
    (h_labelled_clock_lattice_integral_and_derivative :
      ∀ (L : ℕ), 1 ≤ L → ∀ (β₁ β₂ : ℝ≥0), 0 < β₁ → β₁ ≤ β₂ →
        (β₂ : ℝ≥0∞) < criticalIntensity L →
        ∀ (k : EuclideanSpace ℝ (Fin 6)), (∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1) →
        ∀ (φ : ℕ → ℂ), BddAbove (Set.range fun N => ‖φ N‖) →
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      0 < chiReal L β * phi L β θ ∧ DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          phase (p.2.2.2 - p.2.2.1) * ψ p.2.1) (clockLabelledMeasure L β) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β phase ψ) ∧
      Integrable (fun p : ℕ × ℕ × Site =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      HasDerivWithinAt μ (rhs β) (Set.Ici 0) β) ∧
    ContinuousOn rhs (Set.Icc (β₁ : ℝ) (β₂ : ℝ)) ∧
    IntervalIntegrable rhs volume (β₁ : ℝ) (β₂ : ℝ) ∧
    μ β₂ - μ β₁ = ∫ b in (β₁ : ℝ)..(β₂ : ℝ), rhs b)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let e : (Fin 6 → ℤ) → ℂ := fun z => mFourier z θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let U₃ := cycleUnitU L β 3
    let a := switchingFactor L β
    ∃ hθ : torusFreqNorm θ * corrLength L β ≤ 1,
      0 < chiReal L β * phi L β θ ∧ 0 < a ∧ 0 < U₃ ∧
      (∀ z, e z = Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))) ∧
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        (Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
            (Fin 6 → ℤ) × (Fin 6 → ℤ) => e (p.2.2.2 - p.2.2.1) * ψ p.2.1)
          (clockLabelledMeasure L β)) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β e ψ) ∧
      Integrable (fun p : ℕ × ℕ × (Fin 6 → ℤ) =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      let Λ := (logTwoPointFourierDeriv L β θ hθ : ℂ)
      ∃ R : ℂ,
        HasDerivWithinAt μ
          (2 * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ := by
  intro θ e μ logTau U₃ a
  have _ := h_labelled_clock_finite_volume_generator_identity
  have hcl : 0 ≤ corrLength L β := corrLength_nonneg L β
  have hθ : torusFreqNorm θ * corrLength L β ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (Auxiliary855.torusFreqNorm_le k) hcl) hk
  have hmain := h_labelled_clock_lattice_integral_and_derivative L hL β β hβpos le_rfl hβ k
    (fun b hb => by
      have : b = β := le_antisymm hb.2 hb.1
      subst this; exact hk) φ hφ
  obtain ⟨hpt, -, -, -⟩ := hmain
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpt β ⟨le_rfl, le_rfl⟩
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  refine ⟨hθ, h1, Auxiliary631.switchingFactor_pos hL hβpos, ?_, fun z => Auxiliary855.phase_eq k z, h2, h3, h4, ?_⟩
  · show 0 < chiReal L β * (flowG L β * chiReal L β) ^ 3 * flowLambda L β
    have := chiReal_pos hβR
    have := Auxiliary243.flowG_pos hL hβ
    have := flowLambda_pos hL (show (0 : ℝ) < β from hβpos) hβR
    positivity
  · have h5' := h5
    simp only [Real.toNNReal_coe] at h5'
    refine ⟨_, h5'.congr_deriv ?_, rfl⟩
    have hμ : μ (β : ℝ) = labelledPhasedClockH L β θ φ := by
      simp only [μ, Real.toNNReal_coe]
    rw [hμ]
    push_cast
    rfl
end Z6
