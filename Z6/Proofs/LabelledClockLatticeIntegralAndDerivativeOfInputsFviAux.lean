module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Proofs.LabelledLatticePositivity
import Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.LabelledRhsContinuity

/-!
# Reductions for the labelled lattice clock identity

The lattice statement reduces to one derivative identity: the uncentred lattice drift is the
derivative of the phased clock bracket on the compact subcritical window. The derivative itself
follows from the finite-volume identity once the box brackets converge pointwise and the box
drifts converge uniformly on an open window.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-- The uncentred lattice drift: the lattice versions of the six box terms of the finite-volume
identity, with the merger source in units of `U₃`. -/
noncomputable def latticeDrift (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ)
    (β : ℝ≥0) : ℂ :=
  let θ := F19.rescaledTorusFrequency 1 k
  let phase : Site → ℂ := fun d => mFourier d θ
  (switchingFactor L β : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
    (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k +
    labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
    labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ

set_option linter.unusedVariables false in
/-- The target follows from the derivative of the phased bracket with the uncentred lattice drift at
every intensity of the window. -/
theorem target_of_latticeDrift
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    (hd : ∀ β ∈ Set.Icc β₁ β₂, HasDerivAt
      (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 k) φ)
      (latticeDrift L k φ β) (β : ℝ)) :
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
    μ β₂ - μ β₁ = ∫ b in (β₁ : ℝ)..(β₂ : ℝ), rhs b := by
  intro θ phase μ logTau Λ R rhs
  have h1 := labelled_clock_lattice_integral_and_derivative_c1_1 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have h2 := labelled_clock_lattice_integral_and_derivative_c1_2 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have h3 := labelled_clock_lattice_integral_and_derivative_c1_3 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have h4 := labelled_clock_lattice_integral_and_derivative_c1_4 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have hc : ContinuousOn rhs (Set.Icc (β₁ : ℝ) (β₂ : ℝ)) :=
    labelled_clock_lattice_integral_and_derivative_c2 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have hi : IntervalIntegrable rhs volume (β₁ : ℝ) (β₂ : ℝ) :=
    labelled_clock_lattice_integral_and_derivative_c3 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
  have heq (β : ℝ≥0) (hβ : β ∈ Set.Icc β₁ β₂) : rhs β = latticeDrift L k φ β := by
    have he : labelledPhasedClockH L β θ φ = clockLabelledH L β phase φ :=
      (h3 β hβ φ (by simp)).2
    simp only [rhs, R, μ, latticeDrift, Real.toNNReal_coe]
    rw [← he]
    ring
  have hder (β : ℝ≥0) (hβ : β ∈ Set.Icc β₁ β₂) : HasDerivAt μ (rhs β) (β : ℝ) := by
    rw [heq β hβ]
    exact hd β hβ
  refine ⟨fun β hβ => ⟨h1 β hβ, h2 β hβ, h3 β hβ, h4 β hβ, (hder β hβ).hasDerivWithinAt⟩,
    hc, hi, ?_⟩
  have hle : (β₁ : ℝ) ≤ (β₂ : ℝ) := hβ₁₂
  have hderiv : ∀ b ∈ Set.uIcc (β₁ : ℝ) (β₂ : ℝ), HasDerivAt μ (rhs b) b := by
    rw [Set.uIcc_of_le hle]
    intro b hb
    have hb0 : 0 ≤ b := β₁.coe_nonneg.trans hb.1
    have hb' : b.toNNReal ∈ Set.Icc β₁ β₂ := by
      change (β₁ : ℝ) ≤ (b.toNNReal : ℝ) ∧ (b.toNNReal : ℝ) ≤ β₂
      rwa [Real.coe_toNNReal _ hb0]
    simpa only [Real.coe_toNNReal _ hb0] using hder b.toNNReal hb'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hle)).symm

/-- Differentiate a box limit: the box brackets have derivatives on an open window, the box
derivatives converge uniformly there and the box brackets converge pointwise. -/
theorem hasDerivAt_of_box_limit (f d : ℕ → ℝ → ℂ) (μ D : ℝ → ℂ) {c e β : ℝ}
    (hβ : β ∈ Set.Ioo c e)
    (hfin : ∀ n, ∀ t ∈ Set.Ioo c e, HasDerivAt (f n) (d n t) t)
    (hd : TendstoUniformlyOn d D atTop (Set.Ioo c e))
    (hf : ∀ t ∈ Set.Ioo c e, Tendsto (fun n => f n t) atTop (𝓝 (μ t))) :
    HasDerivAt μ (D β) β :=
  hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hd (Eventually.of_forall hfin) hf hβ

/-- The phased per-vertex bracket of the free box of side `2n+1`, as in the finite-volume identity. -/
noncomputable def boxMu (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (n : ℕ)
    (β : ℝ≥0) : ℂ :=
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
    μ β φ

/-- The raw box drift of the finite-volume identity. -/
noncomputable def boxDrift (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (n : ℕ)
    (β : ℝ≥0) : ℂ :=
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
    rawDrift β

set_option linter.unusedVariables false in
/-- The finite-volume identity, read through `boxMu` and `boxDrift`. -/
theorem boxMu_hasDerivAt
    (h_labelled_clock_finite_volume_generator_identity : ∀ (L : ℕ) (hL : 1 ≤ L)
      (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
      (n : ℕ),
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
    {L : ℕ} (hL : 1 ≤ L) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ)
    (hφ : BddAbove (Set.range fun N => ‖φ N‖)) (n : ℕ) (β : ℝ≥0) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ => boxMu L k φ n b.toNNReal) (boxDrift L k φ n β) (β : ℝ) :=
  h_labelled_clock_finite_volume_generator_identity L hL k φ hφ n β hβ

/-- The lattice derivative identity from the box identities, given the box-to-lattice limits on an
open window around each intensity: uniform convergence of the box drifts to the lattice drift and
pointwise convergence of the box brackets. -/
theorem latticeDrift_of_box_limits {L : ℕ} (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ)
    (hfin : ∀ n (β : ℝ≥0), 0 < β →
      HasDerivAt (fun b : ℝ => boxMu L k φ n b.toNNReal) (boxDrift L k φ n β) (β : ℝ))
    (β : ℝ≥0)
    (hconv : ∃ c e : ℝ, 0 < c ∧ c < β ∧ (β : ℝ) < e ∧
      TendstoUniformlyOn (fun n (t : ℝ) => boxDrift L k φ n t.toNNReal)
        (fun t => latticeDrift L k φ t.toNNReal) atTop (Set.Ioo c e) ∧
      ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
        (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ))) :
    HasDerivAt
      (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 k) φ)
      (latticeDrift L k φ β) (β : ℝ) := by
  obtain ⟨c, e, hc, hcβ, hβe, hd, hf⟩ := hconv
  have h := hasDerivAt_of_box_limit (fun n (b : ℝ) => boxMu L k φ n b.toNNReal)
    (fun n (t : ℝ) => boxDrift L k φ n t.toNNReal)
    (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 k) φ)
    (fun t => latticeDrift L k φ t.toNNReal) ⟨hcβ, hβe⟩ (fun n t ht => ?_) hd hf
  · simpa only [Real.toNNReal_coe] using h
  · have ht0 : 0 ≤ t := hc.le.trans ht.1.le
    have hpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr (hc.trans ht.1)
    simpa only [Real.coe_toNNReal _ ht0] using hfin n t.toNNReal hpos

set_option linter.unusedVariables false in
/-- The target from the finite-volume identity and the box-to-lattice limits on an open window around
each intensity of the compact subcritical interval. -/
theorem target_of_fvi_and_box_limits
    (h_labelled_clock_finite_volume_generator_identity : ∀ (L : ℕ) (hL : 1 ≤ L)
      (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
      (n : ℕ),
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
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    (hconv : ∀ β ∈ Set.Icc β₁ β₂, ∃ c e : ℝ, 0 < c ∧ c < β ∧ (β : ℝ) < e ∧
      TendstoUniformlyOn (fun n (t : ℝ) => boxDrift L k φ n t.toNNReal)
        (fun t => latticeDrift L k φ t.toNNReal) atTop (Set.Ioo c e) ∧
      ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
        (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ))) :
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
    μ β₂ - μ β₁ = ∫ b in (β₁ : ℝ)..(β₂ : ℝ), rhs b :=
  target_of_latticeDrift hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ fun β hβ =>
    latticeDrift_of_box_limits k φ
      (boxMu_hasDerivAt h_labelled_clock_finite_volume_generator_identity hL k φ hφ) β
      (hconv β hβ)

/-! ### The six box terms

Each box term is the corresponding `let` of the finite-volume identity, with the test, the
displacement weight and the intensity as arguments; `boxDrift_eq` reassembles the raw drift. -/

/-- The free box `Λ_n`. -/
def boxSet (n : ℕ) : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)

/-- The phased box bracket at a general test. -/
noncomputable def boxMuT (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (n : ℕ) (β : ℝ≥0)
    (ψ : ℕ → ℂ) : ℂ :=
  boxMu L k ψ n β

/-- The raw merger source of the box. -/
noncomputable def boxSource (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (n : ℕ)
    (β : ℝ≥0) : ℂ :=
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
    let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
      (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
        finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
    let source (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
          (P t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
            attachWeight L A b * attachWeight L A' c *
              (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
            ∑ x' ∈ A, ∑ y' ∈ A', phase (y' - x')
    source β φ

/-- The box attachment term at displacement weight `f`. -/
noncomputable def boxAttachX (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ)
    (β : ℝ≥0) : ℂ :=
    open Classical in
    let box : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
    let cfg : (Bond → Bool) → Bond → Bool := fun ω e =>
      if ∀ u ∈ (e : Bond).1, u ∈ box then ω e else false
    let P (t : ℝ≥0) (S : Set (Bond → Bool)) : ℝ :=
      (percolationMeasure L t {ω | cfg ω ∈ S}).toReal
    let E (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) : ℂ :=
      ∫ ω : Bond → Bool, Φ (cfg ω) ∂percolationMeasure L t
    let τ (t : ℝ≥0) (U : Finset Site) (x y : Site) : ℝ := P t {ω | y ∈ clusterOff U ω x}
    let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
      (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
        finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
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
    attachX β f φ

/-- The box domain-loss term at displacement weight `f`. -/
noncomputable def boxDomainLoss (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ)
    (β : ℝ≥0) : ℂ :=
    open Classical in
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
    let domainLoss (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        E t fun ω' =>
          ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
              (C : Set Site) ∈ clustersOff F ω'),
            ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
              (g t F f b c - g t (F ∪ C) f b c)
    domainLoss β f φ

/-- The box internal-opening term at displacement weight `f`. -/
noncomputable def boxInternal (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ)
    (β : ℝ≥0) : ℂ :=
    open Classical in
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
    let internal (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F,
        (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
          (bondRate L e : ℂ) *
            (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
          g t F f b c
    internal β f φ

/-- The raw box drift splits into its six terms. -/
theorem boxDrift_eq (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (n : ℕ) (β : ℝ≥0) :
    boxDrift L k φ n β =
      (switchingFactor L β : ℂ) * boxMuT L k n β (clockGeneratorTest φ) +
        boxSource L k φ n β +
        boxAttachX L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) β +
        boxAttachX L φ n (fun z => mFourier (-z) (F19.rescaledTorusFrequency 1 k)) β -
        boxDomainLoss L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) β +
        boxInternal L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) β := by
  unfold boxDrift boxMuT boxMu boxSource boxAttachX boxDomainLoss boxInternal
  rfl

/-- A uniformly convergent sequence times a bounded factor converges uniformly. -/
theorem tendstoUniformlyOn_const_mul {s : Set ℝ} {a : ℝ → ℂ} {A : ℝ}
    (ha : ∀ t ∈ s, ‖a t‖ ≤ A) {u : ℕ → ℝ → ℂ} {v : ℝ → ℂ}
    (hu : TendstoUniformlyOn u v atTop s) :
    TendstoUniformlyOn (fun n t => a t * u n t) (fun t => a t * v t) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have hA : 0 < |A| + 1 := by positivity
  filter_upwards [hu (ε / (|A| + 1)) (div_pos hε hA)] with n hn t ht
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have h1 : ‖a t‖ ≤ |A| + 1 := (ha t ht).trans ((le_abs_self A).trans (by linarith))
  have h2 : ‖v t - u n t‖ < ε / (|A| + 1) := by simpa [dist_eq_norm] using hn t ht
  calc ‖a t‖ * ‖v t - u n t‖ ≤ (|A| + 1) * ‖v t - u n t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ < (|A| + 1) * (ε / (|A| + 1)) := mul_lt_mul_of_pos_left h2 hA
    _ = ε := mul_div_cancel₀ ε hA.ne'

/-- The switching factor is bounded on intensities above a positive threshold. -/
theorem norm_switchingFactor_le {L : ℕ} (hL : 1 ≤ L) {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) :
    ‖(switchingFactor L t.toNNReal : ℂ)‖ ≤ entryJ L / (Real.exp (c * entryJ L) - 1) := by
  have hJ := entryJ_pos hL
  have ht0 : 0 ≤ t := hc.le.trans ht
  have hc1 : 0 < Real.exp (c * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hJ))
  have hle : Real.exp (c * entryJ L) - 1 ≤ Real.exp (t * entryJ L) - 1 := by
    gcongr
  have ht1 : 0 < Real.exp (t * entryJ L) - 1 := hc1.trans_le hle
  rw [Complex.norm_real, Real.norm_eq_abs, switchingFactor, Real.coe_toNNReal _ ht0,
    abs_of_nonneg (div_nonneg hJ.le ht1.le)]
  exact div_le_div_of_nonneg_left hJ.le hc1 hle

/-- The box limits from the six term-wise uniform limits of the raw drift and the pointwise limit of
the phased bracket, on an open window of positive intensities. -/
theorem box_limits_of_terms {L : ℕ} (hL : 1 ≤ L) (k : EuclideanSpace ℝ (Fin 6))
    (φ : ℕ → ℂ) (β : ℝ≥0) {c e : ℝ} (hc : 0 < c) (hcβ : c < β) (hβe : (β : ℝ) < e)
    (hS : TendstoUniformlyOn (fun n (t : ℝ) => boxMuT L k n t.toNNReal (clockGeneratorTest φ))
      (fun t => labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k)
        (clockGeneratorTest φ)) atTop (Set.Ioo c e))
    (hsrc : TendstoUniformlyOn (fun n (t : ℝ) => boxSource L k φ n t.toNNReal)
      (fun t => (cycleUnitU L t.toNNReal 3 : ℂ) * clockPhasedSource L t.toNNReal φ k)
      atTop (Set.Ioo c e))
    (hX : TendstoUniformlyOn (fun n (t : ℝ) =>
        boxAttachX L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledAttachmentX L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e))
    (hY : TendstoUniformlyOn (fun n (t : ℝ) =>
        boxAttachX L φ n (fun z => mFourier (-z) (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledAttachmentY L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e))
    (hD : TendstoUniformlyOn (fun n (t : ℝ) =>
        boxDomainLoss L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledDomainLoss L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e))
    (hI : TendstoUniformlyOn (fun n (t : ℝ) =>
        boxInternal L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledInternalOpening L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e))
    (hμ : ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
      (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ))) :
    ∃ c e : ℝ, 0 < c ∧ c < β ∧ (β : ℝ) < e ∧
      TendstoUniformlyOn (fun n (t : ℝ) => boxDrift L k φ n t.toNNReal)
        (fun t => latticeDrift L k φ t.toNNReal) atTop (Set.Ioo c e) ∧
      ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
        (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ)) := by
  refine ⟨c, e, hc, hcβ, hβe, ?_, hμ⟩
  have hsw := tendstoUniformlyOn_const_mul
    (a := fun t : ℝ => (switchingFactor L t.toNNReal : ℂ))
    (fun t (ht : t ∈ Set.Ioo c e) => norm_switchingFactor_le hL hc ht.1.le) hS
  have h := (((((hsw.add hsrc).add hX).add hY).sub hD).add hI)
  refine h.congr_right ?_ |>.congr ?_
  · intro t _
    simp only [latticeDrift, labelledAttachmentY, Pi.add_apply, Pi.sub_apply]
  · filter_upwards with n t _
    simp only [boxDrift_eq, Pi.add_apply, Pi.sub_apply]

end Auxiliary2343
end Z6
