module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux2
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux3
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux4
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux5
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux6
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux7
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.RangeLeCorrLengthHistory
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.MomentGenerator
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Derivative bounds for the phased path remainder terms

Proved here and in the auxiliary modules:
* the Rayleigh factor jet on the unit frequency ball;
* path control with a label weight reading the contact labels (`path_ctrl6`);
* controlled-series bounds of the path term and both attachment terms (`path_attach_ctrl`), with
the root moment supplied below from the real integrability statement of the path and attachment
moment input.

* the chord and domain terms as controlled series whose averaged budgets are finite at a fixed
scale and equal, as real numbers, to the chord and domain terms of the moment input (`chord_ctrl`,
`domain_ctrl`, `budgets_ne_top`, `chord_re`, `domain_re`);
* the assembly of the five term jets and of the signed remainder below.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary655

/-- The real pivotal-weighted root moment of the path and attachment input controls
its nonnegative extended form, because every cluster is finite almost surely. -/
theorem root_moment_le {L n j : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hs : 0 ≤ clockScale L β)
    (hint : Integrable (fun η : Bond → Bool => ∑' c : cluster η (0 : Fin 6 → ℤ),
      ((pivotalDist η (0 : Fin 6 → ℤ) c : ℝ) / clockScale L β) ^ (n - 1) *
        ((((1 + ‖latticeEuclid (c : Fin 6 → ℤ)‖ / ξ) ^ (2 * j) : ℝ) : ℂ)).re)
      (percolationMeasure L β)) :
    (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (n - 1) *
        (1 + ‖latticeEuclid (x : Fin 6 → ℤ)‖ / ξ) ^ (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (∫ η, ∑' c : cluster η (0 : Fin 6 → ℤ),
        ((pivotalDist η (0 : Fin 6 → ℤ) c : ℝ) / clockScale L β) ^ (n - 1) *
          ((((1 + ‖latticeEuclid (c : Fin 6 → ℤ)‖ / ξ) ^ (2 * j) : ℝ) : ℂ)).re
        ∂percolationMeasure L β) := by
  have hnn (ω : Bond → Bool) (x : cluster ω (0 : Fin 6 → ℤ)) :
      0 ≤ ((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (n - 1) *
        (1 + ‖latticeEuclid (x : Fin 6 → ℤ)‖ / ξ) ^ (2 * j) := by
    positivity
  have hae : (fun ω => ∑' x : cluster ω (0 : Fin 6 → ℤ),
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (n - 1) *
        (1 + ‖latticeEuclid (x : Fin 6 → ℤ)‖ / ξ) ^ (2 * j))) =ᵐ[percolationMeasure L β]
      fun ω => ENNReal.ofReal (∑' c : cluster ω (0 : Fin 6 → ℤ),
        ((pivotalDist ω (0 : Fin 6 → ℤ) c : ℝ) / clockScale L β) ^ (n - 1) *
          ((((1 + ‖latticeEuclid (c : Fin 6 → ℤ)‖ / ξ) ^ (2 * j) : ℝ) : ℂ)).re) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    have : Finite (cluster ω (0 : Fin 6 → ℤ)) := (hω 0).to_subtype
    simp only [Complex.ofReal_re]
    rw [ENNReal.ofReal_tsum_of_nonneg (hnn ω) Summable.of_finite]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => tsum_nonneg fun x => by
      simp only [Complex.ofReal_re]
      exact hnn ω x)]

end Z6.Auxiliary655

namespace Z6

set_option linter.unusedVariables false in
/-- Derivatives are in each physical frequency coordinate. The five terms of the positive expansion
are differentiated before their signs are combined. At rank one the weight may read the outer
configuration, seed tuple and contact labels. It is fixed during the exterior operations. This
includes the internal weights of loss:path-errors and the weights of the spatial bounds and
interpolation. -/
theorem phased_path_remainder_term_derivative_bounds_of_inputs
    (h_phased_path_generator_positive_term_expansion : ∀ (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (_ : NeZero n),
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)

        (∀ f : Site → ℝ≥0,
          let f' := fun z => (f z : ℂ)
          0 ≤ (H one f').re ∧ 0 ≤ (Ch one f').re ∧ 0 ≤ (DD one f').re ∧
            0 ≤ (X one f').re ∧ 0 ≤ (Y one f').re) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6),
          0 < phi L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) →
          let Hβ := fun b : ℝ => phasedPathDeficit L b.toNNReal n k
          H one (phased k) = Hβ β ∧
          DifferentiableWithinAt ℝ Hβ (Set.Ici 0) β ∧
          derivWithin Hβ (Set.Ici 0) β - (2 * G * χ : ℝ) * r k * Hβ β -
            (n + 2 : ℕ) * phasedPathDeficit L β (n + 1) k - phasedCycleSum L β (n + 2) 1 k =
              E one k)
    (h_path_and_attachment_spatial_moment_bounds : ∀ (n : ℕ) (_ : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
        (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
        (n = 1 →
          (labelledAttachmentX L β weight (fun _ => 1) +
            labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
        let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
          ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
        Integrable integrand (percolationMeasure L β) ∧
        (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
          C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1))
    (h_path_chord_and_domain_spatial_moment_bounds : ∀ (n : ℕ) (_ : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (Ch one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) - 1 / 2) * B ^ (n - 1) ∧
        (DD one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) * B ^ n ∧
        (n = 1 → (labelledDomainLoss L β weight (fun _ => 1)).re ≤
          C * χ ^ 4 * G ^ (3 / 2 : ℝ) * B))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (n : ℕ) [NeZero n] (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (w η A.val b c u.val v.val : ℂ) *
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)

        let B := flowB L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        ∀ w : LabelWeight, (∀ η A b c u v, w η A b c u v ≤ 1) →
          (∀ A b c u v, Measurable (fun η => w η A b c u v)) → (n ≠ 1 → w = one) →
          let terms : Fin 5 → EuclideanSpace ℝ (Fin 6) → ℂ := ![
            (fun k => X w (phased k)), (fun k => Y w (phased k)),
            (fun k => (2 * G * χ : ℝ) * r k * H w (phased k)),
            (fun k => Ch w (phased k)), (fun k => DD w (phased k))]
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) r k ∧
            (∀ i, ContDiffAt ℝ (2 * j : ℕ) (terms i) k) ∧ ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6,
              (∀ l : ℕ, l ≤ 2 * j →
                ‖iteratedDeriv l (fun z => r (line k e z)) 0‖ ≤ C * ξ ^ l) ∧
              (∀ i, ‖iteratedDeriv (2 * j) (fun z => terms i (line k e z)) 0‖ ≤
                C * ξ ^ (2 * j) * χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ∧
              ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
                C * unit * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) := by
  intro M
  have hp1 : 1 ≤ j * (2 * (n - 1 + 2)) := Nat.mul_pos hj (by omega)
  obtain ⟨Cpa, hCpa, Lpa, hpa⟩ := h_path_and_attachment_spatial_moment_bounds n inferInstance j hj
    δ c₀ K K' hδ hc₀ hc₀₁ M
  obtain ⟨Ccd, hCcd, Lcd, hcd⟩ := h_path_chord_and_domain_spatial_moment_bounds n inferInstance
    j hj δ c₀ K K' hδ hc₀ hc₀₁ M
  obtain ⟨C1, L1, hu1⟩ := h_uniform_spatial_moments j hj δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C2, L2, hu2⟩ := h_uniform_spatial_moments (j * (2 * (n - 1 + 2))) hp1 δ M c₀ K K'
    hc₀ hc₀₁
  have hssw := Z6.stopped_scale_window (0 : ℝ) (1 : ℝ) le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨cw, hcw, Ct, -, Cw, -, Ca, -, Lw, hwin⟩ := hssw
  obtain ⟨Lr, hr⟩ := range_le_corrLength_history δ M c₀ K K' hc₀ hc₀₁
  let C1' := |C1|
  let Ar := Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.amp (2 * j) (1 + C1') ^ (2 * j + 1)
  let S0 : ℝ := 2 ^ (2 * j) * (1 + C1')
  let d : ℝ := 2 ^ (2 * j)
  let KX := 2 * S0 ^ 3 * d ^ 3 * Cpa
  let KR := 4 * Ar * S0 ^ 2 * d ^ 2 * Cpa
  let Kt := KX + KR + 2 * Ccd + Ccd
  let KU := |M| ^ n * c₀⁻¹ * cw⁻¹ ^ 3
  let KE := (2 * Kt) * KU
  have hAr : 0 < Ar := by
    unfold Ar Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.amp
    positivity
  have hS0 : 0 < S0 := by positivity
  have hd : 0 < d := by positivity
  have hKt : 0 < Kt := by positivity
  have hKU : 0 ≤ KU := by positivity
  have hKE : 0 ≤ KE := by positivity
  refine ⟨Ar + Kt + KE, by positivity, max 1 (max Lpa (max Lcd (max L1 (max L2 (max Lw Lr))))),
    ?_⟩
  intro L hL₀ T hist β hβ hs hT
  have hL : 1 ≤ L := le_of_max_le_left hL₀
  have hLpa : Lpa ≤ L := by omega
  have hLcd : Lcd ≤ L := by omega
  have hL1 : L1 ≤ L := by omega
  have hL2 : L2 ≤ L := by omega
  have hLw : Lw ≤ L := by omega
  have hLr : Lr ≤ L := by omega
  intro Site Shape Tuple Test LabelWeight one G χ ξ lam U path phased r D H X Y Ch DD E line B unit
    w hw hwm hone terms k hk
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL
    linarith
  obtain ⟨hb12, -, -, hGw, -⟩ := (hwin L hLw T hist).2.2 β hβ hs' hT
  obtain ⟨hG, hχ, hlam, hlc, -, -, hBM, -, -⟩ := Auxiliary530.stopped_facts hL hist hc₀ hβ hs hT
  have hξ : 0 < ξ := (Auxiliary269.stopped_facts hL hβ hb12).2.2.1
  have hb₀ : 0 < β := by
    have : (0 : ℝ) < β := by linarith
    exact_mod_cast this
  have hB : (1 / 2 : ℝ) ≤ B := hb12.trans (beta_le_flowB hL hβ)
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hG1 : G ≤ 1 := Auxiliary103.flowG_le_one hL hβ hG (moment_generator hL hβ).2.1
  have hbond := (hr L hLr T hist β β le_rfl hβ hs' hT).1
  have hmom1 : twoPointMoment L β (2 * j) + sigmaMoment L β (2 * j) ≤
      C1' * corrLength L β ^ (2 * j) :=
    (hu1 L hL1 T hist β hβ hs hT).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hξ.le _))
  have hmom2 : twoPointMoment L β (2 * j * (2 * (n - 1 + 2))) +
      sigmaMoment L β (2 * j * (2 * (n - 1 + 2))) ≤
      |C2| * corrLength L β ^ (2 * j * (2 * (n - 1 + 2))) := by
    have h := (hu2 L hL2 T hist β hβ hs hT).1
    rw [← Nat.mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hξ.le _))
  -- the root moment from the path and attachment input
  have hpa' := hpa L hLpa T hist β hβ hs hT
  dsimp only at hpa'
  obtain ⟨-, -, -, hint, hintle⟩ := hpa'
  have hκ : 0 ≤ clockScale L β := (Auxiliary530.stopped_facts hL hist hc₀ hβ hs hT).2.2.2.2.2.1
  have hR : (∫ η, ∑' c : cluster η (0 : Fin 6 → ℤ),
      ((pivotalDist η (0 : Fin 6 → ℤ) c : ℝ) / clockScale L β) ^ (n - 1) *
        ((((1 + ‖latticeEuclid (c : Fin 6 → ℤ)‖ / ξ) ^ (2 * j) : ℝ) : ℂ)).re
        ∂percolationMeasure L β) ≤ Cpa * χ * B ^ (n - 1) := by
    refine le_of_mul_le_mul_left (a := (flowG L β * chiReal L β) ^ (n - 1)) ?_
      (pow_pos (mul_pos hG hχ) _)
    refine hintle.trans_eq ?_
    ring
  have hroot := (Auxiliary655.root_moment_le (n := n) (j := j) hβ hξ.le hκ hint).trans
    (ENNReal.ofReal_le_ofReal hR)
  -- the path and attachment terms
  obtain ⟨cH, cX, cY⟩ := Auxiliary655.path_attach_ctrl hL hβ hb₀ hG hξ (abs_nonneg C1)
    (by positivity : (0 : ℝ) ≤ Cpa * χ * B ^ (n - 1)) hbond hmom1 hroot w hw hwm
  -- the chord and domain terms
  obtain ⟨hTc, hTd⟩ := Auxiliary655.budgets_ne_top (n := n) hL hβ hb₀ hG hξ (abs_nonneg C1)
    (abs_nonneg C2) hbond hmom1 hmom2
  have hcd' := hcd L hLcd T hist β hβ hs hT
  dsimp only at hcd'
  obtain ⟨hChin, hDDin, -⟩ := hcd'
  have hcr := (Auxiliary655.chord_re (j := j) hβ hξ hTc).symm.trans_le hChin
  have hdr := (Auxiliary655.domain_re (j := j) hβ hξ hTd).symm.trans_le hDDin
  have cC := (Auxiliary655.chord_ctrl (j := j) hβ hξ w hw hwm).mono
    ((ENNReal.le_ofReal_iff_toReal_le hTc (by positivity)).mpr hcr)
  have cD := (Auxiliary655.domain_ctrl (j := j) hβ hξ w hw hwm).mono
    ((ENNReal.le_ofReal_iff_toReal_le hTd (by positivity)).mpr hdr)
  -- jets
  let Q0 := χ ^ (n + 3) * G ^ (n - 1) * B ^ n
  have hQ0 : 0 ≤ Q0 := by positivity
  have jX : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => X w (phased k)) (KX * Q0) :=
    Auxiliary655.jet_mono hξ.le (cX.jet (by positivity) hξ)
      (Auxiliary655.attach_scale hS0.le hd.le hG hχ hB hCpa.le)
  have jY : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => Y w (phased k)) (KX * Q0) :=
    Auxiliary655.jet_mono hξ.le (cY.jet (by positivity) hξ)
      (Auxiliary655.attach_scale hS0.le hd.le hG hχ hB hCpa.le)
  have jH : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => H w (phased k)) ((S0 * χ) ^ 2 * d ^ 2 *
        ((G * χ) ^ (n - 1) * (Cpa * χ * B ^ (n - 1)))) :=
    cH.jet (by positivity) hξ
  have jRH0 := Auxiliary655.rayleigh_mul' hL hβ hG hξ (by positivity) (abs_nonneg C1) hk hmom1 jH
  have jRH : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => ((2 * G * χ : ℝ) : ℂ) * r k * H w (phased k)) (KR * Q0) := by
    have h := Auxiliary655.jet_smul jRH0 ((2 * G * χ : ℝ) : ℂ)
    have hf : (fun x => ((2 * G * χ : ℝ) : ℂ) * (markRayleigh L β
        (fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) * H w (phased x))) =
        fun k => ((2 * G * χ : ℝ) : ℂ) * r k * H w (phased k) := by
      funext x
      simp only [r]
      ring
    rw [hf] at h
    exact Auxiliary655.jet_mono hξ.le h
      (Auxiliary655.rayleigh_scale hAr.le hG hG1 hχ hB hCpa.le)
  have jC : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => Ch w (phased k)) ((2 * Ccd) * Q0) :=
    Auxiliary655.jet_mono hξ.le (cC.jet (by positivity) hξ) (Auxiliary655.chord_scale hG hG1 hχ hB hCcd.le)
  have jD : Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k
      (fun k => DD w (phased k)) (Ccd * Q0) :=
    Auxiliary655.jet_mono hξ.le (cD.jet (by positivity) hξ) (Auxiliary655.domain_scale hG hG1 hχ hB0 hCcd.le)
  have jE0 := (((jX.plus jY 1).plus jRH (-1)).plus jC (-1)).plus jD (-1)
  have hEf : (fun x => (((X w (phased x) + 1 * Y w (phased x)) +
      (-1) * (((2 * G * χ : ℝ) : ℂ) * r x * H w (phased x))) + (-1) * Ch w (phased x)) +
      (-1) * DD w (phased x)) = E w := by
    funext x
    simp only [E]
    ring
  rw [hEf] at jE0
  simp only [norm_one, norm_neg, one_mul] at jE0
  have hKX : 0 ≤ KX := by positivity
  have hKR : 0 ≤ KR := by positivity
  have hle (a : ℝ) (ha : a ≤ Kt) : a * Q0 ≤ Kt * Q0 := mul_le_mul_of_nonneg_right ha hQ0
  have hle' (a : ℝ) (ha : a ≤ 2 * Kt) : a * Q0 ≤ (2 * Kt) * Q0 :=
    mul_le_mul_of_nonneg_right ha hQ0
  have hterm : ∀ i, Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Jet (2 * j) ξ k (terms i)
      (Kt * Q0) := by
    intro i
    fin_cases i
    · exact Auxiliary655.jet_mono hξ.le jX (hle _ (by unfold Kt; linarith))
    · exact Auxiliary655.jet_mono hξ.le jY (hle _ (by unfold Kt; linarith))
    · exact Auxiliary655.jet_mono hξ.le jRH (hle _ (by unfold Kt; linarith))
    · exact Auxiliary655.jet_mono hξ.le jC (hle _ (by unfold Kt; linarith))
    · exact Auxiliary655.jet_mono hξ.le jD (hle _ (by unfold Kt; linarith))
  have hunit : unit = lam * (G ^ (n + 2) * χ ^ (n + 3)) :=
    Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.unit_eq n L β
  have hlG := Auxiliary655.lam_le_G3 hlam hc₀ hc₀₁ hlc hcw hGw
  have hU := Auxiliary655.unit_scale (n := n) hG hχ hB0 hBM hlam hc₀ hcw hlG
  have hEb : KX * Q0 + KX * Q0 + KR * Q0 + 2 * Ccd * Q0 + Ccd * Q0 ≤
      KE * unit * lam ^ (-(2 : ℤ)) := by
    rw [hunit]
    calc
      _ = (KX + KX + KR + 2 * Ccd + Ccd) * Q0 := by ring
      _ ≤ (2 * Kt) * Q0 := hle' _ (by unfold Kt; linarith)
      _ ≤ (2 * Kt) * (KU * (lam * (G ^ (n + 2) * χ ^ (n + 3))) * lam ^ (-(2 : ℤ))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by unfold KE; ring
  have hunit0 : 0 ≤ unit * lam ^ (-(2 : ℤ)) := by
    rw [hunit]
    positivity
  obtain ⟨hrd, hrb⟩ := Auxiliary655.rayleigh_jet (C := C1') (2 * j) hL hβ hG hξ (abs_nonneg C1) k hk
    hmom1
  refine ⟨hrd, fun i => (hterm i).hd, jE0.hd, fun e => ⟨fun l hl => ?_, fun i => ?_, ?_⟩⟩
  · refine (hrb e l hl).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hξ.le _))
    have : (1 + 4 * 2 ^ (2 * j) * (1 + C1')) ^ (2 * j + 1) = Ar := rfl
    rw [this]
    linarith
  · refine ((hterm i).bd e (2 * j) le_rfl).trans ?_
    have h1 : Kt * Q0 * ξ ^ (2 * j) ≤ (Ar + Kt + KE) * Q0 * ξ ^ (2 * j) := by
      gcongr
      linarith
    exact h1.trans_eq (by unfold Q0; ring)
  · refine (jE0.bd e (2 * j) le_rfl).trans ?_
    calc
      _ ≤ (KE * unit * lam ^ (-(2 : ℤ))) * ξ ^ (2 * j) :=
        mul_le_mul_of_nonneg_right hEb (pow_nonneg hξ.le _)
      _ ≤ ((Ar + Kt + KE) * (unit * lam ^ (-(2 : ℤ)))) * ξ ^ (2 * j) := by
        rw [mul_assoc KE]
        gcongr
        linarith
      _ = _ := by ring

end Z6
