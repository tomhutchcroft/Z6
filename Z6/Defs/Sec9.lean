module

public import Z6.Defs.Sec7
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Sym
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive pivotal clocks

The per-site bracket is resolved by the finite seed, its two ordered contact sites and the pivotal
distance in its actual bond configuration. Positive measures can then be tested by integration,
including against complex or seed-dependent tests. Observables at log-time `t = log χ(β)` are
parametrized by the intensity `β`. Real and complex evaluations use the subcritical moments and
integrable tests of the paper. The resolvent is evaluated where its scalar denominator is nonzero.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open Z6.TreeWitnesses (Site)

namespace Z6

/-- The second cycle unit in the clock normalization. -/
theorem cycleUnitU_two (L : ℕ) (β : ℝ≥0) :
    cycleUnitU L β 2 = flowG L β ^ 2 * chiReal L β ^ 3 * flowLambda L β := by
  unfold cycleUnitU
  ring

/-- Each additional position supplies one factor of Gχ. -/
theorem cycleUnitU_succ (L : ℕ) (β : ℝ≥0) (r : ℕ) :
    cycleUnitU L β (r + 1) = flowG L β * chiReal L β * cycleUnitU L β r := by
  simp only [cycleUnitU, pow_succ]
  ring

/-- Impose exactly the provisional scalar and concentration clauses and B ≤ M_B on the closed log-time
interval. The ambient provisional parameter max(2,M_B) meets its lower bound of two; its B clause
is implied by the displayed M_B bound. -/
def ClockStoppedBounds (L : ℕ) (δ M_B s₀ T : ℝ) : Prop :=
  ProvisionalBounds L δ (max 2 M_B) s₀ T ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      flowTime L β ∈ Set.Icc s₀ T → flowB L β ≤ M_B

/-- clk:deficits
The geometric test uses the number of bonds, including the constant value one at distance zero. -/
noncomputable def clockTest {𝕜 : Type*} [RCLike 𝕜] (n : ℝ) (z : 𝕜) (N : ℕ) : 𝕜 :=
  (1 - z / (n : 𝕜)) ^ N

/-- clk:deficits -/
noncomputable def scaledClock (n : ℝ) (N : ℕ) : ℝ := N / n

/-- Auxiliary for: clk:deficits#clock-notation, clk:labelled-measure, clk:rhoH,
clk:rhoM
Each contact contributes one copy of the interaction; both roots lie off the deleted set. -/
noncomputable def F18.contactSum (L : ℕ) (U : Finset Site) (b c : Site)
    (f : Site → Site → ℝ) : ℝ :=
  ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
    interaction L (x.val - b) * interaction L (y.val - c) * f x y

/-- clk:deficits
The second index of the deficit belongs to the root next to the second seed site. -/
noncomputable def clockDeficit (L : ℕ) (β : ℝ≥0) (U : Finset Site) (k l : ℕ+) (b c : Site) : ℝ :=
  F18.contactSum L U b c (offDeficit L β U k l)

/-- Auxiliary for: clk:clock-measures, clk:labelled-measure, clk:sources, clk:closure. Per-site mass
of a fixed seed and a specified clock value for its two sites, retaining its internal open
configuration when counting the separating bonds. -/
noncomputable def F18.seedClockMass (L : ℕ) (β : ℝ≥0) (F : Finset Site) (E : Finset Bond)
    (b c : Site) (N : ℕ) : ℝ≥0∞ :=
  rootBracket L β fun ω => finLift fun K =>
    if K = F ∧ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
        pivotalDist ω b c = N then 1 else 0

/-- Auxiliary for: clk:clock-measures, clk:labelled-measure, clk:sources, clk:closure. Sum an exterior
measure over ordered seed contacts, with the per-site bracket as mixing weight. -/
noncomputable def F18.seedClockSum {α : Type*} [MeasurableSpace α] (L : ℕ) (β : ℝ≥0)
    (kernel : Finset Site → Finset Bond → Site → Site → ℕ → Measure α) : Measure α :=
  Measure.sum fun F : Finset Site => ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
    ∑ b ∈ F, ∑ c ∈ F, Measure.sum fun N : ℕ =>
      F18.seedClockMass L β F E b c N • kernel F E b c N

/-- clk:clock-measures
The joint unnormalized H measure retains the seed so that its volume can also be tested. -/
noncomputable def clockSeedH (L : ℕ) (β : ℝ≥0) : Measure (Finset Site × ℕ) :=
  F18.seedClockSum L β fun F _ b c N =>
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) • Measure.dirac (F, N)

/-- clk:clock-measures
The unnormalized H measure is the clock marginal of the per-site law. -/
noncomputable def clockMuH (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  (clockSeedH L β).map Prod.snd

/-- clk:clock-measures
Weight by the raw seed cardinality before taking the clock marginal. -/
noncomputable def clockMuZH (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  ((clockSeedH L β).withDensity fun p => p.1.card).map Prod.snd

/-- clk:clock-measures
The squared exterior moment is at the contact next to the second seed site. -/
noncomputable def clockMuK (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  F18.seedClockSum L β fun F _ b c N =>
    ENNReal.ofReal (clockDeficit L β F 1 2 b c) • Measure.dirac N

/-- clk:normalized-measures
The H law is divided by the two-cycle unit. -/
noncomputable def clockH (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockMuH L β

/-- clk:normalized-measures
The K law uses the two-cycle unit times one unit of volume. -/
noncomputable def clockK (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹) • clockMuK L β

/-- clk:normalized-measures
The seed insertion in M is the normalized volume, hence the extra divisor ζ on the raw ZH law. -/
noncomputable def clockM (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹) • clockMuZH L β + clockK L β

/-- clk:normalized-measures
The clock variable is dual to distance in units of n. -/
noncomputable def clockHTransform {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (z : 𝕜) : 𝕜 :=
  ∫ N, clockTest (clockScale L β) z N ∂clockH L β

/-- clk:normalized-measures
Use the same geometric test on the whole M law. -/
noncomputable def clockMTransform {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (z : 𝕜) : 𝕜 :=
  ∫ N, clockTest (clockScale L β) z N ∂clockM L β

/-- clk:normalized-measures
Subtract H after taking the two normalized transforms. -/
noncomputable def clockMCirc {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (z : 𝕜) : 𝕜 :=
  clockMTransform L β z - clockHTransform L β z

/-- clk:normalized-measures
Compare the total H mass with one. -/
noncomputable def clockDiscrepancyH (L : ℕ) (β : ℝ≥0) : ℝ :=
  clockHTransform L β (0 : ℝ) - 1

/-- clk:normalized-measures
Compare the centered M mass with three quarters and then subtract h. -/
noncomputable def clockDiscrepancyD (L : ℕ) (β : ℝ≥0) : ℝ :=
  clockMCirc L β (0 : ℝ) - 3 / 4 - clockDiscrepancyH L β

/-- Auxiliary for: clk:labelled-measure. -/
noncomputable def F18.exteriorLabels (L : ℕ) (β : ℝ≥0) (U : Finset Site) (b c : Site) :
    Measure (Site × Site) :=
  Measure.sum fun p : Site × Site =>
    ENNReal.ofReal (F18.contactSum L U b c fun x y => vertexDeficit L β U x p.1 y p.2) •
      Measure.dirac p

/-- clk:labelled-measure
The sign of the tested displacement is second exterior label minus first. -/
noncomputable def clockLabelledG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ) (β : ℝ≥0) (U : Finset Site) (b c : Site) (f : Site → E) : E :=
  ∫ p, f (p.2 - p.1) ∂F18.exteriorLabels L β U b c

/-- The unnormalized joint law records the seed (vertices and internal open bonds), its clock, and the
ordered pair of exterior labels. -/
noncomputable def clockLabelledMeasure (L : ℕ) (β : ℝ≥0) :
    Measure ((Finset Site × Finset Bond) × ℕ × Site × Site) :=
  F18.seedClockSum L β fun F E b c N =>
    (F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p)

/-- clk:labelled-measure
Test the displacement and the clock under their joint per-site law. -/
noncomputable def clockLabelledH {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0)
    (f : Site → 𝕜) (φ : ℕ → 𝕜) : 𝕜 :=
  ∫ p, f (p.2.2.2 - p.2.2.1) * φ p.2.1 ∂clockLabelledMeasure L β

/-- clk:spatial-observable
The exterior displacement vector is measured in correlation lengths. -/
noncomputable def clockDisplacement (L : ℕ) (β : ℝ≥0) (x' y' : Site) : EuclideanSpace ℝ (Fin 6) :=
  (corrLength L β)⁻¹ • latticeEuclid (y' - x')

/-- clk:spatial-observable
The raw squared Euclidean displacement contributes the additional divisor ξ². -/
noncomputable def clockSigma {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (z : 𝕜) : 𝕜 :=
  clockLabelledH L β (fun d => ((‖latticeEuclid d‖ ^ 2 : ℝ) : 𝕜)) (clockTest (clockScale L β) z) /
    ((cycleUnitU L β 2 * xiSqReal L β : ℝ) : 𝕜)

/-- clk:spatial-observable
Subtract twice the normalized H transform. -/
noncomputable def clockX {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (z : 𝕜) : 𝕜 :=
  clockSigma L β z - 2 * clockHTransform L β z

/-- Auxiliary for: clk:sources. Sum over ordered distinct exterior clusters in the same deleted
configuration. One mark on each exterior cluster gives the displacement, and the extra volume is
on the seed or the second exterior cluster. The three-cycle unit is already divided out. -/
noncomputable def F18.sourceLaw (L : ℕ) (β : ℝ≥0) : Measure (ℕ × ℕ × Site) :=
  F18.seedClockSum L β fun F _ b c N =>
    Measure.sum fun A : Finset Site => Measure.sum fun B : {B : Finset Site // B ≠ A} =>
      let A' := B.val
      let prob := percolationMeasure L β
        {ω | (A : Set Site) ∈ clustersOff F ω ∧ (A' : Set Site) ∈ clustersOff F ω}
      let weight := prob * ENNReal.ofReal (attachWeight L A b * attachWeight L A' c) *
        mergeRate L A A' * ENNReal.ofReal ((cycleUnitU L β 3)⁻¹)
      weight • (∑ x' ∈ A, ∑ y' ∈ A', Measure.dirac (N, F.card + A'.card, y' - x'))

/-- clk:sources
Both exterior vertices are summed with counting mass, in units of U₃. -/
noncomputable def clockCycleSource {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (φ : ℕ → 𝕜) : 𝕜 :=
  ∫ p, φ p.1 ∂F18.sourceLaw L β

/-- clk:sources
Insert the extra volume of the seed plus the second exterior cluster in units of ζ. -/
noncomputable def clockVolumeSource {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (φ : ℕ → 𝕜) : 𝕜 :=
  ∫ p, (p.2.1 : 𝕜) / (zetaReal L β : 𝕜) * φ p.1 ∂F18.sourceLaw L β

/-- clk:sources
Use the physical frequency k and the displacement from the first mark to the second. -/
noncomputable def clockPhasedSource (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℂ)
    (k : EuclideanSpace ℝ (Fin 6)) : ℂ :=
  ∫ p, Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1
    ∂F18.sourceLaw L β

/-- Take the negative physical-frequency Laplacian at zero and divide by ξ². This complex-linear test
convention includes real tests and complex geometric tests on the filter disk. -/
noncomputable def clockSpatialSource (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℂ) : ℂ :=
  -(Laplacian.laplacian (clockPhasedSource L β φ) 0) / (xiSqReal L β : ℂ)

/-- Used in clk:rhoH and clk:rhoM.
The contact starts in A; its other endpoint must be outside both A and U. -/
noncomputable def offAttachMoment (L : ℕ) (β : ℝ≥0) (U A : Finset Site) (j : ℕ+) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ U ∪ A},
    ENNReal.ofReal (attachWeight L A x) * offMoment L β (U ∪ A) j x

/-- Used in clk:rhoH and clk:rhoM.
Center the unrestricted first attachment moment at Gχ times the cluster size. -/
noncomputable def clockSigmaOne (L : ℕ) (β : ℝ≥0) (U A : Finset Site) : ℝ :=
  let S := (attachMoment L β A 1).toReal
  |S - flowG L β * chiReal L β * A.card| + S - (offAttachMoment L β U A 1).toReal

/-- Used in clk:rhoM.
The second-moment centering includes the log-time correction 1 + v/3. -/
noncomputable def clockSigmaTwo (L : ℕ) (β : ℝ≥0) (U A : Finset Site) : ℝ :=
  let S := (attachMoment L β A 2).toReal
  |S - flowG L β * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * A.card| +
    S - (offAttachMoment L β U A 2).toReal

/-- Auxiliary for: clk:rhoH, clk:rhoM. Average the two directed root insertions under the same
independent exterior sample off F. -/
noncomputable def F18.rootErrors (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site)
    (left right : Finset Site → Site → ℝ) : ℝ :=
  F18.contactSum L F b c fun x y =>
    ∫ ω, finLift (fun A => left A y) (clusterOff F ω x) +
      finLift (fun A => right A x) (clusterOff F ω y) ∂percolationMeasure L β

/-- Auxiliary for: clk:rhoH, clk:rhoM. Every exterior cluster C appears once with its merger rate from
F. -/
noncomputable def F18.mergerError (L : ℕ) (β : ℝ≥0) (F : Finset Site)
    (f : Finset Site → ℝ) : ℝ :=
  ∫ ω, ∑' C : clustersOff F ω, (mergeRate L F C).toReal * finLift f C ∂percolationMeasure L β

/-- Auxiliary for: clk:rhoH, clk:rhoM. The additional deletion changes both exterior root domains in
the contracted deficit. -/
noncomputable def F18.deficitChange (L : ℕ) (β : ℝ≥0) (F C : Finset Site) (j : ℕ+)
    (b c : Site) : ℝ :=
  |clockDeficit L β F 1 j b c - clockDeficit L β (F ∪ C) 1 j b c|

/-- Auxiliary for: clk:rhoH, clk:rhoM. Keep both terms inside the seed integral so that an insertion
of the seed size weights both. -/
noncomputable def F18.rhoHSeed (L : ℕ) (β : ℝ≥0) (F : Finset Site) : ℝ :=
  let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
  ∑ b ∈ F, ∑ c ∈ F, (F18.rootErrors L β F b c f f +
    F18.mergerError L β F fun C => F18.deficitChange L β F C 1 b c)

/-- clk:rhoH
The per-site average of the two unnormalized H error terms has no cycle-unit denominator. -/
noncomputable def clockRhoH (L : ℕ) (β : ℝ≥0) : ℝ :=
  clusterAverageReal L β (finLift (F18.rhoHSeed L β))

/-- clk:rhoM
The raw seed cardinality weights both H terms, and the extra factor two belongs to the y-root. -/
noncomputable def clockRhoM (L : ℕ) (β : ℝ≥0) : ℝ :=
  clusterAverageReal L β (finLift fun F =>
    F.card * F18.rhoHSeed L β F +
      ∑ b ∈ F, ∑ c ∈ F,
        (|(attachMoment L β F 1).toReal - flowG L β * chiReal L β * F.card| *
            clockDeficit L β F 1 1 b c +
          F18.mergerError L β F (fun C => C.card * F18.deficitChange L β F C 1 b c +
            F18.deficitChange L β F C 2 b c) +
          F18.rootErrors L β F b c
            (fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 2 y)
            (fun A x => (2 * A.card * clockSigmaOne L β F A + clockSigmaTwo L β F A) *
              momentDeletionIncrement L β F A 1 x)))

/-- clk:rank-one-errors
Each end contributes one size and one factor Gχ; only the second end has the jth moment. -/
noncomputable def clockPairDeficit (L : ℕ) (β : ℝ≥0) (j : ℕ+) (A B : Finset Site) : ℝ :=
  (∑' x : Site, ∑' y : Site,
    attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 j x y) /
    ((flowG L β * chiReal L β) ^ 2 * A.card * B.card * zetaReal L β ^ ((j : ℕ) - 1))

/-- clk:generator
The finite sum stops just before the current clock value. -/
noncomputable def clockGeneratorTest {𝕜 : Type*} [RCLike 𝕜] (φ : ℕ → 𝕜) (N : ℕ) : 𝕜 :=
  N * φ N + 2 * ∑ j ∈ Finset.range N, φ j

/-- clk:generator
Take an extended nonnegative supremum to allow an unbounded first difference. -/
noncomputable def clockDiscreteLip {E : Type*} [SeminormedAddCommGroup E] (φ : ℕ → E) : ℝ≥0∞ :=
  ⨆ N : ℕ, ‖φ (N + 1) - φ N‖ₑ

/-- clk:radial-law
The even cut order is fixed above the decorated-cycle threshold before choosing L. -/
def IsClockCutOrder (q : ℕ) : Prop := Even q ∧ 2700 < q ∧ 16 ≤ q

/-- clk:radial-law
The upper rank includes the second-moment companion cycles. -/
def clockMaxRank (q : ℕ) : ℕ := 3 * q + 8

/-- clk:radial-law
A cycle position carries zero, one, or two marks; the twice-marked weight is r + 2r². -/
noncomputable def clockMarkWeight (a : Fin 3) (r : ℝ) : ℝ :=
  ![1, r, r + 2 * r ^ 2] a

/-- clk:radial-law
The radial probability measure has density 3(1-r)² on the open unit interval; -/
noncomputable def clockRadialMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal (3 * (1 - r) ^ 2)

/-- clk:radial-law
The denominator is one at zero clock parameter. -/
noncomputable def clockRadialKernel {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) (r : ℝ) : 𝕜 :=
  (1 + z * (r : 𝕜))⁻¹

/-- clk:source-profiles
The single exterior mark contributes r against the radial probability measure. -/
noncomputable def clockCycleProfile {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  ∫ r, (r : 𝕜) * clockRadialKernel z r ∂clockRadialMeasure

/-- clk:source-profiles
The extra seed mark gives the term with two radial kernels. -/
noncomputable def clockVolumeProfile {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  ∫ r, (r : 𝕜) * (1 + 2 * r) * clockRadialKernel z r +
    (r : 𝕜) ^ 2 * clockRadialKernel z r ^ 2 ∂clockRadialMeasure

/-- clk:stationary-profiles
The mass of the radial law fixes the H profile at zero. -/
noncomputable def clockHProfile {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  ∫ r, clockRadialKernel z r ∂clockRadialMeasure

/-- clk:stationary-profiles
This is the stationary profile for the centered M transform. -/
noncomputable def clockMCircProfile {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  ∫ r, (r : 𝕜) * (2 * clockRadialKernel z r + clockRadialKernel z r ^ 2) ∂clockRadialMeasure

private theorem clockRadial_integral (f : ℝ → ℝ) :
    ∫ r, f r ∂clockRadialMeasure = ∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * f r := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  simp (disch := positivity) [ENNReal.toReal_ofReal, smul_eq_mul]

/-- The zero-clock value of the stationary H profile. -/
theorem clockHProfile_zero : clockHProfile (0 : ℝ) = 1 := by
  rw [clockHProfile, clockRadial_integral]
  calc
    _ = ∫ r in (0 : ℝ)..1, 3 - 6 * r + 3 * r ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r _
      simp [clockRadialKernel]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable; fun_prop)
        [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul 6 (fun x : ℝ => x)]
      norm_num

/-- The zero-clock value of the stationary centered M profile. -/
theorem clockMCircProfile_zero : clockMCircProfile (0 : ℝ) = 3 / 4 := by
  rw [clockMCircProfile, clockRadial_integral]
  calc
    _ = ∫ r in (0 : ℝ)..1, 9 * r - 18 * r ^ 2 + 9 * r ^ 3 := by
      apply intervalIntegral.integral_congr
      intro r _
      simp [clockRadialKernel]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable; fun_prop)
        [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul 9 (fun x : ℝ => x)]
      norm_num

/-- clk:positive-filter
Take the mth derivative in z at one quarter, with its signed Taylor coefficient weight. -/
noncomputable def clockFilter {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (m : ℕ) (f : 𝕜 → E) : E :=
  (((-1 / 4 : 𝕜) ^ m) / (m.factorial : 𝕜)) • iteratedDeriv m f (1 / 4 : 𝕜)

/-- clk:filter
The denominator has one more power than the numerator. -/
noncomputable def clockFilterKernel (m : ℕ) (r : ℝ) : ℝ :=
  (r / 4) ^ m / (1 + r / 4) ^ (m + 1)

/-- The filtered radial kernel at the right endpoint. -/
theorem clockFilterKernel_one (m : ℕ) : clockFilterKernel m 1 = 4 / 5 * (1 / 5) ^ m := by
  rw [clockFilterKernel, show 1 + (1 : ℝ) / 4 = 5 / 4 by norm_num, pow_succ, ← div_div, ← div_pow]
  norm_num
  ring

/-- clk:filter
The alpha coefficient uses Lebesgue measure on the unit interval and weight 2(1-r). -/
noncomputable def clockFilterAlpha (m : ℕ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockFilterKernel m r

/-- clk:filter
The kappa coefficient uses Lebesgue measure on the unit interval and weight 2r. -/
noncomputable def clockFilterKappa (m : ℕ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1, r * clockFilterKernel m r

/-- A term has a nonnegative polynomial power, exponential base at least one, and a positive decay
exponent. The display imposes no sign condition on the real coefficient. -/
structure ClockErrorTerm where
  coefficient : ℝ
  power : ℝ≥0
  base : Set.Ici (1 : ℝ)
  exponent : Set.Ioi (0 : ℝ)

/-- clk:error-class
The single finite list fixes every parameter before evaluating at any order m or scale x. -/
noncomputable def clockAdmissibleError (terms : List ClockErrorTerm) (m : ℕ) (x : ℝ) : ℝ :=
  (terms.map fun a => a.coefficient * (m : ℝ) ^ (a.power : ℝ) * (a.base : ℝ) ^ m *
    x ^ (a.exponent : ℝ)).sum

/-- The square is on the cluster of x, with y required to belong to that same cluster. The joint law
retains the seed for insertions of its normalized volume and is divided by U₂. -/
noncomputable def clockClosureMeasure (L : ℕ) (β : ℝ≥0) : Measure (Finset Site × ℕ) :=
  F18.seedClockSum L β fun F _ b c N =>
    let weight := ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β
    (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac (F, N)

/-- Test the normalized seed volume and its unscaled clock count; a clock-only test ignores the first
argument. -/
noncomputable def clockClosure {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (β : ℝ≥0) (φ : ℝ → ℕ → 𝕜) : 𝕜 :=
  ∫ p, φ (normalizedVolume L β p.1) p.2 ∂clockClosureMeasure L β

/-- clk:finite-resolvent
Variable zero is θ; its quadratic marking coefficient includes the factorial divisor two. -/
noncomputable def clockMarkingSeries {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) : MvPowerSeries (Fin 2) 𝕜 :=
  let θ := MvPowerSeries.X (R := 𝕜) (0 : Fin 2)
  1 + MvPowerSeries.C (r : 𝕜) * θ + MvPowerSeries.C ((clockMarkWeight 2 r / 2 : ℝ) : 𝕜) * θ ^ 2

/-- clk:finite-resolvent
Variable one is σ; retain all coefficients through degree two of the shifted z. -/
noncomputable def clockShiftSeries {𝕜 : Type*} [RCLike 𝕜] (n : ℝ) (z : 𝕜) : MvPowerSeries (Fin 2) 𝕜 :=
  let σ := MvPowerSeries.X (R := 𝕜) (1 : Fin 2)
  let u := 1 - z / (n : 𝕜)
  MvPowerSeries.C z - MvPowerSeries.C u * σ - MvPowerSeries.C (u / (2 * (n : 𝕜))) * σ ^ 2

/-- First invert as formal series, then keep total degree strictly below three, including the mixed
coefficient θσ exactly once. -/
noncomputable def clockFiniteResolvent {𝕜 : Type*} [RCLike 𝕜] (n : ℝ) (z : 𝕜) (r : ℝ) :
    MvPolynomial (Fin 2) 𝕜 :=
  MvPowerSeries.truncTotal 3
    ((clockMarkingSeries r)⁻¹ + MvPowerSeries.C (r : 𝕜) * clockShiftSeries n z)⁻¹

/-- Formal inversion is valid wherever the scalar radial kernel has no pole. -/
theorem clockFiniteResolvent_isUnit {𝕜 : Type*} [RCLike 𝕜] (n : ℝ) (z : 𝕜) (r : ℝ)
    (h : 1 + z * (r : 𝕜) ≠ 0) :
    IsUnit ((clockMarkingSeries r)⁻¹ + MvPowerSeries.C (r : 𝕜) * clockShiftSeries n z) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simpa [MvPowerSeries.constantCoeff_inv, clockMarkingSeries, clockShiftSeries, mul_comm] using h

/-- Auxiliary for: clk:coupled#discrepancy-integrals.
Keep the endpoints in log-time and integrate over the corresponding subcritical intensities. The
Jacobian dl/dβ = Gχ gives exactly the coupling-weighted time integral without choosing an inverse
to log-susceptibility. -/
noncomputable def F18.weightedTimeIntegral (L : ℕ) (s t : ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  let mass (a b : ℝ) :=
    ∫ v in {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
        flowTime L v ∈ Set.Ioc a b},
      flowLambda L v * f v.toNNReal * (flowG L v * chiReal L v)
  mass s t - mass t s

/-- clk:coupled
The time integral of h carries one factor of the running coupling. -/
noncomputable def clockIntegralH (L : ℕ) (s t : ℝ) : ℝ :=
  F18.weightedTimeIntegral L s t (clockDiscrepancyH L)

/-- clk:coupled
The time integral of d uses the same coupling and log-time endpoints as the h integral. -/
noncomputable def clockIntegralD (L : ℕ) (s t : ℝ) : ℝ :=
  F18.weightedTimeIntegral L s t (clockDiscrepancyD L)

end Z6

end
