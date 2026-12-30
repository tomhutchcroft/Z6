module

public import Mathlib
public import Z6.Statements.LogarithmicCorrections
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.EntryStanding
public import Z6.External.BK
public import Z6.External.Harris
public import Z6.Model.Monotonicity
public import Z6.Foundations.ClusterConditioning
public import Z6.Foundations.UniformIntegrability
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.SwitchingLemma
public import Z6.Assembly.AugmentedProvisionalBoundsAtAllSubcriticalTimes
public import Z6.Assembly.ScalarFourierProfileComparison
public import Z6.Assembly.MarkedKernelRatioProfile
public import Z6.Assembly.PolynomiallyBoundedAttachmentForm
public import Z6.Assembly.FixedRankScalarCycleLaws
public import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
public import Z6.Proofs.UniformPivotalTailBoundsAlt
public import Z6.Proofs.PivotalShortStretchBoundAux
public import Z6.Evolution.FutureDistinctSeedMeanMassAux
public import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
public import Z6.Assembly.MarkedFourierEnvelopeOfContraction
public import Z6.Assembly.MarkContractionAtThreeFifths
public import Z6.Assembly.EvenKernelFourVertexTest
public import Z6.Assembly.TwoPointFourierEnergyFeedback
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.ScaleExponentLowerBound
public import Z6.Assembly.MarkedRowCrudeSquareBound
public import Z6.Assembly.MarkedEnergyMultiplierFlow
public import Z6.Assembly.EndpointAndFourierEnergyFeedback
public import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
public import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
public import Z6.Proofs.MarkedEnergyCenteredForcingV4
public import Z6.Proofs.MarkedEnergyDirectForcingV2
public import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
public import Z6.Proofs.StoppedLateFourierBounds

/-!
# Pointwise two-point function on ℤ⁶: shared definitions

Notation used in all files of this directory. Fix a range `L`. The clock is the flow time
`t = log χ(β)`, with inverse `intAt L`, and the correlation length at time `t` is `len L t`.
Labels in the docstrings refer to the LaTeX source of the paper.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-! ### Sites, configurations and shapes -/

/-- Sites of the lattice `ℤ⁶`. -/
abbrev Pt := Fin 6 → ℤ

/-- Six-dimensional Euclidean space. Its volume is Lebesgue measure. -/
abbrev Vec := EuclideanSpace ℝ (Fin 6)

/-- Bond configurations; `true` means open. -/
abbrev Config := Bond → Bool

/-- Sets of sites, used as values of clusters. -/
abbrev Shape := Set Pt

/-- The Euclidean length `|x|` of a site. -/
def rad (x : Pt) : ℝ := ‖latticeEuclid x‖

/-- The number of sites of a shape as a real number; zero for an infinite shape. -/
def sizeR (A : Shape) : ℝ := (A.encard : ℝ≥0∞).toReal

/-! ### The two-point function and the clock -/

/-- The intensity `β` lies strictly below the critical intensity. -/
def Subcritical (L : ℕ) (β : ℝ≥0) : Prop := (β : ℝ≥0∞) < criticalIntensity L

/-- The two-point function `τ_β(x)` as a real number. -/
def tau (L : ℕ) (β : ℝ≥0) (x : Pt) : ℝ := (twoPoint L β x).toReal

/-- The inverse clock: the subcritical intensity with flow time `t`. For `L ≥ 1` and `t ≥ 0` it
exists and is unique (`intAt_spec`, `intAt_flowTime`). -/
def intAt (L : ℕ) (t : ℝ) : ℝ≥0 :=
  Classical.epsilon fun β : ℝ≥0 => Subcritical L β ∧ flowTime L β = t

/-- The correlation length `ξ` at time `t`. -/
def len (L : ℕ) (t : ℝ) : ℝ := corrLength L (intAt L t)

/-- The time `T(r)` at which the correlation length equals `r`. For large `r` it exists and is
unique (`lateScales`). -/
def hitTime (L : ℕ) (r : ℝ) : ℝ :=
  Classical.epsilon fun t : ℝ => 0 < t ∧ len L t = r

/-- The amplitude `S = ξ² / χ` at the time `T(r)`. -/
def runS (L : ℕ) (r : ℝ) : ℝ := flowS L (intAt L (hitTime L r))

/-- The gauge `U(r) = (2 log r)^(1/21) / r⁴`, the size of the critical two-point function. -/
def gaugeU (r : ℝ) : ℝ := (2 * Real.log r) ^ (1 / 21 : ℝ) / r ^ 4

/-- The scaled law `ξ⁶ μ_β(x)`, where `μ_β = τ_β / χ`. -/
def scaledMu (L : ℕ) (β : ℝ≥0) (x : Pt) : ℝ :=
  corrLength L β ^ 6 * normalizedTwoPoint L β x

/-- The scaled merger law `ξ⁶ σ_β(x)`. -/
def scaledSigma (L : ℕ) (β : ℝ≥0) (x : Pt) : ℝ :=
  corrLength L β ^ 6 * sigmaLaw L β x

/-! ### Contacts between clusters -/

/-- The scale `M_* = χ ξ⁶ / ζ²` of the contact between two clusters. -/
def contactMult (L : ℕ) (β : ℝ≥0) : ℝ :=
  chiReal L β * corrLength L β ^ 6 / zetaReal L β ^ 2

/-- The weight `a = j / (e^{β j} - 1)`: the interaction `j` of an allowed bond times the ratio
of its probabilities of being closed and open. -/
def aBond (L : ℕ) (β : ℝ≥0) : ℝ :=
  entryJ L / (Real.exp (β * entryJ L) - 1)

/-- The scale `n = G χ / a` of the number of separating bonds. -/
def nCut (L : ℕ) (β : ℝ≥0) : ℝ :=
  flowG L β * chiReal L β / aBond L β

/-- The contact `W(A, B) = ∑_{u ∈ A, v ∈ B} J(v - u)` as a real number. -/
def contact (L : ℕ) (A B : Shape) : ℝ := (mergeRate L A B).toReal

/-- The expectation of `f(K(0), K(x))` on the event that the two clusters are distinct. -/
def pinnedMean (L : ℕ) (β : ℝ≥0) (x : Pt) (f : Shape → Shape → ℝ) : ℝ :=
  ∫ ω, (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
    ∂percolationMeasure L β

/-- The sum of `f` over ordered pairs of distinct clusters, per site of the lattice. -/
def pairMass (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β fun ω A =>
    ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, f A B

/-- The pair bracket `pairMass` of a real function, cut off at zero from below. -/
def pairBracket (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ) : ℝ≥0∞ :=
  pairMass L β fun A B => ENNReal.ofReal (f A B)

/-- The Fourier mark of a shape multiplied by its normalised volume. -/
def substMark (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Shape) : ℂ :=
  (normalizedVolume L β A : ℂ) * fourierMark θ A

/-! ### The heat kernel and the profiles -/

/-- The heat kernel in dimension six at time `s` and distance `r`, with variance `s / 6`
in each coordinate. -/
def heat (s r : ℝ) : ℝ := (3 / (Real.pi * s)) ^ 3 * Real.exp (-3 * r^2 / s)

/-- The massive profile `F(z) = ∫_0^∞ p_s(1) e^{-z² s} ds`. It equals `massiveProfile`. -/
def profileF (z : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), heat s 1 * Real.exp (-(z^2) * s)

/-- The kernel `H(r) = ∫_0^∞ s e^{-s} p_s(r) ds`, with transform the square of the mean field
profile. -/
def kernelH (r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s * Real.exp (-s) * heat s r

/-- The centred Gaussian density with variance `d²` in each coordinate. -/
def gauss (d : ℝ) (x : Vec) : ℝ := heat (6 * d^2) ‖x‖

/-! ### The quantities in the main theorem -/

/-- The ratio `r / ξ(β)`, and zero at criticality. At `β = 0` it is only a placeholder: the endpoint
tests in `radialProfile` and `decayFactor` take precedence. -/
def scaledRadius (L : ℕ) (β : ℝ≥0) (r : ℝ) : ℝ :=
  if (β : ℝ≥0∞) = criticalIntensity L then 0 else r / corrLength L β

/-- The limit profile `F(r / ξ(β))`, with value zero at `β = 0`. -/
def radialProfile (L : ℕ) (β : ℝ≥0) (r : ℝ) : ℝ :=
  if β = 0 then 0 else profileF (scaledRadius L β r)

/-- The decay factor `(1 + 1/ξ)^{-c r}`, with value zero at `β = 0` and one at criticality. -/
def decayFactor (L : ℕ) (β : ℝ≥0) (c r : ℝ) : ℝ :=
  if β = 0 then 0 else if (β : ℝ≥0∞) = criticalIntensity L then 1
  else (1 + (corrLength L β)⁻¹) ^ (-c * r)

/-- The rescaled two-point function `|x|⁴ S_{T(|x|)} τ_β(x)`. -/
def rescaledTau (L : ℕ) (β : ℝ≥0) (x : Pt) : ℝ :=
  rad x ^ 4 * runS L (rad x) * tau L β x

/-- The constant `cS` is the amplitude of `S`: `S ~ cS t^{-1/21}` as `β` increases to `βc`. -/
def SAmplitude (L : ℕ) (βc : ℝ≥0) (cS : ℝ) : Prop :=
  0 < cS ∧ ((fun β : ℝ≥0 => flowS L β) ~[𝓝[<] βc]
    (fun β => cS * flowTime L β ^ (-(1/21) : ℝ)))

/-! ### Rerooting, separating bonds and exposure -/

/-- The number of `u ∈ A` with `u + x ∈ B`. It counts the ways to reroot a labelled pair. -/
def shiftCount (A B : Shape) (x : Pt) : ℝ≥0∞ :=
  ∑' u : A, if (u : Pt) + x ∈ B then (1 : ℝ≥0∞) else 0

/-- The sum of a test `b` over the open bonds separating `0` from `x`. The test sees the
configuration with the bond closed, and the end points ordered from the side of `0`. -/
def openTest (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (ω : Config) : ℝ≥0∞ :=
  ∑' u : Pt, ∑' v : Pt, if h : u ≠ v then
    let e : Bond := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩
    let σ := Function.update ω e false
    if e ∈ pivotalBonds ω 0 x ∧ u ∈ cluster σ 0 then b σ u v else 0
  else 0

/-- The sum of a test `b`, weighted by the interaction, over the bonds between the clusters of `0`
and of `x` when these are distinct. -/
def closedTest (L : ℕ) (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (ω : Config) : ℝ≥0∞ :=
  if cluster ω 0 = cluster ω x then 0 else
    ∑' u : cluster ω 0, ∑' v : cluster ω x,
      ENNReal.ofReal (interaction L ((v : Pt) - (u : Pt))) * b ω u v

/-- Convolution on the lattice. -/
def latticeConv (f g : Pt → ℝ) (x : Pt) : ℝ := ∑' u, f u * g (x-u)

/-- The event `P` depends only on the bonds with an end point in `B`. -/
def Incident (B : Finset Pt) (P : Set Config) : Prop :=
  ∀ ω ω' : Config, (∀ e : Bond, (∃ a ∈ B, a ∈ e.1) → ω e = ω' e) →
    (ω ∈ P ↔ ω' ∈ P)

/-- The cluster of the origin after closing the bond `e`. -/
def originSide (ω : Config) (e : Bond) : Shape :=
  cluster (Function.update ω e false) 0

/-- The weak bound of order `3/2` for a law `μ` spread over about `a` sites, with constant `B`. -/
def WeakBound (a B : ℝ) (μ : Pt → ℝ) : Prop :=
  ∀ E : Finset Pt, (∑ x ∈ E, μ x) ≤ B * ((E.card : ℝ) / a) ^ (1/3 : ℝ)

/-- The mean field profile `1 / (1 + (|θ| ξ)² / 12)`. -/
def profileAt (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  1 / (1 + (torusFreqNorm θ * corrLength L β)^2 / 12)

/-! ### Exponential tilting

Only positive coordinate directions occur. The others follow by reflection. The tilt `b` is measured
in lattice units. -/

/-- The exponential weight `e^{b u_i}`. -/
def expWeight (i : Fin 6) (b : ℝ) (u : Pt) : ℝ := Real.exp (b * (u i : ℝ))

/-- The normalised two-point function with the exponential weight. -/
def tilted (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (u : Pt) : ℝ :=
  normalizedTwoPoint L β u * expWeight i b u

/-- The average `X_b(A)` of the exponential weight over a shape. -/
def expMean (i : Fin 6) (b : ℝ) (A : Shape) : ℝ :=
  (∑' u : A, expWeight i b u) / sizeR A

/-- The contact operator applied to the exponential average. -/
def Drow (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (A : Shape) : ℝ :=
  (contactOperator L β (fun B => (expMean i b B : ℂ)) A).re

/-- The configuration restricted to the box of radius `R` about `y`. In `boxExit` it is used for the
later path only: the earlier cluster is taken off `A` in the full lattice. -/
def boxConfig (R : ℕ) (y : Pt) (ω : Config) : Config :=
  fun e => if ∀ x ∈ e.1, ∀ i : Fin 6, |x i - y i| ≤ (R : ℤ) then ω e else false

/-- The connection probability from `x` to `y` off `A` inside the box of radius `R` about `y`. -/
def boxTau (L : ℕ) (γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) : ℝ :=
  (percolationMeasure L γ {ω | y ∈ clusterOff A (boxConfig R y ω) x}).toReal

/-- The rate factor `κ = (1 - e^{-(γ - β) j}) / j`: a closed bond opens between the intensities `β`
and `γ` with probability `κ J`. -/
def kappa (L : ℕ) (β γ : ℝ≥0) : ℝ :=
  (1 - Real.exp (-((γ : ℝ) - (β : ℝ)) * entryJ L)) / entryJ L

/-- The charge of an exposed cluster `B`: either it contains the target `y`, or a fresh bond leaves
it for the last time and connects to `y` off `B` in the box. -/
def exitCharge (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (y : Pt) : Shape → ℝ :=
  finLift fun B =>
    (if y ∈ B then 1 else 0) + kappa L β γ *
      ∑ u ∈ B, ∑' v : Pt, interaction L (v-u) * boxTau L γ R B v y

/-- The exponential moment of one step. -/
def stepTilt (L : ℕ) (i : Fin 6) (b : ℝ) : ℝ :=
  ∑' v, interaction L v * expWeight i b v

/-- The excess of the tilted row over the multiplier `g`, tested against the opposite tilt. -/
def positiveError (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b g : ℝ) : ℝ≥0∞ :=
  volumeBiased L β fun C => ENNReal.ofReal
    (expMean i b C * max (Drow L β i (-b) C - g * expMean i (-b) C) 0)

/-! ### Gaussian smoothing -/

/-- The kernel `H` smoothed at scale `d`. -/
def smoothKernelH (d r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s * Real.exp (-s) * heat (s + 6*d^2) r

/-- The plane wave `e^{i y·u}`. -/
def wavePhase (y u : Vec) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, y i * u i : ℝ) : ℂ))

/-- The inverse transform of the `k`-th power of the mean field profile, cut off at frequency
`1/d`. -/
def invG (d : ℝ) (k : ℕ) (y : Vec) : ℂ :=
  (∫ u : Vec, wavePhase y u *
    ((Real.exp (-(d^2) * ‖u‖^2 / 2) * profilePsi u ^ k : ℝ) : ℂ)) /
      ((2 * Real.pi : ℝ) : ℂ)^6

/-- The contact divided by its typical size `G χ / M_*`. -/
def rescaledContact (L : ℕ) (β : ℝ≥0) (A B : Shape) : ℝ :=
  contactMult L β * contact L A B / (flowG L β * chiReal L β)

/-- The smoothed contact: the Gaussian of width `d ξ` summed over pairs of sites. -/
def approxContact (L : ℕ) (β : ℝ≥0) (d : ℝ) (A B : Shape) : ℝ :=
  (∑' u : A, ∑' v : B,
    gauss d ((corrLength L β)⁻¹ • latticeEuclid ((v : Pt) - (u : Pt)))) /
      zetaReal L β ^ 2

/-- Both shapes have normalised volume at least `h`. -/
def BothLarge (L : ℕ) (β : ℝ≥0) (h : ℝ) (A B : Shape) : Prop :=
  h ≤ normalizedVolume L β A ∧ h ≤ normalizedVolume L β B

/-- The mean square distance between the contact and its Gaussian smoothing. -/
def contactSqErr (L : ℕ) (β : ℝ≥0) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (corrLength L β ^ 6 / contactMult L β ^ 2) * pairBracket L β (fun A B =>
    normalizedVolume L β A * normalizedVolume L β B *
    (rescaledContact L β A B - approxContact L β d A B)^2)

/-- The property `P L α C t` holds for large `L`, every small `α`, some `C` and all late times `t`,
chosen in this order. The constant may depend on `α`. -/
def EventuallyThin (P : ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ a : ℝ, 0 < a ∧ ∀ α ∈ Ioo (0 : ℝ) a,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, P L α C t

/-- The displacement mass on small clusters with many bonds separating `0` from `u`. -/
def rarePiece (L : ℕ) (β : ℝ≥0) (h : ℝ) (u : Pt) : ℝ :=
  (percolationMeasure L β {ω | u ∈ cluster ω 0 ∧
    ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal (h * zetaReal L β) ∧
    ⌈nCut L β * h^(1/4 : ℝ)⌉₊ ≤ 2 * pivotalDist ω 0 u}).toReal / chiReal L β

/-- The contribution of `rarePiece` to the scaled merger law. -/
def rareTerm (L : ℕ) (β : ℝ≥0) (h : ℝ) (x : Pt) : ℝ :=
  2 * (flowG L β)⁻¹ * corrLength L β ^ 6 *
    latticeConv (interaction L) (latticeConv (rarePiece L β h) (normalizedTwoPoint L β)) x

/-- The law `μ * μ` smoothed by the Gaussian of width `d ξ`: two independent displacements. -/
def gaussSmoothing (L : ℕ) (β : ℝ≥0) (d : ℝ) (x : Pt) : ℝ :=
  ∑' u : Pt, ∑' v : Pt, normalizedTwoPoint L β u * normalizedTwoPoint L β v *
    gauss d ((corrLength L β)⁻¹ • latticeEuclid (x - u - v))

/-- The difference between two independent clusters and two distinct clusters with marked sites
`z.1` and `z.2`. The second displacement is measured from the target `x`. -/
def pairLoss (L : ℕ) (β : ℝ≥0) (x : Pt) (z : Pt × Pt) : ℝ :=
  normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2) -
    (percolationMeasure L β {ω | z.1 ∈ cluster ω 0 ∧ z.2 ∈ cluster ω x ∧
      cluster ω 0 ≠ cluster ω x}).toReal / chiReal L β ^ 2

/-! ### Integration in time -/

/-- The error envelope `z^η e^{-k z}`. -/
def envelope (η k z : ℝ) : ℝ := z^η * Real.exp (-k*z)

/-- The two-point function at time `t` relative to the gauge `U`. -/
def relTau (L : ℕ) (x : Pt) (t : ℝ) : ℝ := tau L (intAt L t) x / gaugeU (rad x)

/-- The quantity `D_N`: one plus the supremum of `relTau` at time `N` over `|x| ≥ 2`. The family is
bounded for large `L` and `N ≥ 0` (`Main.Clock.bdd`). -/
def supRel (L : ℕ) (N : ℝ) : ℝ :=
  1 + ⨆ (x : {x : Pt // 2 ≤ rad x}), relTau L x.val N

/-- The factor `A_t = χ / (ξ⁶ U(r))` between the time derivative of `relTau` and the scaled merger
law. -/
def unitFactor (L : ℕ) (t r : ℝ) : ℝ :=
  chiReal L (intAt L t) / (len L t ^ 6 * gaugeU r)

/-! ### The conclusions -/

/-- The rescaled two-point function is uniformly close to its profile for all `β ≤ βc`. -/
def AdditiveForm (L : ℕ) (βc : ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x : Pt, R ≤ rad x →
    ∀ β : ℝ≥0, β ≤ βc → |rescaledTau L β x - radialProfile L β (rad x)| < ε

/-- The ratio to the profile tends to one, uniformly for bounded `|x| / ξ`. -/
def RelativeForm (L : ℕ) (βc : ℝ≥0) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x : Pt, R ≤ rad x →
    ∀ β : ℝ≥0, 0 < β → β ≤ βc → scaledRadius L β (rad x) ≤ B →
      |rescaledTau L β x / radialProfile L β (rad x) - 1| < ε

/-- The critical asymptotics with amplitude `3 · 2^{1/21} / (π³ cS)`. -/
def CriticalForm (L : ℕ) (βc : ℝ≥0) (cS : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x : Pt, R ≤ rad x →
    |tau L βc x / ((3 * (2 : ℝ) ^ (1/21 : ℝ) / (Real.pi^3 * cS)) *
      (Real.log (rad x)) ^ (1/21 : ℝ) / rad x ^ 4) - 1| < ε

/-- The bounds at every radius: both sides at criticality, and the decay factor below it. -/
def UniformBounds (L : ℕ) (βc : ℝ≥0) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Pt, 2 ≤ rad x →
    c * gaugeU (rad x) ≤ tau L βc x ∧
    ∀ β : ℝ≥0, β ≤ βc →
      tau L β x ≤ C * gaugeU (rad x) * decayFactor L β c (rad x)

end Z6.TwoPoint
end
