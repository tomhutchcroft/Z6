module

public import Z6.Foundations.TwoPoint
public import Z6.Foundations.Brackets
public import Z6.Foundations.CovarianceSign

/-!
# Definitions of Section 2 (cluster evolution and stopped transport)

## Carriers and conventions

* Percolation off `U` is `closeAt U` under `percolationMeasure`; its cluster of a root `x ∉ U` is
  `K_x^U`, and a deleted root `x ∈ U` has the empty cluster, which is the paper's convention
  "deleted roots have moment zero".
* The clusters `B` summed over in a bracket, or met off a cluster, are `Set`s of sites (the open
clusters of a configuration); `W(A,B)` is in `ℝ≥0∞` and is defined for all sets.
* The frequency is `θ ∈ UnitAddTorus (Fin 6)` with `k = 2πθ` and `e^(ik·x) = mFourier x θ`, as in
`Z6.Foundations.TwoPoint`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-! ### Lattice notation -/

/-- A site of `ℤ⁶` as a point of `ℝ⁶`, so that `‖latticeEuclid z‖ = |z|` is the Euclidean length
(norms without subscript are Euclidean).

Auxiliary for: sec:foundations#loss-definitions, sec:spatial#sigma-moments,
sec:spatial#sigma-A-measure -/
noncomputable def latticeEuclid (z : Fin 6 → ℤ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i => ((z i : ℤ) : ℝ))

/-- The merger rate `W(A,B) = ∑_(a ∈ A, b ∈ B) J(b - a)` of two sets of sites, in `ℝ≥0∞` (each term is
`J ≥ 0`).

Auxiliary for: sec:foundations#loss-definitions, sec:foundations#variance-definitions,
ana:boundary-form#measure-M -/
noncomputable def mergeRate (L : ℕ) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' a : A, ∑' b : B, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))

/-- The open clusters of a configuration.

Auxiliary for: sec:foundations#loss-definitions -/
def clusters (ω : Bond → Bool) : Set (Set (Fin 6 → ℤ)) :=
  Set.range (cluster ω)

/-- The cluster `K_x^U` of `x` for percolation off a finite deleted set `U`; a deleted root `x ∈ U`
has the empty cluster.

Auxiliary for: sec:foundations#loss-definitions, sec:foundations#variance-definitions -/
def clusterOff (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    Set (Fin 6 → ℤ) :=
  {y | x ∉ U ∧ y ∈ cluster (closeAt U ω) x}

/-- The open clusters of percolation off `U`: the clusters `K_x^U` of the roots `x ∉ U`.

Auxiliary for: sec:foundations#variance-definitions, ana:boundary-form#measure-M -/
def clustersOff (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : Set (Set (Fin 6 → ℤ)) :=
  {B | ∃ x, x ∉ U ∧ B = cluster (closeAt U ω) x}

/-- The two-point function off `U`, `τ^U(x,y) = P^U(x ↔ y)`.

Auxiliary for: sec:foundations#loss-definitions, ana:section#deleted-sigma-h -/
noncomputable def twoPointOff (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    ℝ≥0∞ :=
  percolationMeasure L β {ω | y ∈ clusterOff U ω x}

/-- The value `0` on an infinite set is never seen: those brackets give an infinite cluster the weight
`0` (`F/⊤ = 0`, `(⊤).toReal = 0`), and below `β_c` the root cluster is finite almost surely.

Auxiliary for: sec:foundations#loss-definitions, sec:foundations#variance-definitions -/
noncomputable def finLift {R : Type*} [Zero R] (F : Finset (Fin 6 → ℤ) → R) :
    Set (Fin 6 → ℤ) → R :=
  open Classical in fun K => if h : K.Finite then F h.toFinset else 0

theorem finLift_coe {R : Type*} [Zero R] (F : Finset (Fin 6 → ℤ) → R) (A : Finset (Fin 6 → ℤ)) :
    finLift F (A : Set (Fin 6 → ℤ)) = F A := by
  simp [finLift]

/-- Auxiliary for: sec:foundations#loss-definitions -/
noncomputable def vbCov (L : ℕ) (β : ℝ≥0) (f g : Finset (Fin 6 → ℤ) → ℝ) : ℝ :=
  volumeBiasedReal L β (finLift fun A =>
    (f A - volumeBiasedReal L β (finLift f)) * (g A - volumeBiasedReal L β (finLift g)))

/-- Auxiliary for: sec:foundations#loss-definitions -/
noncomputable def secondBiasedMean (L : ℕ) (β : ℝ≥0) (F : Finset (Fin 6 → ℤ) → ℝ) : ℝ :=
  clusterAverageReal L β (fun K => ((K.encard : ℝ≥0∞).toReal) ^ 3 * finLift F K) /
    (volumeMoment L β 2).toReal

/-- The variance under the doubly biased law, `Var_[2](f) = Ê^[2][(f - Ê^[2] f)²]`.

Auxiliary for: sec:foundations#loss-definitions -/
noncomputable def secondBiasedVar (L : ℕ) (β : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℝ) : ℝ :=
  secondBiasedMean L β fun A => (f A - secondBiasedMean L β f) ^ 2

/-! ### Conditioning on a cluster (notation of `sec:foundations#cluster-conditioning`) -/

/-- `m_k^U(x) = 𝔼^U|K_x^U|^k`; it vanishes at a deleted root for `k ≥ 1`.

sec:foundations -/
noncomputable def offMoment (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (k : ℕ)
    (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β

theorem clusterOff_of_mem {U : Finset (Fin 6 → ℤ)} {x : Fin 6 → ℤ} (hx : x ∈ U)
    (ω : Bond → Bool) : clusterOff U ω x = ∅ := by
  ext y
  simp [clusterOff, hx]

theorem clusterOff_of_notMem {U : Finset (Fin 6 → ℤ)} {x : Fin 6 → ℤ} (hx : x ∉ U)
    (ω : Bond → Bool) : clusterOff U ω x = cluster (closeAt U ω) x := by
  ext y
  simp [clusterOff, hx]

/-- Deleted roots have moment zero. -/
theorem offMoment_of_mem (L : ℕ) (β : ℝ≥0) {U : Finset (Fin 6 → ℤ)} {x : Fin 6 → ℤ}
    (hx : x ∈ U) {k : ℕ} (hk : k ≠ 0) : offMoment L β U k x = 0 := by
  simp [offMoment, clusterOff_of_mem hx, hk]

/-- `S_k(A) = ∑_(x ∉ A) J_A(x) 𝔼^A|K_x^A|^k`.

Auxiliary for: sec:foundations#loss-definitions, sec:foundations#variance-definitions -/
noncomputable def attachMoment (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (k : ℕ) : ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x

/-- `D_k(A) = S_k(A)/(G |A| m_k)`, the normalized attachment rates.

Auxiliary for: sec:foundations#loss-definitions, sec:foundations#variance-definitions -/
noncomputable def attachRate (L : ℕ) (β : ℝ≥0) (k : ℕ) (A : Finset (Fin 6 → ℤ)) : ℝ :=
  (attachMoment L β A k).toReal / (flowG L β * A.card * (volumeMoment L β k).toReal)

/-! ### Deficits and losses (`sec:foundations#loss-definitions`) -/

/-- The two-root exterior deficit `q_kl^U(x,y) = m_k^U(x) m_l^U(y) - 𝔼^U[|K_x^U|^k |K_y^U|^l; K_x^U ≠
K_y^U]`. -/
noncomputable def offDeficit (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (k l : ℕ)
    (x y : Fin 6 → ℤ) : ℝ :=
  (offMoment L β U k x).toReal * (offMoment L β U l y).toReal -
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) ^ k * ((clusterOff U ω y).encard : ℝ≥0∞) ^ l
        ∂percolationMeasure L β).toReal

/-- The vertex-resolved deficit `D^U(x,x';y,y') = τ^U(x,x') τ^U(y,y') - P^U(x ↔ x', y ↔ y', x ↮ y)`. -/
noncomputable def vertexDeficit (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (x x' y y' : Fin 6 → ℤ) : ℝ :=
  (twoPointOff L β U x x' * twoPointOff L β U y y').toReal -
    (percolationMeasure L β
      {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}).toReal

/-- The boundary-contracted deficit `q_kl(A) = ∑_(x,y ∉ A) J_A(x) J_A(y) [𝔼^A|K_x^A|^k 𝔼^A|K_y^A|^l -
𝔼^A(|K_x^A|^k |K_y^A|^l 1(K_x^A ≠ K_y^A))]`. The sums are finite: `J_A` has finite support. -/
noncomputable def boundaryDeficit (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (k l : ℕ) : ℝ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
    attachWeight L A x * attachWeight L A y * offDeficit L β A k l x y

/-- `P = ⟨∑_(B ≠ A) a b W(A,B)²⟩`, `B` over the other open clusters.

sec:foundations -/
noncomputable def lossP (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  rootBracket L β fun ω A =>
    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B ^ 2

/-- `Q = ⟨q₁₁⟩`.

sec:foundations -/
noncomputable def lossQ (L : ℕ) (β : ℝ≥0) : ℝ :=
  clusterAverageReal L β (finLift fun A => boundaryDeficit L β A 1 1)

/-- `P₂ = ⟨∑_(B ≠ A) a² b W(A,B)²⟩`.

sec:foundations -/
noncomputable def lossP2 (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  rootBracket L β fun ω A =>
    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) ^ 2 * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B ^ 2

/-- The centre `c_A = a⁻¹ ∑_(x ∈ A) x` of a finite cluster.

sec:foundations -/
noncomputable def clusterCentre (A : Finset (Fin 6 → ℤ)) : EuclideanSpace ℝ (Fin 6) :=
  (A.card : ℝ)⁻¹ • ∑ x ∈ A, latticeEuclid x

/-- `I_A = ∑_(x ∈ A) |x - c_A|²`.

sec:foundations -/
noncomputable def clusterInertia (A : Finset (Fin 6 → ℤ)) : ℝ :=
  ∑ x ∈ A, ‖latticeEuclid x - clusterCentre A‖ ^ 2

/-- The exterior attachment measure `s_A(z) = ∑_(x ∉ A) J_A(x) P^A(x ↔ z)`.

sec:foundations -/
noncomputable def attachMeasure (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x z

/-- The first moment `p_A = ∑_z (z - c_A) s_A(z)` of `s_A` about `c_A`, a vector of `ℝ⁶` (a Bochner
sum; summable below `β_c`). -/
noncomputable def attachFirstMoment (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    EuclideanSpace ℝ (Fin 6) :=
  ∑' z, (attachMeasure L β A z).toReal • (latticeEuclid z - clusterCentre A)

/-- The second moment `T_A = ∑_z |z - c_A|² s_A(z)` of `s_A` about `c_A`.

sec:foundations -/
noncomputable def attachSecondMoment (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) * attachMeasure L β A z

/-- The displacement loss `𝒫(z) = ⟨∑_(B ≠ A) W(A,B)² ∑_(u ∈ A, v ∈ B) 1(v - u = z)⟩`. -/
noncomputable def lossPDisp (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  rootBracket L β fun ω A =>
    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
      mergeRate L A B ^ 2 *
        ∑' u : A, ∑' v : (B : Set (Fin 6 → ℤ)),
          if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0

/-- The displacement deficit `𝒬(z) = ⟨∑_(x,y) J_A(x) J_A(y) ∑_u [τ^A(x,u) τ^A(y,u+z) - P^A(x ↔ u, y
↔ u+z, K_x^A ≠ K_y^A)]⟩`. The roots are written over `x, y ∉ A`, as in `q_kl(A)`; with the
convention that a deleted root has the empty cluster (`τ^A(x,·) = 0` for `x ∈ A`) the terms with a
root in `A` vanish anyway, so this is the paper's unrestricted sum. -/
noncomputable def lossQDisp (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) : ℝ :=
  clusterAverageReal L β (finLift fun A =>
    ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
      attachWeight L A x * attachWeight L A y *
        ∑' u : Fin 6 → ℤ,
          ((twoPointOff L β A x u * twoPointOff L β A y (u + z)).toReal -
            (percolationMeasure L β {ω | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
              clusterOff A ω x ≠ clusterOff A ω y}).toReal))

/-- `𝓡 = 𝒫 + 2𝒬`.

sec:foundations -/
noncomputable def lossRDisp (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) : ℝ :=
  (lossPDisp L β z).toReal + 2 * lossQDisp L β z

/-- `P^sp = ∑_z |z|² 𝒫(z)`.

sec:foundations -/
noncomputable def lossPSpatial (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * lossPDisp L β z

/-! ### Fourier marks and the variance quantities (`sec:foundations#variance-definitions`) -/

/-- The Fourier mark `X_k(A) = |A|⁻¹ ∑_(x ∈ A) e^(ik·x)`, `k = 2πθ`, for a set of sites (finite for
the clusters it is applied to below `β_c`).

Auxiliary for: sec:foundations#variance-definitions -/
noncomputable def fourierMark (θ : UnitAddTorus (Fin 6)) (A : Set (Fin 6 → ℤ)) : ℂ :=
  ((A.encard : ℝ≥0∞).toReal : ℂ)⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ

/-- The attachment operator `(T_k f)(A) = (G χ |A|)⁻¹ 𝔼^A ∑_B |B| W(A,B) f(B)`, `B` over the clusters
off the finite cluster `A`, as a function of a set of sites through `finLift`, so that `T_k` maps
functions of clusters to functions of clusters and `T_k²` is `contactOperator L β (contactOperator
L β f)`. The formula is the same at every frequency; `k` only fixes the covariance class of `f`.

Auxiliary for: sec:foundations#variance-definitions, ana:boundary-form#measure-M -/
noncomputable def contactOperator (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℂ) :
    Set (Fin 6 → ℤ) → ℂ :=
  finLift fun A =>
    ((flowG L β * chiReal L β * A.card : ℝ) : ℂ)⁻¹ *
      ∫ ω, ∑' B : clustersOff A ω,
        (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) *
          f B
        ∂percolationMeasure L β

/-- sec:foundations -/
noncomputable def markRayleigh (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  volumeBiasedComplex L β (fun _ K =>
      conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) /
    (phi L β θ : ℂ)

/-- `N_k = T_k X_k - r_k X_k`.

sec:foundations -/
noncomputable def markResidual (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (K : Set (Fin 6 → ℤ)) : ℂ :=
  contactOperator L β (fourierMark θ) K - markRayleigh L β θ * fourierMark θ K

/-- sec:foundations -/
noncomputable def markVariance (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ≥0∞ :=
  volumeBiased L β fun K => (‖markResidual L β θ K‖₊ : ℝ≥0∞) ^ 2

noncomputable def eta1 (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  volumeBiased L β (finLift fun A =>
    ENNReal.ofReal ((attachRate L β 1 A - volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2))

/-- `n₂ = D₂ - Ê D₂`.

sec:foundations -/
noncomputable def centredD2 (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) : ℝ :=
  attachRate L β 2 A - volumeBiasedReal L β (finLift (attachRate L β 2))

/-- `η₂ = Ê n₂²`.

sec:foundations -/
noncomputable def eta2 (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  volumeBiased L β (finLift fun A => ENNReal.ofReal (centredD2 L β A ^ 2))

/-- The volume-marked two-point function `h(x) = 𝔼[|K_0| 1(x ∈ K_0)]`.

ana:section -/
noncomputable def volumeMarkedTwoPoint (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | x ∈ cluster ω 0}, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β

/-- The volume-marked probability kernel `q(x) = 𝔼[|K| 1(x ∈ K)]/m₂ = h(x)/m₂`. -/
noncomputable def markedKernel (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ :=
  (volumeMarkedTwoPoint L β x).toReal / (volumeMoment L β 2).toReal

/-- The transform `q̂(k) = ∑_x q(x) e^(ik·x)`, `k = 2πθ`.

sec:foundations -/
noncomputable def markedKernelHat (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  ∑' x, (markedKernel L β x : ℂ) • mFourier x θ

/-- `I = ∫ q̂(k)² dν(k)`; `q̂` is real (`q` is symmetric), and its real part is used, as `phi` for
`φ_k`. -/
noncomputable def markedSquareIntegral (L : ℕ) (β : ℝ≥0) : ℝ :=
  ∫ θ, (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β

/-! ### Provisional bounds (`boot:provisional`) -/

/-- **Provisional bounds** `PB_M(δ)` on `[s₀, T]`: for `0 < δ ≤ 10⁻⁵` and `M ≥ 2`, at every intensity
`0 ≤ β < β_c` whose time `t = log χ(β)` lies in `[s₀, T]`, `|g/λ + 3| ≤ δ`, `|v/λ + 6| ≤ δ`,
`|λ'/λ² + 21/2| ≤ δ`, `η₁ + η₂ + sup_k A_k ≤ λ` and `B ≤ M`. The time interval is described
through the intensities of its times (`t ↦ β(t)` is the inverse of the increasing map `β ↦ log
χ(β)`), so that no inverse function is chosen.
The entry history below `s₀` is a separate hypothesis package of the stopped estimates, not part
of this predicate; `λ'` is the time derivative `timeDeriv`. -/
def ProvisionalBounds (L : ℕ) (δ M s₀ T : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1e-5 ∧ 2 ≤ M ∧
    ∀ β : ℝ, 0 ≤ β → ENNReal.ofReal β < criticalIntensity L →
      s₀ ≤ flowTime L β → flowTime L β ≤ T →
        |gRate L β / flowLambda L β + 3| ≤ δ ∧
        |vRate L β / flowLambda L β + 6| ≤ δ ∧
        |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| ≤ δ ∧
        eta1 L β.toNNReal + eta2 L β.toNNReal +
            ⨆ θ : UnitAddTorus (Fin 6), markVariance L β.toNNReal θ ≤
          ENNReal.ofReal (flowLambda L β) ∧
        flowB L β ≤ M

end Z6

end
