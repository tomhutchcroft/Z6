module

public import Z6.Defs.Sec5
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Definitions of Section 6 (finite contact cycles)

`cyc:spatial-remainder#phased-notation`

## Conventions (as in `Z6.Defs.Sec2`, `Z6.Defs.Sec3`, `Z6.Defs.Sec5`)

* Cycle positions are `Fin r` with the cyclic successor `finRotate r`; marks are vectors `a : Fin
r → ℕ` (`markVector` turns a parenthesized list of positions into its vector).
* Frequencies of covariant functions are torus points `θ` (`k = 2πθ`, `e^(ik·x) = mFourier x θ`),
as in `Z6.Defs.Sec2`; the phased cycle sums, which are differentiated at `k = 0`, take `k ∈ ℝ⁶`.
* Clusters of the exposure measures are `Finset`s (deleted sets are their unions); their tests see
the effective configuration of each position (the internal open configuration).
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Pointwise ComplexConjugate

namespace Z6

/-! ### `cyc:section#cycle-units` -/

/-- The cycle unit `U_r = χ (G χ)^r λ`.

cyc:section -/
noncomputable def cycleUnitU (L : ℕ) (β : ℝ≥0) (r : ℕ) : ℝ :=
  chiReal L β * (flowG L β * chiReal L β) ^ r * flowLambda L β

/-- The graph unit `T_r = χ (G χ)^r`.

cyc:section -/
noncomputable def cycleUnitT (L : ℕ) (β : ℝ≥0) (r : ℕ) : ℝ :=
  chiReal L β * (flowG L β * chiReal L β) ^ r

/-- The continuum constant `k_r = 6/((r - 1) r (r + 1))`, for ranks `r ≥ 2`.

cyc:section -/
noncomputable def cycleConst (r : ℕ) : ℝ :=
  6 / (((r : ℝ) - 1) * r * (r + 1))

/-! ### `cyc:definition` -/

/-- `W_∘ = ∏_(j < r) W(A_j, A_(j+1))`, `A_r = A_0`.

cyc:definition -/
noncomputable def cycleWeight (L : ℕ) {r : ℕ} (A : Fin r → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∏ j, mergeRate L (A j) (A (finRotate r j))

/-- The tuples `(A_0, …, A_(r-1))` of distinct open clusters of `ω` with `A_0 = K`.

Auxiliary for: cyc:definition, cyc:spatial-remainder#phased-notation -/
def cycleTuples (r : ℕ) [NeZero r] (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) :
    Set (Fin r → Set (Fin 6 → ℤ)) :=
  {A | (∀ j, A j ∈ clusters ω) ∧ Function.Injective A ∧ A 0 = K}

/-- The mark vector of a parenthesized list of marked positions: `a_j` is the multiplicity of `j`. -/
def markVector {r : ℕ} (l : List (Fin r)) : Fin r → ℕ :=
  fun j => l.count j

/-- The cycle sum `C_(r;a) = ⟨⟨∑_(A_0, …, A_(r-1) distinct) W_∘ ∏_j |A_j|^(a_j)⟩⟩`, the per-site
average rooted at `A_0`. -/
noncomputable def cycleSum (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) : ℝ≥0∞ :=
  rootBracket L β fun ω K =>
    ∑' A : cycleTuples r ω K,
      cycleWeight L (A : Fin r → Set (Fin 6 → ℤ)) *
        ∏ j, (((A : Fin r → Set (Fin 6 → ℤ)) j).encard : ℝ≥0∞) ^ a j

/-- The normalized cycle sum `c_(r;a) = C_(r;a)/(U_r ζ^(n-2))`, `n = ∑_j a_j`. With `a = markVector
[0, i]` it is `c_(r,i)` (two distinct single marks at `0`, `i`) and with `a = markVector [0, 0]`
it is `c_(r;(0,0))`. -/
noncomputable def normalizedCycleSum (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) :
    ℝ :=
  (cycleSum L β r a).toReal / (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))

/-- The total degree of a mark list is its length. -/
theorem sum_markVector {r : ℕ} (l : List (Fin r)) : ∑ j, markVector l j = l.length := by
  classical
  rw [← List.sum_toFinset_count_eq_length]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
  exact List.count_eq_zero.2 (by simpa using hx)

/-- Two marks: `c_(r,i) = C_(r;(0,i))/U_r`. -/
theorem normalizedCycleSum_two_marks (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (i : Fin r) :
    normalizedCycleSum L β r (markVector [0, i]) =
      (cycleSum L β r (markVector [0, i])).toReal / cycleUnitU L β r := by
  simp [normalizedCycleSum, sum_markVector]

/-! ### `cyc:kernel-bound#marked-block` -/

/-- Covariance of frequency `k = 2πθ`: `f(A + x) = e^(ik·x) f(A)` for finite `A`.

Auxiliary for: cyc:kernel-bound#marked-block -/
def IsCovariant (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) : Prop :=
  ∀ A : Set (Fin 6 → ℤ), A.Finite → ∀ x : Fin 6 → ℤ, f (x +ᵥ A) = mFourier x θ * f A

/-- The inner product `(f, g) = Ê[conj f g]` of cluster functions, with the

cyc:kernel-bound -/
noncomputable def clusterInner (L : ℕ) (β : ℝ≥0) (f g : Set (Fin 6 → ℤ) → ℂ) : ℂ :=
  volumeBiasedComplex L β fun _ K => conj (f K) * g K

/-- The space `𝓗_k` of covariant cluster functions of frequency `k = 2πθ` with `‖f‖₂² = Ê|f|² < ∞`,
with the inner product `clusterInner`.
`𝓗_k` is represented by its square-integrable covariant functions (not by classes of `Ê`-almost
everywhere equal functions); operator norms on `𝓗_k` are suprema over this set. -/
def clusterHilbert (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    Set (Set (Fin 6 → ℤ) → ℂ) :=
  {f | IsCovariant θ f ∧ volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤}

/-- `u_k = X_k/√φ_k`.

cyc:kernel-bound -/
noncomputable def normalizedMark (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (K : Set (Fin 6 → ℤ)) : ℂ :=
  fourierMark θ K / (Real.sqrt (phi L β θ) : ℂ)

/-- `Π_k = |u_k⟩⟨u_k|`, `Π_k f = (u_k, f) u_k`.

cyc:kernel-bound -/
noncomputable def markProjection (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ) (K : Set (Fin 6 → ℤ)) : ℂ :=
  clusterInner L β (normalizedMark L β θ) f * normalizedMark L β θ K

/-- A contact-resolved multiplier: a complex function `f(η, E, x, x')` of the configuration `η`
in which the middle cluster `E` is a cluster (its internal open configuration), of `E`, and of
the two contact ends `x ∈ E` (the end of the contact from `A`) and `x' ∈ E` (the end of the
contact to `C`). A multiplier of frequency `k₁ - k₂` is covariant jointly in `(E, x, x')`.

Auxiliary for: cyc:kernel-bound#marked-block -/
abbrev ContactMultiplier : Type :=
  (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℂ

/-- `κ_f(A, C) = 𝔼^(A ∪ C) ∑_E W(A, E) W(E, C) f(E)` for fixed finite endpoint sets, `E` over the
clusters off `A ∪ C`, with the two contacts resolved into their ends in `E`: `κ_f(A, C) = 𝔼 ∑_E
∑_(x, x' ∈ E) J_A(x) J_C(x') f(η, E, x, x')`, `η` the configuration off `A ∪ C`. A multiplier
`f(E)` of the middle cluster alone is the label-free case `fun _ E _ _ => f E`, for which the
label sums give `W(A, E) W(E, C) f(E)`; the label-resolved form is needed by the odd tests
`φ_i(N_i)` of cyc:trace-identity (pivotal distance between the contact ends) and by
cyc:tested-block (tests with fixed contact labels). -/
noncomputable def markedContactKernel (L : ℕ) (β : ℝ≥0) (f : ContactMultiplier)
    (A C : Finset (Fin 6 → ℤ)) : ℂ :=
  ∫ ω, ∑' E : clustersOff (A ∪ C) ω, ∑' x : (E : Set (Fin 6 → ℤ)),
      ∑' x' : (E : Set (Fin 6 → ℤ)),
        ((attachWeight L A x : ℝ) : ℂ) * ((attachWeight L C x' : ℝ) : ℂ) *
          f (closeAt (A ∪ C) ω) E x x'
    ∂percolationMeasure L β

/-- The marked block `𝓑_f(k)` as an operator on cluster functions: its kernel on anchored shapes is
the translation Fourier transform `∑_z e^(ik·z) κ_f(A, C + z)` divided by `G² χ |A| |C|`, with
respect to the volume-biased shape law. On a covariant `g` of frequency `k`, `e^(ik·z) g(C) = g(C
+ z)`, so `(𝓑_f g)(A) = Ê_C[(G² χ |A| |C|)⁻¹ ∑_z κ_f(A, C + z) g(C + z)]`, `C` the root cluster;
this is the anchor-free form, "the same formula at actual lattice positions", and it maps `𝓗_(k₂)`
to `𝓗_(k₁)` for a multiplier `f` of frequency `k₁ - k₂`. At `f = 1` it is the alternating operator
`𝓑_k` of eq:alternating-kernel. -/
noncomputable def markedBlock (L : ℕ) (β : ℝ≥0) (f : ContactMultiplier)
    (g : Set (Fin 6 → ℤ) → ℂ) : Set (Fin 6 → ℤ) → ℂ :=
  finLift fun A => volumeBiasedComplex L β fun _ => finLift fun C =>
    (∑' z : Fin 6 → ℤ, markedContactKernel L β f A (z +ᵥ C) *
        g ((z +ᵥ C : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) /
      ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)

/-! ### `cyc:shared-boundary#exposure-measures` -/

/-- A bipartite contact graph: positions `Fin n`, contacts `Fin m` with their two end positions,
the parity class of each position, and whether it is a cycle (for the normalization).

Auxiliary for: cyc:shared-boundary#exposure-measures, cyc:trace-identity#alternating-measure,
cyc:comparison#error-terms -/
structure ContactGraph where
  /-- The number of positions. -/
  n : ℕ
  /-- The number of contacts. -/
  m : ℕ
  /-- The two end positions of each contact. -/
  ends : Fin m → Fin n × Fin n
  /-- The parity class of each position (`true`: odd). -/
  odd : Fin n → Bool
  /-- Whether the graph is a cycle (normalization `U_r`) or a path (normalization `T_r`). -/
  cyclic : Bool

/-- The even cycle of rank `r = 2k`: contact `j` joins positions `j` and `j + 1 (mod r)`; the odd
positions are the odd indices.

Auxiliary for: cyc:shared-boundary#exposure-measures, cyc:trace-identity#alternating-measure -/
def ContactGraph.cycle (k : ℕ) : ContactGraph where
  n := 2 * k
  m := 2 * k
  ends j := (j, finRotate (2 * k) j)
  odd j := j.val % 2 == 1
  cyclic := true

/-- The path with `r` contacts: contact `j` joins positions `j` and `j + 1`; either colouring is
permitted (`oddStart`: whether position `0` is odd).

Auxiliary for: cyc:shared-boundary#exposure-measures -/
def ContactGraph.path (r : ℕ) (oddStart : Bool) : ContactGraph where
  n := r + 1
  m := r
  ends j := (j.castSucc, j.succ)
  odd j := (j.val % 2 == 1) != oddStart
  cyclic := false

/-- A test of a labelled configuration: a function of the effective configuration of each position
(its internal open configuration), the cluster tuple, the contact labels (the two endpoints of
each contact) and the vertex labels of the volume marks.

Auxiliary for: cyc:shared-boundary#exposure-measures -/
abbrev LabelledTest (g : ContactGraph) (a : Fin g.n → ℕ) : Type :=
  (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
    (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞

/-- Auxiliary for: cyc:shared-boundary#exposure-measures -/
noncomputable def labelledWeight (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F : LabelledTest g a) (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    ℝ≥0∞ :=
  open Classical in
  ∑' ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ), ∑' v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ,
    (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * F η A ℓ v

/-- The per-site labelled measure of a joint law of cluster tuples built from independent
configurations `ω : Option (Fin n) → Bond → Bool` (`ω none` the shared configuration, `ω (some i)`
the own configuration of position `i`): `law ω A` says that `A` is an admissible tuple, `η ω A i`
is the effective configuration of position `i`, and the tuple is rooted at the cluster of
position `i₀` through the origin with weight `1/|A_(i₀)|`.

Auxiliary for: cyc:shared-boundary#exposure-measures -/
noncomputable def exposureSum (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ≥0∞ :=
  open Classical in
  ∫⁻ ω, ∑' A : Fin g.n → Finset (Fin 6 → ℤ),
      if law ω A ∧ (0 : Fin 6 → ℤ) ∈ A i₀ then
        labelledWeight L g a F (η ω A) A / ((A i₀).card : ℝ≥0∞) else 0
    ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β

/-- The normalization of the exposure measures: `T_r ζ^(d-2)` for a graph with `r` contacts and `d`
marks, `U_r ζ^(d-2)` for a cycle.

Auxiliary for: cyc:shared-boundary#exposure-measures -/
noncomputable def exposureUnit (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) : ℝ :=
  (if g.cyclic then cycleUnitU L β g.m else cycleUnitT L β g.m) *
    zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)

/-- The union `S_o` of the odd positions.

Auxiliary for: cyc:shared-boundary#exposure-measures, cyc:comparison#error-terms -/
def ContactGraph.oddUnion (g : ContactGraph) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Finset (Fin 6 → ℤ) :=
  (Finset.univ.filter fun i => g.odd i = true).biUnion A

/-- The union `S_e` of the even positions.

Auxiliary for: cyc:shared-boundary#exposure-measures, cyc:comparison#error-terms -/
def ContactGraph.evenUnion (g : ContactGraph) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Finset (Fin 6 → ℤ) :=
  (Finset.univ.filter fun i => g.odd i = false).biUnion A

/-- The union of the even neighbours of position `i` (the positions sharing a contact with it).

Auxiliary for: cyc:shared-boundary#exposure-measures -/
noncomputable def ContactGraph.evenNeighbourUnion (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) : Finset (Fin 6 → ℤ) :=
  open Classical in
  (Finset.univ.filter fun j =>
    g.odd j = false ∧ ∃ e, g.ends e = (i, j) ∨ g.ends e = (j, i)).biUnion A

/-- `G[F]`: all positions are distinct clusters of one configuration, normalized.

cyc:shared-boundary -/
noncomputable def exposureG (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F).toReal / exposureUnit L β g a

/-- `J^o[F]`: the odd positions are distinct clusters of one configuration and, given their union
`S_o`, the even positions are independent clusters in its complement, normalized. -/
noncomputable def exposureJo (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
        ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a F).toReal /
    exposureUnit L β g a

/-- `I[F]`: the even positions are independent full-space clusters and the odd positions are distinct
clusters of one configuration in the complement of their union `S_e`, normalized. -/
noncomputable def exposureI (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
        (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
        ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j)
      (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F).toReal /
    exposureUnit L β g a

/-- `I^all[F]`: as `I`, but the odd positions are independent clusters off `S_e`, normalized. -/
noncomputable def exposureIall (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω (some i)) else ω (some i))
      a F).toReal /
    exposureUnit L β g a

/-- `I^e[F]`: the even positions are independent full-space clusters and each odd position is an
independent cluster off just its one or two even neighbours, normalized. -/
noncomputable def exposureIe (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i))
      a F).toReal /
    exposureUnit L β g a

/-! ### `cyc:trace-identity#alternating-measure` -/

/-- The alternating cycle measure `I_(r;a)[∏_i φ_i]` of rank `r = 2k`: the even clusters are sampled
independently, each odd cluster independently in the complement of its two even neighbours (the
measure `I^e` of the even cycle), contacts and volume marks weighted as in `C_(r;a)`, and the test
at an odd position `i` is `φ_i(N_i)`, `N_i` the pivotal distance, in the odd cluster's own
configuration, between its two contact ends (the end of the contact from `i - 1` and the end of
the contact to `i + 1`); in units `U_r ζ^(n-2)`, rooted at position `0`. The tests `φ_i` take
values in `[0, 1]`. -/
noncomputable def alternatingCycleMeasure (L : ℕ) (β : ℝ≥0) (k : ℕ) [NeZero k]
    (a : Fin (2 * k) → ℕ) (φ : Fin (2 * k) → ℕ → ℝ≥0∞) : ℝ :=
  exposureIe L β (ContactGraph.cycle k) ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩ a
    fun η _ ℓ _ => ∏ i : Fin (2 * k),
      if i.val % 2 = 1 then
        φ i (pivotalDist (η i) (ℓ ((finRotate (2 * k)).symm i)).2 (ℓ i).1)
      else 1

/-! ### `cyc:comparison#error-terms` -/

/-- The cutoff `Z_(A_i) ≥ λ^γ` at every position, as a `0/1` weight.

cyc:comparison -/
noncomputable def cutoffWeight (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  open Classical in
  ∏ i, if flowLambda L β ^ γ ≤ normalizedVolume L β (A i) then 1 else 0

/-- The test `F` under the cutoff `γ`.

cyc:comparison -/
noncomputable def withCutoff (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (F : LabelledTest g a) : LabelledTest g a :=
  fun η A ℓ v => cutoffWeight L β g γ A * F η A ℓ v

/-- The shared boundary `𝔅 = ∑_(i even) W(A_i, S_o) - W(S_e, S_o)`.

Auxiliary for: cyc:comparison#error-terms -/
noncomputable def sharedBoundary (L : ℕ) (g : ContactGraph) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => g.odd i = false),
      mergeRate L (A i) (g.oddUnion A)).toReal -
    (mergeRate L (g.evenUnion A) (g.oddUnion A)).toReal

/-- The boundary error `E_bd = J^(o,γ)[1 - e^(-β 𝔅)]`, with the marks `a`.

cyc:comparison -/
noncomputable def boundaryError (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) : ℝ :=
  exposureJo L β g i₀ a (withCutoff L β g a γ fun _ A _ _ =>
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A))))

/-- The untested deletion loss `E_del = I^(e,γ) - I^(all,γ)`, with the marks `a`.

cyc:comparison -/
noncomputable def deletionError (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) : ℝ :=
  exposureIe L β g i₀ a (withCutoff L β g a γ fun _ _ _ _ => 1) -
    exposureIall L β g i₀ a (withCutoff L β g a γ fun _ _ _ _ => 1)

/-- The positions of one parity class (`par = true`: odd).

Auxiliary for: cyc:comparison#error-terms -/
def ContactGraph.parityClass (g : ContactGraph) (par : Bool) : Finset (Fin g.n) :=
  Finset.univ.filter fun i => g.odd i = par

/-- A partition of a finite set identifies at least two of its elements (some block has at
least two elements).

Auxiliary for: cyc:comparison#error-terms -/
def partitionIdentifies {α : Type*} [DecidableEq α] {s : Finset α} (π : Finpartition s) :
    Prop :=
  ∃ p ∈ π.parts, 2 ≤ p.card

/-- The genuine graph measure of a pair of partitions `(π_e, π_o)` of the even and odd classes, under
the cutoff `γ`: all positions are clusters of one configuration, two positions represent the same
cluster exactly when they lie in one block of `π_e` or of `π_o`, and positions of different
classes are distinct, with the marks `a`, normalized as `G`.

Auxiliary for: cyc:comparison#error-terms -/
noncomputable def identifiedG (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) (πe : Finpartition (g.parityClass false))
    (πo : Finpartition (g.parityClass true)) : ℝ :=
  (exposureSum L β g i₀
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        ∀ i j, A i = A j ↔
          (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p))
      (fun ω _ _ => ω none) a (withCutoff L β g a γ fun _ _ _ _ => 1)).toReal /
    exposureUnit L β g a

/-- The identification error `E_id`: the sum of the genuine graph measures, under the cutoff `γ` and
with the marks `a`, over the identifications, i.e. the pairs `(π_e, π_o)` of partitions of the
even and odd classes of which at least one identifies two positions.
`E_id` collects the identifications of either parity class, a graph identified in both classes
being counted once; it carries the cutoff `γ`, as the graphs arising in the `γ`-sandwich and the
bound cyc:identifications do. -/
noncomputable def identificationError (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) : ℝ :=
  open Classical in
  ∑ π ∈ (Finset.univ.filter fun π :
      Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
        partitionIdentifies π.1 ∨ partitionIdentifies π.2),
    identifiedG L β g i₀ a γ π.1 π.2

/-! ### `cyc:generator#mark-notation` -/

/-- `k_(r;i) = k_(r+1)` for three marks at three distinct positions.

cyc:generator -/
noncomputable def threeMarkConstDistinct (r : ℕ) : ℝ :=
  cycleConst (r + 1)

/-- `k_(r;i) = k_r + 2 k_(r+1)` for three marks with one position doubled.

cyc:generator -/
noncomputable def threeMarkConstDoubled (r : ℕ) : ℝ :=
  cycleConst r + 2 * cycleConst (r + 1)

/-- `S_j = ⋃_(l ≠ j) A_l`.

cyc:generator -/
def otherClustersUnion {r : ℕ} (A : Fin r → Finset (Fin 6 → ℤ)) (j : Fin r) :
    Finset (Fin 6 → ℤ) :=
  (Finset.univ.filter fun l => l ≠ j).biUnion A

/-- `ρ_m(A, S) = D_m(A) - Ê D_m - L_m(A, S)`, for `m = 1, 2`.

cyc:generator -/
noncomputable def contactResidual (L : ℕ) (β : ℝ≥0) (m : ℕ) (A S : Finset (Fin 6 → ℤ)) : ℝ :=
  attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m)) - contactLoss L β m A S

/-! ### `cyc:spatial-remainder#phased-notation` -/

/-- The phased cycle sum `C_(r,i)(k)`: `C_(r,i)` with the two mark vertices `x ∈ A_0`, `y ∈ A_i`
retained and weighted by `e^(ik·(y - x))`, `k ∈ ℝ⁶`. -/
noncomputable def phasedCycleSum (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (i : Fin r)
    (k : EuclideanSpace ℝ (Fin 6)) : ℂ :=
  rootBracketComplex L β fun ω K =>
    ∑' A : cycleTuples r ω K,
      ((cycleWeight L (A : Fin r → Set (Fin 6 → ℤ))).toReal : ℂ) *
        ∑' x : (A : Fin r → Set (Fin 6 → ℤ)) 0, ∑' y : (A : Fin r → Set (Fin 6 → ℤ)) i,
          Complex.exp (Complex.I *
            (inner ℝ k (latticeEuclid ((y : Fin 6 → ℤ) - x)) : ℝ))

noncomputable def spatialCycleCoeff (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (i : Fin r) : ℝ :=
  -(Laplacian.laplacian (phasedCycleSum L β r i) 0).re / (cycleUnitU L β r * xiSqReal L β)

/-- `ℓ_m = 6/((m - 2)(m - 1) m (m + 1))`.

cyc:spatial-remainder -/
noncomputable def spatialConst (m : ℕ) : ℝ :=
  6 / (((m : ℝ) - 2) * ((m : ℝ) - 1) * m * (m + 1))

/-- `σ_(r,i) = 2 k_r + (i + 1)(r - i + 1) ℓ_(r+2)`.

cyc:spatial-remainder -/
noncomputable def spatialCycleConst (r i : ℕ) : ℝ :=
  2 * cycleConst r + ((i : ℝ) + 1) * ((r : ℝ) - i + 1) * spatialConst (r + 2)

end Z6

end
