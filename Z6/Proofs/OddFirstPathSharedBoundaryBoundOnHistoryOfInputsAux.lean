module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram

/-!
# Window families for the odd-first path boundary on a history window

This file holds the bookkeeping of the conditional proof: the uniform history block and the
conclusions of the five input premises written as predicates on the constant and the window point,
the family notion `Fam` that every premise has, and the passage from finitely many families to one
common choice of the window constants (J, K1, j0). The predicates are copies of the premise
statements in `OddFirstPathSharedBoundaryBoundOnHistoryOfInputs`; no result is assumed here.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2721
noncomputable section

/-- The history window: both endpoints lie in the stopped interval. -/
abbrev Sset (L : ℕ) (a b : ℝ) (β : ℝ≥0) : Prop :=
  (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b

/-- The uniform block of the history package at one parameter. -/
abbrev BlkAt (c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ) (J : ℕ)
    (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let Site := Fin 6 → ℤ
  let G := flowG L β
  let χ := chiReal L β
  let ξ := corrLength L β
  let ζ := zetaReal L β
  let lam := flowLambda L β
  let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
  let Ω := j ^ (-(1 / 1000000 : ℝ))
  let Ωplus := j ^ (-(1 / 128 : ℝ))
  let ψ := F22.psiAtFrequency L β
  let B := markedBlock L β (fun _ _ _ _ => 1)
  let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
    volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
      markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
      ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
  let H (A D : Set Site) : ℝ≥0∞ :=
    (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
      if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
    (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
  let P (f : Set Site → Set Site → ℝ≥0∞) :=
    rootBracket L β (fun ω A =>
      ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
        (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
      ENNReal.ofReal (G * χ ^ 2)
  let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
  let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
  let loss (m : ℕ) (A D : Set Site) :=
    finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
  c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
  c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
  |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
  eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
  lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
  1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
  (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
  (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ J →
    volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
    twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
  (∀ θ, w θ ≤ 2 * Ω →
    let Φ := volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    let err := F22.operatorProfileError L β θ
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
    |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
      |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
      |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
  (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, w (k i) ≤ 2 * Ω) →
    let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
    Integrable (fun q => f q.1) (rootedLaw L β) ∧
    ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
  (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
    (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
    F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
  (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
  volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
    ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
  boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
  P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
  (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
    (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
    (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
    volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
      ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
  (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
    (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
        (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
      ∂percolationMeasure L β) ≤
    ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
      (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
  (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
    let E (ω : Bond → Bool) (v : Site) :=
      let σ := closeAt U ω
      ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
        ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
          p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
          m ≤ ({e ∈ pivotalBonds σ u v |
            p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
              p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
          ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
            ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
              ℝ≥0∞) ≤ ENNReal.ofReal R
    (∫⁻ ω, ∑' v : clusterOff U ω u,
        (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
      ENNReal.ofReal (128 * Real.exp 1 * Real.exp
        (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
        (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
  (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
      ∑' v : clusterOff U ω u,
        ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
          pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)

/-- The small-increment comparison clause of the history package. -/
abbrev SmallAt (C₀ : ℝ) (Csmall : ℝ → ℝ) (L : ℕ) (a b : ℝ) : Prop :=
  let Site := Fin 6 → ℤ
  ∀ βy βx : ℝ≥0, Sset L a b βy → Sset L a b βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
    ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
    ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
    volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
      ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
        volumeBiased L βy f ^ (1 - 1 / q)

/-- The conclusion of the input, as a predicate on the constant and the window point. -/
abbrev CluQ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v) (deg : Fin v → ℕ) (γ P C : ℝ)
    (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let graph := fun odd : Fin v → Bool => (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
  let lam := flowLambda L β
  let Gχ := flowG L β * chiReal L β
  let cut := γ * Real.log j / Real.log lam
  let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
  let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
    (∃ i, j ^ (-γ) < Z (A i)) ∨
    (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
    ∃ jp, ENNReal.ofReal (Gχ * j ^ (-γ)) < mergeRate L (A (u jp)) (A (w jp))
  let event := fun odd => withCutoff L β (graph odd) deg cut
    (fun _ A _ _ => if bad A then 1 else 0)
  let degree := fun i => (Finset.univ.filter fun jp => u jp = i ∨ w jp = i).card
  let onCycle := fun jp => Relation.ReflTransGen
    (fun deg b => ∃ k, k ≠ jp ∧ ((u k = deg ∧ w k = b) ∨ (u k = b ∧ w k = deg))) (u jp) (w jp)
  let full := exposureG L β (graph (fun _ => false)) root deg
    (withCutoff L β (graph (fun _ => false)) deg cut fun _ _ _ _ => 1)
  let rawG := exposureSum L β (graph (fun _ => false)) root
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) deg (fun _ _ _ _ => 1)
  let rawJo := fun odd => exposureSum L β (graph odd) root
    (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
      Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
      ∀ i ∈ (graph odd).parityClass false,
        (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
    (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) deg
    (fun _ _ _ _ => 1)
  rawG < ⊤ ∧
  exposureG L β (graph (fun _ => false)) root deg (event (fun _ => false)) ≤ C * j ^ P ∧
  (∀ odd, (∀ jp, odd (u jp) ≠ odd (w jp)) → (∀ i, degree i ≤ 2) →
    rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root deg (event odd) ≤ C * j ^ P) ∧
  ((∃ jp, onCycle jp) → full ≤ C * j ^ (1 - 30 * s * γ)) ∧
  ((∀ jp, onCycle jp) → v + 1 ≤ s → full ≤ C * j ^ (1 + 1 / 2000 - 30 * s * γ))

/-- The conclusion of the input, as a predicate on the constant and the window point. -/
abbrev SubQ (n s u : ℕ) (hu : u + s ≤ n) (Γ P C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  let cut := Γ * Real.log j / Real.log lam
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
  let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
    have hi := i.isLt
    change i.val < s + 1 at hi
    change u + i.val < n + 1
    omega⟩
  let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
    have he := e.isLt
    change e.val < s at he
    change u + e.val < n
    omega⟩
  ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
    2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
    (∀ i, i ∉ Set.range embed → a i = 0) →
  ∀ ha : (∀ jp, a (embed jp) = aQ jp),
  ∀ Φ : LabelledTest q aQ,
    (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
    (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
    (∀ η A A' ℓ v,
      (∀ jp, q.odd jp = true → A jp = A' jp) →
      (∀ jp, q.odd jp = false → A jp ⊆ A' jp) →
      Φ η A ℓ v ≤ Φ η A' ℓ v) →
  let test : LabelledTest q aQ := fun η A ℓ v =>
    Φ (fun jp e => if q.odd jp = true ∧ (∀ x ∈ e.val, x ∈ A jp) then η jp e else false) A ℓ v
  let lifted : LabelledTest g a := fun η A ℓ v =>
    test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
      (fun jp t => v (embed jp) (Fin.cast (ha jp).symm t))
  let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
      (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
      (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
    H η A ℓ v = H (fun jp => shiftConfig z (η jp)) (fun jp => (A jp).image (· + z))
      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun jp k => v jp k + z)
  (q.odd root = true ∨ Inv test) →
  exposureJo L β g (embed root) a (withCutoff L β g a cut lifted) ≤
    j ^ (-5 * Γ * ((n : ℝ) - s)) *
      exposureJo L β q root aQ (withCutoff L β q aQ cut test) + C * j ^ P

/-- The conclusion of the input, as a predicate on the constant and the window point. -/
abbrev LargeQ (s : ℕ) (Γ C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  let cut := Γ * Real.log j / Real.log lam
  let G := flowG L β
  let χ := chiReal L β
  ∀ oddStart : Bool,
  let g := ContactGraph.path s oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ s⟩
  ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
  ∀ H : Fin g.n, (E = root ∨ E = Fin.last s) →
    (∃ e, g.ends e = (E, H) ∨ g.ends e = (H, E)) →
  let a := markVector [O, E']
  let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
  let rate := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) => (mergeRate L (A H) (A E)).toReal
  let cap := G ^ (3 / 2 : ℝ) * χ
  let high := exposureJo L β g root a (withCutoff L β g a cut fun _ A _ _ =>
    if cap < rate A then f A else 0)
  let parallel := exposureJo L β g root a (withCutoff L β g a cut fun _ A _ _ =>
    ENNReal.ofReal (rate A / cap) * f A)
  high ≤ parallel ∧
    parallel ≤ C * j ^ (1 - 30 * ((s : ℝ) + 1) * Γ) / Real.sqrt G

/-- The conclusion of the input, as a predicate on the constant and the window point. -/
abbrev SmallQ (s : ℕ) (Γ C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  let cut := Γ * Real.log j / Real.log lam
  let G := flowG L β
  let χ := chiReal L β
  ∀ oddStart : Bool,
  let g := ContactGraph.path s oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ s⟩
  ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
  ∀ H : Fin g.n, (E = root ∨ E = Fin.last s) →
    (∃ e, g.ends e = (E, H) ∨ g.ends e = (H, E)) →
  let a := markVector [O, E']
  let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
  let rate := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) => (mergeRate L (A H) (A E)).toReal
  let cap := G ^ (3 / 2 : ℝ) * χ
  exposureJo L β g root a (withCutoff L β g a cut fun _ A _ _ =>
    if rate A ≤ cap then f A else 0) ≤
      C * j ^ (1 - (30 * (s : ℝ) + 1) * Γ) / Real.sqrt G ∧
  (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)),
    f A ≤ ENNReal.ofReal ((β : ℝ) * ∑ z ∈ A E' ∩ A E, attachWeight L (A O) z)) ∧
  (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ),
    ENNReal.ofReal cap *
      percolationMeasure L β
        {ω | ENNReal.ofReal (j ^ Γ * zetaReal L β) ≤
          ((clusterOff (g.oddUnion A) ω z).encard : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.sqrt G * G * χ ^ 2 * j ^ (-Γ) / zetaReal L β)) ∧
  (β : ℝ) * Real.sqrt G * G * χ ^ 2 / zetaReal L β ≤ C / Real.sqrt G

/-- The conclusion of the input, as a predicate on the constant and the window point. -/
abbrev TgtQ (n : ℕ) (Γ C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  let G := flowG L β
  let cut := Γ * Real.log j / Real.log lam
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  ∀ jp : Option (Fin g.n),
    boundaryError L β g root (marks jp) cut ≤
      C * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G

/-- A family of window facts: for every history bound `M` there are window constants
`J`, `K₁`, `C`, `j₀` such that the predicate holds at every point of the window. -/
abbrev Fam (K₀ c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop) : Prop :=
  ∀ M : ℝ, ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ → 1 + b ≤ j ^ (-K₀) →
      (∀ β : ℝ≥0, Sset L a b β → BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β) →
      SmallAt C₀ Csmall L a b →
      ∀ βa : ℝ≥0, Sset L a b βa → flowTime L βa = a →
      ∀ β : ℝ≥0, Sset L a b β → a + K₁ * Real.log (1 / j) ≤ flowTime L β → Q C L j β

/-- The hypotheses of a window point, collected. -/
abbrev Ctx (K₀ c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ)
    (J : ℕ) (K₁ : ℝ) (L : ℕ) (a b j : ℝ) (β : ℝ≥0) : Prop :=
  a ≤ b ∧ 0 < j ∧ 1 + b ≤ j ^ (-K₀) ∧
  (∀ β : ℝ≥0, Sset L a b β → BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β) ∧
  SmallAt C₀ Csmall L a b ∧ (∃ βa : ℝ≥0, Sset L a b βa ∧ flowTime L βa = a) ∧
  Sset L a b β ∧ a + K₁ * Real.log (1 / j) ≤ flowTime L β

/-- The family notion with the window point as a single hypothesis. -/
abbrev Fam' (K₀ c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop) : Prop :=
  ∀ M : ℝ, ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ) (a b j : ℝ) (β : ℝ≥0), 1 ≤ L → j < j₀ →
      Ctx K₀ c₀ C₀ Cmom Cpair Csmall Cpiv M J K₁ L a b j β → Q C L j β

theorem fam_to_fam' {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop} (h : Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q) :
    Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q := by
  intro M
  obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := h M
  refine ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, ?_⟩
  rintro L a b j β hL hjj ⟨hab, hj, h1b, blk, small, ⟨βa, hβa, hf⟩, hβ, hwin⟩
  exact H L hL a b j hab hj hjj h1b blk small βa hβa hf β hβ hwin

theorem fam'_to_fam {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop} (h : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q) :
    Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q := by
  intro M
  obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := h M
  refine ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hjj h1b blk small βa hβa hf β hβ hwin
  exact H L a b j β hL hjj ⟨hab, hj, h1b, blk, small, ⟨βa, hβa, hf⟩, hβ, hwin⟩

/-- A family conditional on a proposition holds when it holds under the proposition. -/
theorem fam'_forall {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {c : Prop} {Q : c → ℝ → ℕ → ℝ → ℝ≥0 → Prop}
    (h : ∀ hc : c, Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Q hc)) :
    Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => ∀ hc : c, Q hc C L j β) := by
  by_cases hc : c
  · intro M
    obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := h hc M
    exact ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, fun L a b j β hL hjj ctx hc' => H L a b j β hL hjj ctx⟩
  · intro M
    exact ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun _ _ _ _ _ _ _ _ hc' => absurd hc' hc⟩

theorem blkAt_mono {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {M : ℝ} {J J' L : ℕ} {j : ℝ} {β : ℝ≥0} (hJ : J' ≤ J)
    (h : BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β) :
    BlkAt c₀ C₀ Cmom Cpair Cpiv M J' L j β := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun k hk hkJ => h16 k hk (hkJ.trans hJ), h17, h18, h19, h20, h21, h22, h23, h24,
    fun q hq hqJ => h25 q hq (hqJ.trans hJ), h26, h27⟩

theorem ctx_mono {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {M : ℝ} {J J' : ℕ} {K₁ K₁' : ℝ} {L : ℕ} {a b j : ℝ} {β : ℝ≥0} (hJ : J' ≤ J) (hK : K₁' ≤ K₁)
    (hj1 : j ≤ 1) (h : Ctx K₀ c₀ C₀ Cmom Cpair Csmall Cpiv M J K₁ L a b j β) :
    Ctx K₀ c₀ C₀ Cmom Cpair Csmall Cpiv M J' K₁' L a b j β := by
  obtain ⟨hab, hj, h1b, blk, small, hβa, hS, hwin⟩ := h
  refine ⟨hab, hj, h1b, fun β hβ => blkAt_mono hJ (blk β hβ), small, hβa, hS, ?_⟩
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  nlinarith [mul_le_mul_of_nonneg_right hK hlog]

/-- Finitely many families have a common choice of the window constants. -/
theorem fam_uniform {ι : Type} [Finite ι] {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ}
    {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} (Q : ι → ℝ → ℕ → ℝ → ℝ≥0 → Prop)
    (h : ∀ i, Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Q i)) (M : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ j₀ : ℝ, 0 < j₀ ∧ j₀ < 1 ∧ ∃ Cf : ι → ℝ,
      (∀ i, 0 < Cf i) ∧ ∀ (L : ℕ) (a b j : ℝ) (β : ℝ≥0), 1 ≤ L → j < j₀ →
        Ctx K₀ c₀ C₀ Cmom Cpair Csmall Cpiv M J K₁ L a b j β → ∀ i, Q i (Cf i) L j β := by
  have := Fintype.ofFinite ι
  choose J hJ K₁ hK C hC j₀ hj₀ H using fun i => h i M
  have hp : 0 < ∏ i, j₀ i := Finset.prod_pos fun i _ => (hj₀ i).1
  have hle : ∀ i, ∏ k, j₀ k ≤ j₀ i := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ j₀ (Finset.mem_univ i)]
    refine mul_le_of_le_one_right (hj₀ i).1.le (Finset.prod_le_one₀ (fun k _ => (hj₀ k).1.le) ?_)
    exact fun k _ => (hj₀ k).2.le
  have h1 : ∏ i, j₀ i ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (hj₀ k).1.le) fun k _ => (hj₀ k).2.le
  have hKs : ∀ i, K₁ i ≤ 1 + ∑ k, K₁ k := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := K₁) (fun k _ => (hK k).le) (Finset.mem_univ i))
  refine ⟨1 + ∑ i, J i, by omega, 1 + ∑ i, K₁ i,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hK i).le),
    (∏ i, j₀ i) / 2, by positivity, by linarith, C, hC, ?_⟩
  intro L a b j β hL hjj ctx i
  have hji : j < j₀ i := lt_of_lt_of_le hjj (by linarith [hle i])
  have hJi : J i ≤ 1 + ∑ k, J k :=
    (Finset.single_le_sum (f := J) (fun k _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  refine H i L a b j β hL hji (ctx_mono hJi (hKs i) (by linarith [(hj₀ i).2]) ctx)

end
end Auxiliary2721
end Z6
