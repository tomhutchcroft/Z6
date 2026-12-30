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
public import Z6.Foundations.SquareDiagram

/-! The cycle block at one rank `m` (marked trace, catalogue, spatial). -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2673

private lemma prod_range_two_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), f i = ∏ j ∈ Finset.range m, (f (2 * j) * f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, mul_assoc]

private lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (m : ℕ) (F : Fin (2 * m) → M) :
    ∏ i : Fin (2 * m), F i =
      ∏ j : Fin m, (F ⟨2 * j.val, by omega⟩ * F ⟨2 * j.val + 1, by omega⟩) := by
  let f : ℕ → M := fun n => if h : n < 2 * m then F ⟨n, h⟩ else 1
  have h1 : ∏ i : Fin (2 * m), F i = ∏ i ∈ Finset.range (2 * m), f i := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f]
  have h2 : ∏ j : Fin m, (F ⟨2 * j.val, by omega⟩ * F ⟨2 * j.val + 1, by omega⟩) =
      ∏ j ∈ Finset.range m, (f (2 * j) * f (2 * j + 1)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => f (2 * j) * f (2 * j + 1)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    have a1 : 2 * j.val < 2 * m := by omega
    have a2 : 2 * j.val + 1 < 2 * m := by omega
    simp [f, a1, a2]
  rw [h1, h2, prod_range_two_mul]

private lemma sum_fin_two_mul (m : ℕ) (F : Fin (2 * m) → ℕ) :
    ∑ i : Fin (2 * m), F i =
      ∑ j : Fin m, (F ⟨2 * j.val, by omega⟩ + F ⟨2 * j.val + 1, by omega⟩) := by
  have := prod_fin_two_mul (M := Multiplicative ℕ) m (fun i => Multiplicative.ofAdd (F i))
  exact this

private lemma val_rot (n : ℕ) [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one'] 
  have : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [this]

private lemma err_le {j C K c e : ℝ} (hj : 0 < j) (hj1 : j < 1) (hK : 0 ≤ K) (hKC : K ≤ C)
    (hce : c ≤ e) : K * j ^ e ≤ C * j ^ c := by
  have h1 : j ^ e ≤ j ^ c := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hce
  exact mul_le_mul hKC h1 (Real.rpow_nonneg hj.le _) (hK.trans hKC)

private lemma val_succ_fin (m : ℕ) [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    (j + 1).val = (j.val + 1) % m := by
  rw [Fin.val_add, Fin.val_one']
  have : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [this]

private lemma mod_aux (m j : ℕ) (hj : j < m) :
    (2 * j + 1 + 1) % (2 * m) = 2 * ((j + 1) % m) ∧
      ((2 * j + 1 + 1) % (2 * m) + 1) % (2 * m) = 2 * ((j + 1) % m) + 1 := by
  rcases Nat.lt_or_ge (j + 1) m with h | h
  · rw [Nat.mod_eq_of_lt (show 2 * j + 1 + 1 < 2 * m by omega), Nat.mod_eq_of_lt h]
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (show 2 * j + 1 + 1 + 1 < 2 * m by omega)]
    omega
  · have h1 : j + 1 = m := by omega
    have h2 : 2 * j + 1 + 1 = 2 * m := by omega
    rw [h2, h1, Nat.mod_self, Nat.mod_self]
    simp only [mul_zero, zero_add, true_and]
    exact Nat.mod_eq_of_lt (by omega)

private lemma alt_congr (L : ℕ) (β : ℝ≥0) (k : ℕ) [NeZero k] (a : Fin (2 * k) → ℕ)
    (φ ψ : Fin (2 * k) → ℕ → ℝ≥0∞) (h : ∀ i : Fin (2 * k), i.val % 2 = 1 → φ i = ψ i) :
    alternatingCycleMeasure L β k a φ = alternatingCycleMeasure L β k a ψ := by
  unfold alternatingCycleMeasure
  congr 1
  funext η A ℓ v
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi]
  · rfl

private lemma degrees_eq (m : ℕ) [NeZero m] (marks : Fin (2 * m) → ℕ) :
    (fun i : Fin (2 * m) => if (ContactGraph.cycle m).odd i = true then
      marks ⟨2 * (i.val / 2) + 1, by omega⟩ else marks ⟨2 * (i.val / 2), by omega⟩) = marks := by
  funext i
  by_cases hi : i.val % 2 = 1
  · have : (ContactGraph.cycle m).odd i = true := by simp [ContactGraph.cycle, hi]
    simp only [this, ↓reduceIte]
    exact congrArg marks (Fin.ext (by simp only; omega))
  · have : ¬ (ContactGraph.cycle m).odd i = true := by simp [ContactGraph.cycle, hi]
    simp only [this]
    exact congrArg marks (Fin.ext (by simp only; omega))

set_option linter.unusedVariables false in
/-- The cycle block at one rank `m` (marked trace, catalogue, spatial). -/
theorem sub4_cycle (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero m] (hm : 2700 ≤ 2 * m)
    (j γ Cmk Ccat ccat Csp csp C c : ℝ) (hj : 0 < j) (hj1 : j < 1)
    (hCmk : 0 < Cmk) (hCcat : 0 < Ccat) (hCsp : 0 < Csp)
    (hCmkC : Cmk ≤ C) (hCcatC : Ccat ≤ C) (hCspC : Csp ≤ C)
    (hc : 0 < c) (hcmk : c ≤ 2 / 1000000) (hccat : c ≤ ccat) (hcsp : c ≤ csp)
    (hmk :
      let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
      let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
        percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
      let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
      let graph := ContactGraph.cycle m
      let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
      let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
      let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
        if graph.odd i then b (half i) else a (half i)
      let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
        alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
      let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
        exposureSum L β graph root
          (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
            clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
            else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
          (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
            else ω (some i)) (fun _ => 0)
          (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
            (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
            else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
      let w := fun θ : UnitAddTorus (Fin 6) =>
        WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
          ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
      let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
        (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
          UnitAddTorus (Fin 6))
      let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
        normalizedMark L β θ A.val
      let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
        (fun η _ x y => (test (pivotalDist η x y) : ℂ))
      let me := fun θ test => clusterInner L β (normalizedMark L β θ)
        (tested test (normalizedMark L β θ))
      let integrand := fun θ test (ω : Bond → Bool) =>
        let A := cluster ω 0
        ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
          tested test (normalizedMark L β θ) A
      let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
      let Ω₀ := j ^ (-0.000001 : ℝ)
      let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
      let err := fun (ε : ℝ) => Cmk * (ε + j ^ (0.000002 : ℝ))
      (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
        let n := ∑ j, (a j + b j)
        (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
        (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
        (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
        ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
          0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
          (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
            ‖me θ (test j) -
              ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
          (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
          Integrable model omegaMeasure ∧ I < ⊤ ∧
          |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
          ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
            (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
            let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
            let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
              (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
              (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
            let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
            IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
            |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
            ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
      (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
        (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
        let test := fun j => if j = l then f else fun _ => 1
        let bound := ENNReal.ofReal Cmk * ((∑' A, prob A * f A) + ENNReal.ofReal
          (j ^ (0.000002 : ℝ)))
        mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
          mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound)
      )
    (hcat :
      let lam := flowLambda L β
      let cutoff := γ * Real.log j / Real.log lam
      let g := ContactGraph.cycle m
      let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
      ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      let one : LabelledTest g a := fun _ _ _ _ => 1
      let small : LabelledTest g a :=
        fun _ A _ _ => if cutoffWeight L β g cutoff A = 0 then 1 else 0
      exposureG L β g root a small ≤ Ccat * j ^ ccat ∧
      exposureIe L β g root a small ≤ Ccat * j ^ ccat ∧
      identificationError L β g root a cutoff ≤ Ccat * j ^ ccat ∧
      boundaryError L β g root a cutoff ≤ Ccat * j ^ ccat ∧
      deletionError L β g root a cutoff ≤ Ccat * j ^ ccat ∧
      exposureIe L β g root a one - Ccat * j ^ ccat ≤ exposureG L β g root a one ∧
      ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
        (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
        (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
        (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * m) (finRotate (2 * m) (testPos i))) →
      ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
      ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
          ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
        (∀ ℓ v, b ℓ v ≤ 1) →
      let test : LabelledTest g a := fun η _ ℓ v =>
        b ℓ v * F (fun j => pivotalDist (η (testPos j))
          (ℓ ((finRotate (2 * m)).symm (testPos j))).2 (ℓ (testPos j)).1)
      exposureG L β g root a test ≤ exposureIe L β g root a test + Ccat * j ^ ccat
      )
    (hsp :
      let ξ := corrLength L β
      let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
        profilePsi w ^ 2 *
          ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
      ∀ i : Fin (2 * m), i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
        Integrable (fun p => profilePsi p ^ (2 * m - i.val + 1) *
          profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
        ‖phasedCycleSum L β (2 * m) i (ξ⁻¹ • w) / (cycleUnitU L β (2 * m) : ℂ) -
            (profile (2 * m) i.val w : ℂ)‖ ≤ Csp * j ^ csp
      ) :
    let Site := Fin 6 → ℤ
    let ξ := corrLength L β
    let lam := flowLambda L β
    let g := ContactGraph.cycle m
    let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
    let cutoff := γ * Real.log j / Real.log lam
    let poly (d : ℕ) (z : ℝ) := if d = 0 then 1 else if d = 1 then z else z + 2 * z ^ 2
    (∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) → 2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
      let model (p : EuclideanSpace ℝ (Fin 6)) :=
        profilePsi p ^ (2 * m) * ∏ i, poly (marks i) (profilePsi p)
      let one : LabelledTest g marks := fun _ _ _ _ => 1
      let small : LabelledTest g marks := fun _ A _ _ =>
        if cutoffWeight L β g cutoff A = 0 then 1 else 0
      Integrable model omegaMeasure ∧
      |alternatingCycleMeasure L β m marks (fun _ _ => 1) -
        ∫ p, model p ∂omegaMeasure| ≤ C * j ^ c ∧
      exposureG L β g root marks small ≤ C * j ^ c ∧
      exposureIe L β g root marks small ≤ C * j ^ c ∧
      identificationError L β g root marks cutoff ≤ C * j ^ c ∧
      boundaryError L β g root marks cutoff ≤ C * j ^ c ∧
      deletionError L β g root marks cutoff ≤ C * j ^ c ∧
      |exposureG L β g root marks one - exposureIe L β g root marks one| ≤ C * j ^ c ∧
      ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
        (∀ i, g.odd (pos i) = true ∧ marks (pos i) = 0) →
        (∀ i e l, g.ends e = (pos i, l) ∨ g.ends e = (l, pos i) → marks l = 0) →
        (∀ i l, i ≠ l → pos l ≠ finRotate (2 * m) (finRotate (2 * m) (pos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ w : (Fin g.m → Site × Site) → ((i : Fin g.n) → Fin (marks i) → Site) → ℝ≥0∞,
          (∀ ℓ v, w ℓ v ≤ 1) →
          let test : LabelledTest g marks := fun η _ ℓ v => w ℓ v * F (fun i =>
            pivotalDist (η (pos i)) (ℓ ((finRotate (2 * m)).symm (pos i))).2 (ℓ (pos i)).1)
          exposureG L β g root marks test ≤ exposureIe L β g root marks test + C * j ^ c) ∧
    (∀ (marks : Fin g.n → ℕ) (I : Finset (Fin g.n)), (∀ i, marks i ≤ 2) →
      (∑ i, marks i) ≤ 4 → I.card ≤ 3 →
      (∀ i ∈ I, g.odd i = true ∧ marks i = 0) →
      (∀ i ∈ I, ∀ e l, g.ends e = (i, l) ∨ g.ends e = (l, i) → marks l = 0) →
      (∀ i ∈ I, finRotate (2 * m) (finRotate (2 * m) i) ∉ I) →
      ∀ (test : Fin g.n → ℕ → ℝ≥0) (profile : Fin g.n → EuclideanSpace ℝ (Fin 6) → ℝ) (η : ℝ),
        0 ≤ η → (∀ i n, test i n ≤ 1) → (∀ i ∉ I, ∀ n, test i n = 1) →
        (∀ i ∈ I, Measurable (profile i) ∧ ∀ p, 0 ≤ profile i p ∧ profile i p ≤ 1) →
        (∀ i ∈ I, ∀ θ, torusFreqNorm θ * ξ ≤ j ^ (-(1 / 1000000 : ℝ)) →
          let w := WithLp.toLp 2 (fun l => 2 * Real.pi * ξ *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ l)).val))
          let B := markedBlock L β (fun ω _ x y => (test i (pivotalDist ω x y) : ℂ))
          let mark := normalizedMark L β θ
          ‖clusterInner L β mark (B mark) - ((profilePsi w ^ 2 * profile i w : ℝ) : ℂ)‖ ≤ η) →
        let model (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (2 * m) *
          (∏ i, poly (marks i) (profilePsi p)) * ∏ i ∈ I, profile i p
        Integrable model omegaMeasure ∧
        |alternatingCycleMeasure L β m marks (fun i n => test i n) - ∫ p, model p ∂omegaMeasure| ≤
          C * (η + j ^ (2 / 1000000 : ℝ))) ∧
    ∀ i : Fin (2 * m), i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      let profile (p : EuclideanSpace ℝ (Fin 6)) :=
        profilePsi p ^ (2 * m - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
      Integrable profile omegaMeasure ∧
      ‖phasedCycleSum L β (2 * m) i (ξ⁻¹ • w) / (cycleUnitU L β (2 * m) : ℂ) -
        ((profilePsi w ^ 2 * ∫ p, profile p ∂omegaMeasure : ℝ) : ℂ)‖ ≤ C * j ^ c := by
  intro Site ξ lam g root cutoff poly
  have hC : 0 ≤ C := hCmk.le.trans hCmkC
  have hgn : g.n = 2 * m := rfl
  have hgm : g.m = 2 * m := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro marks h2 hs1 hs2
    obtain ⟨hmk1, hmk2⟩ := hmk
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcat marks h2 hs1 hs2
    have hsum := sum_fin_two_mul m marks
    have hn4 := hsum.symm.le.trans hs2
    have key : ∀ n : ℕ, n ≤ 4 → 4 * n + 1408 ≤ 2 * m := fun n hn => by omega
    have hmain := hmk1 (fun h => marks ⟨2 * h.val, by omega⟩)
      (fun h => marks ⟨2 * h.val + 1, by omega⟩) ∅ (fun _ _ => 1)
      (fun h => ⟨h2 _, h2 _⟩) hn4 (key _ hn4) (by simp)
      (by simp) (fun _ _ => by simp) (by simp) 0 (fun _ _ => 0) le_rfl (by simp) (by simp)
    obtain ⟨-, hint, -, herr, -⟩ := hmain
    have hdeg := degrees_eq m marks
    have hmodel : ∀ p : EuclideanSpace ℝ (Fin 6),
        profilePsi p ^ (2 * m) * ∏ i, poly (marks i) (profilePsi p) =
        (profilePsi p ^ (2 * m) * ∏ j : Fin m, (poly (marks ⟨2 * j.val, by omega⟩) (profilePsi p) *
          poly (marks ⟨2 * j.val + 1, by omega⟩) (profilePsi p))) *
          ∏ j ∈ (∅ : Finset (Fin m)), (0 : ℝ) := by
      intro p
      show profilePsi p ^ (2 * m) * ∏ i : Fin (2 * m), poly (marks i) (profilePsi p) = _
      rw [prod_fin_two_mul, Finset.prod_empty, mul_one]
      rfl
    have hfun : (fun p : EuclideanSpace ℝ (Fin 6) =>
        profilePsi p ^ (2 * m) * ∏ i, poly (marks i) (profilePsi p)) =
        fun p => (profilePsi p ^ (2 * m) * ∏ j : Fin m, (poly (marks ⟨2 * j.val, by omega⟩)
          (profilePsi p) * poly (marks ⟨2 * j.val + 1, by omega⟩) (profilePsi p))) *
          ∏ j ∈ (∅ : Finset (Fin m)), (0 : ℝ) := funext hmodel
    have hkey : ∀ x y z w B : ℝ, x = y → z = w → |y - w| ≤ B → |x - z| ≤ B := by
      intro x y z w B h1 h2 h3
      rw [h1, h2]
      exact h3
    have herrc := err_le hj hj1 hCcat.le hCcatC hccat
    refine ⟨?_, ?_, c1.trans herrc, c2.trans herrc, c3.trans herrc, c4.trans herrc,
      c5.trans herrc, ?_, ?_⟩
    · rw [hfun]
      exact hint
    · refine (hkey _ _ _ _ _ ?_ ?_ herr).trans ?_
      · beta_reduce
        refine Eq.trans (alt_congr L β m marks _ _ (fun i _ => ?_))
          (congrArg (fun d => alternatingCycleMeasure L β m d _) hdeg).symm
        funext n
        simp
      · exact congrArg (fun f => ∫ p, f p ∂omegaMeasure) hfun
      · calc Cmk * (0 + j ^ (0.000002 : ℝ)) = Cmk * j ^ (0.000002 : ℝ) := by rw [zero_add]
          _ ≤ C * j ^ c := err_le hj hj1 hCmk.le hCmkC (by norm_num at hcmk ⊢; linarith)
    · have hG := c7 0 ⟨fun x => x.elim0, fun x => x.elim0⟩ (by norm_num) (fun j => j.elim0)
        (fun j => j.elim0) (fun i => i.elim0) (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
        (fun _ _ => 1) (fun _ _ => le_rfl)
      simp only [mul_one] at hG
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · intro d pos hd h1 h2 h3 F hF hF1 w hw test
      have h := c7 d pos hd h1 h2 h3 F hF hF1 w hw
      linarith
  · intro marks I h2 hs hcard hodd hnb hrot test profile η hη ht1 ht2 hprof hw
    obtain ⟨hmk1, -⟩ := hmk
    have hsum := sum_fin_two_mul m marks
    have hn4 := hsum.symm.le.trans hs
    have key : ∀ n : ℕ, n ≤ 4 → 4 * n + 1408 ≤ 2 * m := fun n hn => by omega
    have hoddv : ∀ i ∈ I, i.val % 2 = 1 := by
      intro i hi
      have h : (ContactGraph.cycle m).odd i = true := (hodd i hi).1
      simpa [ContactGraph.cycle] using h
    have hJmem : ∀ h : Fin m, h ∈ I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)) ↔
        (⟨2 * h.val + 1, by omega⟩ : Fin g.n) ∈ I := by
      intro h
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, hih⟩
        have h1 := hoddv i hi
        have h3 : i = ⟨2 * h.val + 1, by omega⟩ := by
          apply Fin.ext
          have := congrArg Fin.val hih
          simp only at this ⊢
          omega
        rw [← h3]
        exact hi
      · intro hi
        exact ⟨_, hi, Fin.ext (by simp only; omega)⟩
    have hJc : (I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m))).card ≤ 3 :=
      Finset.card_image_le.trans hcard
    have hcond : ∀ j ∈ I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)),
        marks ⟨2 * j.val, by omega⟩ = 0 ∧ marks ⟨2 * (j + 1 : Fin m).val, by have := (j + 1 : Fin m).isLt; omega⟩ = 0 ∧
        marks ⟨2 * j.val + 1, by omega⟩ = 0 ∧
        j + 1 ∉ I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)) := by
      intro j hj
      have hjI := (hJmem j).1 hj
      have hmm : 2 ≤ m := by omega
      refine ⟨?_, ?_, (hodd _ hjI).2, ?_⟩
      · refine hnb _ hjI ⟨2 * j.val, by omega⟩ ⟨2 * j.val, by omega⟩ (Or.inr ?_)
        refine Prod.ext rfl (Fin.ext ?_)
        show (finRotate (2 * m) ⟨2 * j.val, by omega⟩).val = 2 * j.val + 1
        rw [val_rot (2 * m) (by omega)]
        simp only
        exact Nat.mod_eq_of_lt (by omega)
      · refine hnb _ hjI ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j + 1 : Fin m).val, by have := (j + 1 : Fin m).isLt; omega⟩ (Or.inl ?_)
        refine Prod.ext rfl (Fin.ext ?_)
        show (finRotate (2 * m) ⟨2 * j.val + 1, by omega⟩).val = 2 * (j + 1 : Fin m).val
        rw [val_rot (2 * m) (by omega), val_succ_fin m hmm]
        exact (mod_aux m j.val j.isLt).1
      · intro hj1'
        have h3 := (hJmem (j + 1)).1 hj1'
        have e : finRotate (2 * m) (finRotate (2 * m) ⟨2 * j.val + 1, by omega⟩) =
            ⟨2 * (j + 1 : Fin m).val + 1, by have := (j + 1 : Fin m).isLt; omega⟩ := by
          apply Fin.ext
          show (finRotate (2 * m) (finRotate (2 * m) ⟨2 * j.val + 1, by omega⟩)).val =
            2 * (j + 1 : Fin m).val + 1
          rw [val_rot (2 * m) (by omega), val_rot (2 * m) (by omega), val_succ_fin m hmm]
          exact (mod_aux m j.val j.isLt).2
        exact hrot _ hjI ((congrArg (· ∈ I) e).mpr h3)
    have hmain := hmk1 (fun h => marks ⟨2 * h.val, by omega⟩)
      (fun h => marks ⟨2 * h.val + 1, by omega⟩)
      (I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)))
      (fun h n => test ⟨2 * h.val + 1, by omega⟩ n) (fun h => ⟨h2 _, h2 _⟩) hn4 (key _ hn4) hJc
      (fun j hj => ⟨(hcond j hj).1, (hcond j hj).2.1, (hcond j hj).2.2.1, (hcond j hj).2.2.2⟩)
      (fun j k => ht1 _ _) (fun j hj k => ht2 _ (fun hh => hj ((hJmem j).2 hh)) k) η
      (fun h => profile ⟨2 * h.val + 1, by omega⟩) hη
      (fun j hj => hprof _ ((hJmem j).1 hj))
      (fun j hj θ hθ => hw _ ((hJmem j).1 hj) θ (by
        have e : (-(1 / 1000000 : ℝ)) = -0.000001 := by norm_num
        rw [e]
        exact hθ))
    obtain ⟨-, hint, -, herr, -⟩ := hmain
    have hinj : Set.InjOn (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)) ↑I := by
      intro x hx y hy hxy
      have h1 := hoddv x hx
      have h2 := hoddv y hy
      have := congrArg Fin.val hxy
      simp only at this
      exact Fin.ext (by omega)
    have hmodel : ∀ p : EuclideanSpace ℝ (Fin 6),
        profilePsi p ^ (2 * m) * (∏ i, poly (marks i) (profilePsi p)) * ∏ i ∈ I, profile i p =
        (profilePsi p ^ (2 * m) * ∏ j : Fin m, (poly (marks ⟨2 * j.val, by omega⟩) (profilePsi p) *
          poly (marks ⟨2 * j.val + 1, by omega⟩) (profilePsi p))) *
          ∏ j ∈ I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)),
            profile ⟨2 * j.val + 1, by omega⟩ p := by
      intro p
      show profilePsi p ^ (2 * m) * (∏ i : Fin (2 * m), poly (marks i) (profilePsi p)) *
        ∏ i ∈ I, profile i p = _
      rw [prod_fin_two_mul, Finset.prod_image hinj]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      congr 1
      exact Fin.ext (by have := hoddv i hi; simp only; omega)
    have hfun : (fun p : EuclideanSpace ℝ (Fin 6) =>
        profilePsi p ^ (2 * m) * (∏ i, poly (marks i) (profilePsi p)) * ∏ i ∈ I, profile i p) =
        fun p => (profilePsi p ^ (2 * m) * ∏ j : Fin m, (poly (marks ⟨2 * j.val, by omega⟩)
          (profilePsi p) * poly (marks ⟨2 * j.val + 1, by omega⟩) (profilePsi p))) *
          ∏ j ∈ I.image (fun i : Fin g.n => (⟨i.val / 2, by omega⟩ : Fin m)),
            profile ⟨2 * j.val + 1, by omega⟩ p := funext hmodel
    have hkey : ∀ x y z w B : ℝ, x = y → z = w → |y - w| ≤ B → |x - z| ≤ B := by
      intro x y z w B h1 h2 h3
      rw [h1, h2]
      exact h3
    have hdeg := degrees_eq m marks
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hint
    · refine (hkey _ _ _ _ _ ?_ ?_ herr).trans ?_
      · beta_reduce
        refine Eq.trans (alt_congr L β m marks _ _ (fun i hi => ?_))
          (congrArg (fun d => alternatingCycleMeasure L β m d _) hdeg).symm
        funext n
        congr 3
        exact Fin.ext (by simp only; omega)
      · exact congrArg (fun f => ∫ p, f p ∂omegaMeasure) hfun
      · have e : (0.000002 : ℝ) = 2 / 1000000 := by norm_num
        rw [e]
        exact mul_le_mul hCmkC le_rfl (add_nonneg hη (Real.rpow_nonneg hj.le _)) hC
  · intro i hi w hw
    obtain ⟨h1, h2⟩ := hsp i hi w hw
    exact ⟨h1, h2.trans (err_le hj hj1 hCsp.le hCspC hcsp)⟩

end Auxiliary2673
end Z6
