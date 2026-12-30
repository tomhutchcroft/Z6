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
public import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass

/-!
# Reading the two history inputs at one point

At one history point the marked-trace-profile input (its second clause, at rank `m` with `1408 ≤ 2
* m`) gives the single-site shape test bound of `alternating_cycle_small_volume_mass_of_inputs`, and
the volume-block Hilbert-Schmidt input with third index `0` gives the energy bound of its step
`mkBounds`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2838

set_option linter.unusedVariables false in
/-- Single-site shape tests from the marked-trace-profile input at one history point. -/
theorem site_of_trace {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0} {C j : ℝ} (hr : 1408 ≤ 2 * m)
    (h :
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
                let err := fun (ε : ℝ) => C * (ε + j ^ (0.000002 : ℝ))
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
                  let bound := ENNReal.ofReal C * ((∑' A, prob A * f A) + ENNReal.ofReal
                    (j ^ (0.000002 : ℝ)))
                  mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
                    mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound)
    ) :
    ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
      ∀ i : Fin (2 * m), Auxiliary1034.normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal C *
        ((∑' A : Auxiliary170.Shape, Auxiliary1034.prob L β A * f A.val) +
          ENNReal.ofReal (j ^ (0.000002 : ℝ))) := by
  intro f hf hshift i
  obtain ho | ho := Auxiliary1034.site_parity i
  · rw [ho]
    have h' := (h.2 hr (Auxiliary170.half i) f hf hshift).1
    change Auxiliary1034.normalizedMass L β (fun A => ∏ k : Fin (2 * m),
      if (ContactGraph.cycle m).odd k then (1 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞)
      else (if Auxiliary170.half k = Auxiliary170.half i then f else fun _ => 1) (A k)) ≤ _ at h'
    simp only [ENNReal.coe_one, mul_one, ite_apply,
      (site_products (Auxiliary170.half i) _ f).1] at h'
    exact h'
  · rw [ho]
    have h' := (h.2 hr (Auxiliary170.half i) f hf hshift).2
    change Auxiliary1034.normalizedMass L β (fun A => ∏ k : Fin (2 * m),
      if (ContactGraph.cycle m).odd k then
        (if Auxiliary170.half k = Auxiliary170.half i then f else fun _ => 1) (A k) * ((1 : ℝ≥0) : ℝ≥0∞)
      else 1) ≤ _ at h'
    simp only [ENNReal.coe_one, mul_one, ite_apply,
      (site_products (Auxiliary170.half i) _ f).2] at h'
    exact h'

set_option linter.unusedVariables false in
/-- Energy bounds from the volume-block Hilbert-Schmidt input at one history point. -/
theorem energy_of_hs {L : ℕ} {β : ℝ≥0} {pa pb pc : ℕ} {C : ℝ} (hpc : pc = 0)
    (h :
                let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
                let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
                  percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
                let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
                let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
                    (A C : Sh) (z : Fin 6 → ℤ) =>
                  mFourier z θ * markedContactKernel L β
                    (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
                      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
                let block := fun θ f test A C => ∑' z, term θ f test A C z
                let G := flowG L β
                let χ := chiReal L β
                let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ pb
                let vb := volumeBiased L β
                let z := fun A => normalizedVolume L β A
                let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ pb)) A.val
                let pair := rootBracket L β (fun ω A =>
                  ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
                      ENNReal.ofReal (z A ^ (2 * pa) * z C ^ (2 * pb))) / ENNReal.ofReal (G * χ ^ 2)
                let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) *
                  ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * pa)) * R A ^ 2
                let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) * pair
                (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
                ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
                  (∀ A C, Summable (term θ f test A C) ∧
                    ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
                  (∑' (A : Sh) (C : Sh), prob A * prob C *
                    ‖(Z A : ℂ) ^ pa * block θ f test A C * (Z C : ℂ) ^ pc‖ₑ ^ 2) ≤ first ∧
                  first ≤ second ∧ second ≤ ENNReal.ofReal (C * G ^ (-(3 : ℤ)))
    ) :
    ∀ θ, (∀ A P, Summable (Auxiliary1034.term L β θ pb (fun _ => 1) A P)) ∧
      Auxiliary1034.energy L β (Auxiliary1034.kernel L β pa pb (fun _ => 1) θ) ≤
        ENNReal.ofReal (C * flowG L β ^ (-(3 : ℤ))) := by
  subst hpc
  intro θ
  have h' := h.2 θ (fun _ => 1) (fun _ => le_rfl)
  refine ⟨fun A P => (h'.1 A P).1, ?_⟩
  have h'' := h'.2.1.trans (h'.2.2.1.trans h'.2.2.2)
  simp only [pow_zero, mul_one] at h''
  exact h''

end Auxiliary2838
end Z6
