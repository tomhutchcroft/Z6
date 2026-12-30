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
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux
import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux2
import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux4
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.AdmissibleKernelSchurBoundsAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux9
import all Z6.Proofs.OddFirstPathSingleLeafBoundV2

/-!
# Window bookkeeping and the leaf step for the subpath bound on a history window

Window families are those of `OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux`. The guarded
leaf step is the first conjunct of `odd_first_path_single_leaf_bound_of_inputs_v2`, whose proof is
copied below with the entry bundle replaced by the two positivity facts it used.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2747
open Auxiliary2721

/-- Positivity facts of a window point, for small `j`. -/
abbrev Good (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  0 < j ∧ j < 1 ∧ 0 < flowLambda L β ∧ flowLambda L β < 1 ∧ 0 < flowG L β ∧
    (β : ℝ≥0∞) < criticalIntensity L

/-- The cutoff exponent of the history conclusions. -/
noncomputable abbrev cutH (L : ℕ) (β : ℝ≥0) (j Γ : ℝ) : ℝ := Γ * Real.log j / Real.log (flowLambda L β)

/-- A family whose predicate is only asked under the positivity facts of the window point. -/
abbrev FamG (K₀ c₀ C₀ : ℝ) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop) : Prop :=
  Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => Good L j β → Q C L j β)

theorem good_of_ctx {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {M : ℝ} {J : ℕ} {K₁ : ℝ} {L : ℕ} {a b j : ℝ} {β : ℝ≥0} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hj1 : j < 1 / (C₀ + 1))
    (ctx : Ctx K₀ c₀ C₀ Cmom Cpair Csmall Cpiv M J K₁ L a b j β) : Good L j β := by
  obtain ⟨hab, hj, h1b, blk, small, hβa, hS, hwin⟩ := ctx
  obtain ⟨hcj, hlj, hcG, -⟩ := blk β hS
  have hC1 : 1 / (C₀ + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hl : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc₀ hj) hcj
  have hl1 : flowLambda L β < 1 := by
    refine lt_of_le_of_lt hlj ((mul_lt_mul_of_pos_left hj1 hC₀).trans_le ?_)
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  exact ⟨hj, hj1.trans hC1, hl, hl1, lt_of_lt_of_le hc₀ hcG, hS.1⟩

theorem fam'_drop_good {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {Q : ℝ → ℕ → ℝ → ℝ≥0 → Prop}
    (h : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => Good L j β → Q C L j β)) :
    Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q := by
  intro M
  obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := h M
  refine ⟨J, hJ, K₁, hK, C, hC, min j₀ (1 / (C₀ + 1)),
    ⟨lt_min hj₀.1 (by positivity), (min_le_left _ _).trans_lt hj₀.2⟩, ?_⟩
  intro L a b j β hL hjj ctx
  exact H L a b j β hL (lt_of_lt_of_le hjj (min_le_left _ _)) ctx
    (good_of_ctx hc₀ hC₀ (lt_of_lt_of_le hjj (min_le_right _ _)) ctx)

/-- Two families combine into one, with the constants added. -/
theorem fam'_combine {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {p q r : ℝ → ℕ → ℝ → ℝ≥0 → Prop}
    (hp : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => Good L j β → p C L j β))
    (hq : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => Good L j β → q C L j β))
    (hr : ∀ (C D : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0), Good L j β → p C L j β → q D L j β →
      r (C + D) L j β) :
    Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (fun C L j β => Good L j β → r C L j β) := by
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := fam_uniform
    (fun b : Bool => match b with
      | true => (fun C L j β => Good L j β → p C L j β)
      | false => (fun C L j β => Good L j β → q C L j β))
    (fun b => by cases b; exacts [hq, hp]) M
  refine ⟨J, hJ, K₁, hK₁, Cf true + Cf false, add_pos (hCf true) (hCf false), j₀,
    ⟨hj₀, hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx hg
  have h := H L a b j β hL hjj ctx
  exact hr _ _ L j β hg (h true hg) (h false hg)

theorem leaf_first
    (h_exch : ∀ (L : ℕ) (β : ℝ≥0)
      (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
      (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
      (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
      (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
      (_hOE : ∀ i, Disjoint (O i) E),
      let U := Finset.univ.biUnion O
      let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
        if ∀ x ∈ e.1, x ∈ S then ω e else false
      let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
      let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
      let μ := percolationMeasure L β
      μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
        μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ s + 1) (Γ : ℝ) (oddStart : Bool) :
    let lam := flowLambda L β
    let g := ContactGraph.path (s + 1) oddStart
    let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
    let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
      have hi := i.isLt
      change i.val < s + 1 at hi
      change u + i.val < s + 1 + 1
      omega⟩
    let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
      have he := e.isLt
      change e.val < s at he
      change u + e.val < s + 1
      omega⟩
    ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
      2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      (∀ i, i ∉ Set.range embed → a i = 0) →
    ∀ ha : (∀ j, a (embed j) = aQ j),
    ∀ Φ : LabelledTest q aQ,
      (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
      (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
      (∀ η A A' ℓ v,
        (∀ j, q.odd j = true → A j = A' j) →
        (∀ j, q.odd j = false → A j ⊆ A' j) →
        Φ η A ℓ v ≤ Φ η A' ℓ v) →
    let test : LabelledTest q aQ := fun η A ℓ v =>
      Φ (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v
    let lifted : LabelledTest g a := fun η A ℓ v =>
      test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
        (fun j t => v (embed j) (Fin.cast (ha j).symm t))
    let neighbour : Fin g.n := if u = 0 then embed (Fin.last s) else embed ⟨0, Nat.zero_lt_succ s⟩
    let cap := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
      normalizedVolume L β (A neighbour) ≤ lam ^ (-Γ) ∧
        attachRate L β 1 (A neighbour) ≤ lam ^ (-3 * Γ)
    let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
        (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    (q.odd root = true ∨ g.odd neighbour = true ∨ embed root = neighbour ∨ Inv test) →
      exposureJo L β g (embed root) a
        (withCutoff L β g a Γ fun η A ℓ v => if cap A then lifted η A ℓ v else 0) ≤
        lam ^ (-5 * Γ) * exposureJo L β q root aQ (withCutoff L β q aQ Γ test) := by
  intro lam g q embed edge root a aQ h2 h4 hz ha Φ h1 hm hmono test lifted neighbour cap Inv guard
  have hq : ∃ s' b, q = ContactGraph.path s' b := ⟨s, _, rfl⟩
  have hunit : exposureUnit L β g a = flowG L β * chiReal L β * exposureUnit L β q aQ := by
    refine V2.OddFirstPathSingleLeafBound.path_unit rfl rfl rfl
      embed ?_ a aQ hz ha
    intro i j h
    exact Fin.ext (by simpa [embed] using congrArg Fin.val h)
  refine V2.OddFirstPathSingleLeafBound.normalize_path hβ hG hl g q hq (embed root) root a aQ Γ _
    test (fun η A ℓ v => ?_) hunit ?_
  · exact h1 _ _ _ _
  · have hcore (r : Fin q.n)
        (hr : q.odd r = true ∨ g.odd neighbour = true ∨ embed r = neighbour) :=
      V2.OddFirstPathSingleLeafBound.leaf_core h_exch
        hL hβ hG hl s u hs hu Γ oddStart embed (fun _ => rfl) edge (fun _ => rfl) r a aQ hz ha
        Φ hmono test rfl neighbour rfl hr
    rcases guard with h | h | h | hInv
    · exact hcore root (Or.inl h)
    · exact hcore root (Or.inr (Or.inl h))
    · exact hcore root (Or.inr (Or.inr h))
    · -- mass transport: move the root to the neighbour on both sides
      let r' : Fin q.n := if u = 0 then Fin.last s else ⟨0, Nat.zero_lt_succ s⟩
      have hr' : embed r' = neighbour := by
        by_cases h0 : u = 0 <;> simp [r', neighbour, h0]
      have hemb : Measurable fun η : Fin g.n → Bond → Bool => η ∘ embed :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply (embed j)
      have htm : ∀ A ℓ v, Measurable fun η => test η A ℓ v :=
        V2.OddFirstPathSingleLeafBound.masked_measurable Φ hm
      have hFq := V2.OddFirstPathSingleLeafBound.withCutoff_inv L β q aQ Γ test
        (fun z η A ℓ v => (hInv z η A ℓ v).symm)
      have hFqm := V2.OddFirstPathSingleLeafBound.withCutoff_measurable L β q aQ Γ test htm
      have hin (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
          (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
          (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) :
          (if cap (Auxiliary2984.AlternatingCycleLocalPathTestBound.shA z A) then
            lifted (Auxiliary2984.AlternatingCycleLocalPathTestBound.shW z η)
              (Auxiliary2984.AlternatingCycleLocalPathTestBound.shA z A)
              (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) else 0) =
            if cap A then lifted η A ℓ v else 0 := by
        have hcap : cap (Auxiliary2984.AlternatingCycleLocalPathTestBound.shA z A) ↔ cap A := by
          simp only [cap, Auxiliary2984.AlternatingCycleLocalPathTestBound.shA,
            V2.OddFirstPathSingleLeafBound.normalizedVolume_image, Auxiliary150.attach_one_shift]
        have hlift : lifted (Auxiliary2984.AlternatingCycleLocalPathTestBound.shW z η)
            (Auxiliary2984.AlternatingCycleLocalPathTestBound.shA z A)
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) = lifted η A ℓ v :=
          (hInv z (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
            (fun j t => v (embed j) (Fin.cast (ha j).symm t))).symm
        rw [hlift]
        exact if_congr hcap rfl rfl
      have hFg := V2.OddFirstPathSingleLeafBound.withCutoff_inv L β g a Γ
        (fun η A ℓ v => if cap A then lifted η A ℓ v else 0) hin
      have hFgm := V2.OddFirstPathSingleLeafBound.withCutoff_measurable L β g a Γ
        (fun η A ℓ v => if cap A then lifted η A ℓ v else 0) (fun A ℓ v => by
          by_cases hc : cap A
          · simp only [hc, ite_true]
            exact (htm _ _ _).comp hemb
          · simp only [hc, ite_false]
            exact measurable_const)
      rw [V2.OddFirstPathSingleLeafBound.jo_reroot L β g a _ hFg hFgm
          (V2.OddFirstPathSingleLeafBound.path_inc (s + 1) (by omega) oddStart)
          (embed root) (embed r'),
        V2.OddFirstPathSingleLeafBound.jo_reroot L β q aQ _ hFq hFqm
          (V2.OddFirstPathSingleLeafBound.path_inc s hs _) root r']
      exact hcore r' (Or.inr (Or.inr hr'))

theorem lam_pow_mul {l j Γ : ℝ} (c : ℝ) (hl : 0 < l) (hl1 : l < 1) (hj : 0 < j) :
    l ^ (c * (Γ * Real.log j / Real.log l)) = j ^ (c * Γ) := by
  have h0 : Real.log l ≠ 0 := (Real.log_neg hl hl1).ne
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
  congr 1
  field_simp

/-- The guarded leaf step on a history window, in the powers of `j`: the cutoff exponent is `cutH L β
j Γ`, so the scale `lam` to this exponent is `j` to `Γ`. -/
theorem leaf_hist
    (h_exch : ∀ (L : ℕ) (β : ℝ≥0)
      (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
      (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
      (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
      (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
      (_hOE : ∀ i, Disjoint (O i) E),
      let U := Finset.univ.biUnion O
      let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
        if ∀ x ∈ e.1, x ∈ S then ω e else false
      let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
      let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
      let μ := percolationMeasure L β
      μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
        μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    {L : ℕ} {β : ℝ≥0} {j : ℝ} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hj : 0 < j) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1)
    (s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ s + 1) (Γ : ℝ) (oddStart : Bool) :
    let g := ContactGraph.path (s + 1) oddStart
    let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
    let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
      have hi := i.isLt
      change i.val < s + 1 at hi
      change u + i.val < s + 1 + 1
      omega⟩
    let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
      have he := e.isLt
      change e.val < s at he
      change u + e.val < s + 1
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
    let neighbour : Fin g.n := if u = 0 then embed (Fin.last s) else embed ⟨0, Nat.zero_lt_succ s⟩
    let cap := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
      normalizedVolume L β (A neighbour) ≤ j ^ (-Γ) ∧
        attachRate L β 1 (A neighbour) ≤ j ^ (-3 * Γ)
    let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
        (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun jp => shiftConfig z (η jp)) (fun jp => (A jp).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun jp k => v jp k + z)
    (q.odd root = true ∨ g.odd neighbour = true ∨ embed root = neighbour ∨ Inv test) →
      exposureJo L β g (embed root) a
        (withCutoff L β g a (cutH L β j Γ) fun η A ℓ v => if cap A then lifted η A ℓ v else 0) ≤
        j ^ (-5 * Γ) * exposureJo L β q root aQ (withCutoff L β q aQ (cutH L β j Γ) test) := by
  intro g q embed edge root a aQ h2 h4 hz ha Φ h1 hm hmono test lifted neighbour cap Inv guard
  have key := leaf_first h_exch hL hβ hG hl s u hs hu (cutH L β j Γ) oddStart root a aQ h2 h4 hz
    ha Φ h1 hm hmono
  dsimp only at key
  have e1 : flowLambda L β ^ (-(cutH L β j Γ)) = j ^ (-Γ) :=
    by simpa using lam_pow_mul (Γ := Γ) (-1) hl hl1 hj
  have e2 : flowLambda L β ^ (-3 * cutH L β j Γ) = j ^ (-3 * Γ) :=
    lam_pow_mul (Γ := Γ) (-3) hl hl1 hj
  have e3 : flowLambda L β ^ (-5 * cutH L β j Γ) = j ^ (-5 * Γ) :=
    lam_pow_mul (Γ := Γ) (-5) hl hl1 hj
  rw [e1, e2, e3] at key
  exact key guard

end Auxiliary2747
end Z6
