module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux2
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux4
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

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace V2
namespace OddFirstPathSingleLeafBound

/-- The raw leaf comparison in the three guard cases that need no translation invariance: odd root,
odd neighbour, or root at the neighbour. -/
theorem leaf_core
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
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
    (s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ s + 1) (Γ : ℝ) (oddStart : Bool)
    (embed : Fin (ContactGraph.path s ((u % 2 == 1) != oddStart)).n →
      Fin (ContactGraph.path (s + 1) oddStart).n)
    (hembed : ∀ i, (embed i).val = u + i.val)
    (edge : Fin (ContactGraph.path s ((u % 2 == 1) != oddStart)).m →
      Fin (ContactGraph.path (s + 1) oddStart).m)
    (hedge : ∀ e, (edge e).val = u + e.val)
    (r : Fin (ContactGraph.path s ((u % 2 == 1) != oddStart)).n)
    (a : Fin (ContactGraph.path (s + 1) oddStart).n → ℕ)
    (aQ : Fin (ContactGraph.path s ((u % 2 == 1) != oddStart)).n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = aQ j)
    (Φ : LabelledTest (ContactGraph.path s ((u % 2 == 1) != oddStart)) aQ)
    (hmono : ∀ η A A' ℓ v,
      (∀ j, (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd j = true → A j = A' j) →
      (∀ j, (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd j = false → A j ⊆ A' j) →
      Φ η A ℓ v ≤ Φ η A' ℓ v)
    (test : LabelledTest (ContactGraph.path s ((u % 2 == 1) != oddStart)) aQ)
    (htest : test = fun η A ℓ v => Φ (fun j e =>
      if (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd j = true ∧ (∀ x ∈ e.val, x ∈ A j)
      then η j e else false) A ℓ v)
    (nb : Fin (ContactGraph.path (s + 1) oddStart).n)
    (hnb : nb = if u = 0 then embed (Fin.last s) else embed ⟨0, Nat.zero_lt_succ s⟩)
    (hr : (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd r = true ∨
      (ContactGraph.path (s + 1) oddStart).odd nb = true ∨ embed r = nb) :
    exposureSum L β (ContactGraph.path (s + 1) oddStart) (embed r)
        (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
        (withCutoff L β _ a Γ fun η A ℓ v =>
          if normalizedVolume L β (A nb) ≤ flowLambda L β ^ (-Γ) ∧
              attachRate L β 1 (A nb) ≤ flowLambda L β ^ (-3 * Γ) then
            test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
              (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
        exposureSum L β (ContactGraph.path s ((u % 2 == 1) != oddStart)) r
          (Auxiliary164.joLaw _) (Auxiliary164.joEta _) aQ (withCutoff L β _ aQ Γ test) := by
  have htI : Auxiliary164.Ex.Internal test := by
    rw [htest]
    exact masked_internal Φ
  have hnbQ : embed (nbQ s u oddStart) = nb := by
    rw [hnb]
    apply Fin.ext
    rw [hembed, nbQ_val]
    split_ifs with h0
    · exact (hembed (Fin.last s)).symm
    · exact ((hembed ⟨0, Nat.zero_lt_succ s⟩).trans (by simp)).symm
  cases hleaf : (ContactGraph.path (s + 1) oddStart).odd (leafPos s u oddStart)
  · -- odd neighbour, even leaf
    subst hnbQ
    exact leaf_even_raw hL hβ hG hl s u hu Γ oddStart embed hembed edge hedge r a aQ hz ha test htI
      hleaf _ fun _ h => h
  · -- even neighbour, odd leaf: the root is odd or the neighbour
    have hnbe : (ContactGraph.path (s + 1) oddStart).odd nb = false := by
      have hp := leaf_parity s u oddStart hu embed hembed
      rw [hleaf, hnbQ] at hp
      cases h : (ContactGraph.path (s + 1) oddStart).odd nb
      · rfl
      · rw [h] at hp
        exact absurd hp (by decide)
    have hr' : (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd r = true ∨ embed r = nb := by
      rcases hr with h | h | h
      · exact Or.inl h
      · rw [hnbe] at h
        exact absurd h (by decide)
      · exact Or.inr h
    subst hnbQ
    have hr'' : (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd r = true ∨
        r = nbQ s u oddStart := by
      rcases hr' with h | h
      · exact Or.inl h
      · exact Or.inr (embed_injective s u oddStart embed hembed h)
    have hnbq : (ContactGraph.path s ((u % 2 == 1) != oddStart)).odd (nbQ s u oddStart) =
        false := by
      rw [par_embed s u oddStart hu embed hembed]
      exact hnbe
    subst htest
    refine (leaf_odd_reduce s u hu Γ oddStart embed hembed edge hedge r a aQ hz ha _ htI hleaf _
      (fun A' => normalizedVolume L β (A' (nbQ s u oddStart)) ≤ flowLambda L β ^ (-Γ) ∧
        attachRate L β 1 (A' (nbQ s u oddStart)) ≤ flowLambda L β ^ (-3 * Γ))
      (fun _ h => h)).trans ?_
    have hHI := Auxiliary164.withCutoff_internal L β _ aQ Γ _ htI
    rw [Auxiliary164.jo_expand L β _ r aQ _ hHI]
    simp only [Auxiliary2412.lawMeasure_atom]
    rw [Auxiliary2412.tsum_tuple]
    exact odd_glue h_odd_tuple_single_cluster_exposure_exchange hL hβ hG hl Γ _ aQ r _ hnbq hr''
      (path_inc s hs _) Φ hmono

end OddFirstPathSingleLeafBound
end V2

set_option linter.unusedVariables false in
/-- Retaining a length-one-shorter subpath fixes the omitted endpoint. The cap is inserted only at its
neighbour. The exchange is the exact law of two specified disjoint finite clusters. Odd positions
can supply their internal bonds. Even positions supply their sets and labels.
The per-site measure is rooted with weight 1/|A_root|; restoring the leaf in the other even domains
keeps the root share only if the root is odd, the neighbour is odd, or the root is the neighbour;
otherwise the root is first moved by mass transport, which needs simultaneous translation invariance
of the masked test. Only the first conjunct carries this condition; the cap estimate and the
exchange identity do not need it. -/
theorem odd_first_path_single_leaf_bound_of_inputs_v2
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (hr : ∀ i, r i ∈ O i) (hv : v ∈ E) (hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E))) (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (hn : n = s + 1) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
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
        ((q.odd root = true ∨ g.odd neighbour = true ∨ embed root = neighbour ∨ Inv test) →
          exposureJo L β g (embed root) a
            (withCutoff L β g a Γ fun η A ℓ v => if cap A then lifted η A ℓ v else 0) ≤
            lam ^ (-5 * Γ) * exposureJo L β q root aQ (withCutoff L β q aQ Γ test)) ∧
        (∀ (B S : Finset (Fin 6 → ℤ)), B ⊆ S →
          normalizedVolume L β B ≤ lam ^ (-Γ) → attachRate L β 1 B ≤ lam ^ (-3 * Γ) →
          (∑ x ∈ B, ∑' y : Fin 6 → ℤ,
            if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
              percolationMeasure L β
                {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
                  ((clusterOff S ω y).encard : ℝ≥0∞)}
            else 0) ≤ ENNReal.ofReal
              (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) ∧
          G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B ≤
            G * χ * lam ^ (-5 * Γ)) ∧
        (∀ (U B D : Finset (Fin 6 → ℤ)), Disjoint U B → Disjoint U D → Disjoint B D →
          let π := fun (S H : Finset (Fin 6 → ℤ)) =>
            percolationMeasure L β {ω | (H : Set (Fin 6 → ℤ)) ∈ clustersOff S ω}
          π U D * π (U ∪ D) B = π U B * π (U ∪ B) D) := by
  subst hn
  refine ⟨1, fun L hL T H β hβ hs0 hT => ?_⟩
  have hb := V2.OddFirstPathSingleLeafBound.stopped_cost_and_exchange
    h_odd_tuple_single_cluster_exposure_exchange hL H hβ hs0 hT Γ
  intro lam G χ oddStart g q embed edge root a aQ h2 h4 hz ha Φ h1 hm hmono test lifted neighbour cap Inv
  refine ⟨?_, hb.1, hb.2⟩
  have hG := Auxiliary282.flowG_pos_stopped hL H hβ hs0 hT
  have hb0 := (Auxiliary269.lambda_le_of_stopped hL H hβ hs0 hT).1
  have hl : 0 < flowLambda L β :=
    flowLambda_pos hL (by linarith only [hb0] : (0 : ℝ) < β) (by simpa using hβ)
  intro guard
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
      V2.OddFirstPathSingleLeafBound.leaf_core h_odd_tuple_single_cluster_exposure_exchange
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

end Z6
