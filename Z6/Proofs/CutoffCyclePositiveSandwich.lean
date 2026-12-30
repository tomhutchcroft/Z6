module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-!
# The cutoff cycle sandwich, conditional on the three graph comparisons

The conditional theorem takes the odd-first comparison, the alternating exposure chain and the
labelled parity exchange as premises. The lower bound chains the alternating chain, the parity
exchange (which turns `I` into the tilted odd-first exposure), the tilt comparison of the helper
files and the odd-first comparison. The upper bounds chain the odd-first comparison, the tilt
split (whose error is the boundary error) and the alternating chain.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary164

private theorem state_eq {g : ContactGraph} (η η' : Fin g.n → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ))
    (he : ∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) (i : Fin g.n) :
    ((A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i}) :
        Finset (Fin 6 → ℤ) × Set Bond) =
      (A i, {e : Bond | η' i e = true ∧ ∀ x ∈ e.1, x ∈ A i}) := by
  refine Prod.ext rfl (Set.ext fun e => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← he i e h2]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [he i e h2]; exact h1, h2⟩

private theorem sum_or_split {ι : Type*} (s : Finset ι) (p q : ι → Prop) (f : ι → ℝ) :
    ∑ i ∈ s.filter (fun i => p i ∨ q i), f i =
      ∑ i ∈ s.filter q, f i + ∑ i ∈ s.filter (fun i => p i ∧ ¬ q i), f i := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]

end Auxiliary164

set_option linter.unusedVariables false in
theorem cutoff_cycle_positive_sandwich_of_inputs
    (h_odd_first_distinct_graph_comparison : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) ∧
      ((g.odd root = true ∨ Inv F) →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint))
    (h_conditional_alternating_exposure_chain : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let I := exposureI L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      I ≤ Iall ∧
      ((g.odd root = false ∨ Inv F) → Iall ≤ exposureIe L β g root a (cut F)) ∧
      (Inv F → Iall ≤ I +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) ×
            Finpartition (g.parityClass true) => partitionIdentifies π.2),
          identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint))
    (h_labelled_parity_exchange : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v),
    let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
    exposureI L β g root a F = exposureJo L β g root a tilted ∧
      (exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
          (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)))
        (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
      exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
          ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
        (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let Ie := exposureIe L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      let G := exposureG L β g root a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G) ∧
      ((g.odd root = false ∨ Inv F) → G ≤ Ie + boundaryError L β g root a γ) ∧
      (exposureIe L β g root a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g root a (cut (fun _ _ _ _ => 1)) = deletionError L β g root a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureG L β g root a (cut joint) ≤
          exposureIe L β g root a (cut joint) + boundaryError L β g root a γ := by
  intro Shape Labels state cut Inv b hb f hfm hf1 F Ie Iall G
  have hst : ∀ (η η' : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
      (he : ∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) i, state η A i = state η' A i :=
    fun η η' A he i => Auxiliary164.state_eq η η' A he i
  have hFi : Auxiliary164.Ex.Internal F := by
    intro η η' A ℓ v he
    simp only [F, hst η η' A he]
  have hF1 : ∀ η A ℓ v, F η A ℓ v ≤ 1 := fun η A ℓ v =>
    mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 _ _ _)
  -- the comparison `I ≤ J^o ≤ I + E_bd` for any internal test bounded by one
  have key : ∀ T : LabelledTest g a, (∀ η A ℓ v, T η A ℓ v ≤ 1) → Auxiliary164.Ex.Internal T →
      exposureI L β g root a (cut T) ≤ exposureJo L β g root a (cut T) ∧
      exposureJo L β g root a (cut T) ≤ exposureI L β g root a (cut T) +
        boundaryError L β g root a γ := by
    intro T hT1 hTi
    have hex := (h_labelled_parity_exchange L β hβ g hg root a (cut T)
      (Auxiliary164.withCutoff_internal L β g a γ T hTi)).1
    rw [hex]
    exact ⟨Auxiliary164.jo_tilt_le hβ g hg root a γ T hT1, Auxiliary164.jo_le_tilt_add hβ g hg root a γ T hT1 hTi⟩
  have hodd := h_odd_first_distinct_graph_comparison L hL β hβ γ hγ g hg root a b hb f hfm hf1
  have hchain := h_conditional_alternating_exposure_chain L hL β hβ γ hγ g hg root a b hb f hfm hf1
  have hGJ : exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) := hodd.1
  have hJG : (g.odd root = true ∨ Inv F) → exposureJo L β g root a (cut F) ≤
      exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2 := hodd.2.1
  have hII : exposureI L β g root a (cut F) ≤ exposureIall L β g root a (cut F) := hchain.1
  have hIe : (g.odd root = false ∨ Inv F) →
      exposureIall L β g root a (cut F) ≤ exposureIe L β g root a (cut F) := hchain.2.1
  have hIall : Inv F → exposureIall L β g root a (cut F) ≤ exposureI L β g root a (cut F) +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) ×
            Finpartition (g.parityClass true) => partitionIdentifies π.2),
          identifiedG L β g root a γ π.1 π.2 := hchain.2.2.1
  have hk := key F hF1 hFi
  refine ⟨fun hInv => ?_, fun hroot => ?_, rfl, fun h hhm hh1 => ?_⟩
  · have h1 := hIall hInv
    have h2 := hJG (Or.inr hInv)
    have h3 := Auxiliary164.sum_or_split (Finset.univ : Finset (Finpartition (g.parityClass false) ×
        Finpartition (g.parityClass true))) (fun π => partitionIdentifies π.1)
      (fun π => partitionIdentifies π.2) (fun π => identifiedG L β g root a γ π.1 π.2)
    have h4 : identificationError L β g root a γ =
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
            partitionIdentifies π.2), identifiedG L β g root a γ π.1 π.2 +
        ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2 := by
      unfold identificationError
      convert h3 using 4
    have h5 := hk.1
    change Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G
    change exposureIe L β g root a (cut F) - (exposureIe L β g root a (cut F) -
      exposureIall L β g root a (cut F)) - _ ≤ exposureG L β g root a (cut F)
    linarith
  · have h1 := hIe hroot
    have h2 := hk.2
    change exposureG L β g root a (cut F) ≤ exposureIe L β g root a (cut F) +
      boundaryError L β g root a γ
    linarith
  · intro joint hroot
    have hTi : Auxiliary164.Ex.Internal joint := by
      intro η η' A ℓ v he
      simp only [joint, hst η η' A he]
    have hT1 : ∀ η A ℓ v, joint η A ℓ v ≤ 1 := fun η A ℓ v =>
      mul_le_one' (mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 _ _ _)) (hh1 _ _)
    have h1 : exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint) :=
      hodd.2.2 h hhm hh1
    have h2 : exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint) :=
      hchain.2.2.2 h hhm hh1 hroot
    have h3 := (key joint hT1 hTi).2
    change exposureG L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint) +
      boundaryError L β g root a γ
    linarith

end Z6
