module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-! cyc:pruning -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

theorem rearr (m i bP bQ c j k p : ℝ≥0∞) (h : bP ≤ bQ) :
    (m * ((i * bP) * c)) * (j * (k * p)) ≤ (m * ((i * bQ) * k)) * (c * (j * p)) :=
  calc _ = (m * i * k * c * j * p) * bP := by ring
    _ ≤ (m * i * k * c * j * p) * bQ := by gcongr
    _ = _ := by ring

theorem leaf_even_raw {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (s u : ℕ) (hu : u + s ≤ s + 1) (Γ : ℝ) (b : Bool)
    (embed : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n →
      Fin (ContactGraph.path (s + 1) b).n)
    (hembed : ∀ i, (embed i).val = u + i.val)
    (edge : Fin (ContactGraph.path s ((u % 2 == 1) != b)).m →
      Fin (ContactGraph.path (s + 1) b).m)
    (hedge : ∀ e, (edge e).val = u + e.val)
    (r : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n)
    (a : Fin (ContactGraph.path (s + 1) b).n → ℕ)
    (aQ : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = aQ j)
    (test : LabelledTest (ContactGraph.path s ((u % 2 == 1) != b)) aQ)
    (htI : Auxiliary164.Ex.Internal test)
    (hleaf : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = false)
    (capP : (Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) → Prop)
    [DecidablePred capP]
    (hcapP : ∀ A, capP A → normalizedVolume L β (A (embed (nbQ s u b))) ≤ flowLambda L β ^ (-Γ) ∧
      attachRate L β 1 (A (embed (nbQ s u b))) ≤ flowLambda L β ^ (-3 * Γ)) :
    exposureSum L β (ContactGraph.path (s + 1) b) (embed r)
        (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
        (withCutoff L β _ a Γ fun η A ℓ v =>
          if capP A then
            test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
              (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
        exposureSum L β (ContactGraph.path s ((u % 2 == 1) != b)) r
          (Auxiliary164.joLaw _) (Auxiliary164.joEta _) aQ (withCutoff L β _ aQ Γ test) := by
  have hFI := Auxiliary164.withCutoff_internal L β (ContactGraph.path (s + 1) b) a Γ _
    (lifted_internal s u b embed edge a aQ ha test htI capP)
  have hHI := Auxiliary164.withCutoff_internal L β (ContactGraph.path s ((u % 2 == 1) != b)) aQ Γ test htI
  refine (Auxiliary164.jo_expand L β _ (embed r) a _ hFI).trans_le ?_
  rw [Auxiliary164.jo_expand L β _ r aQ _ hHI]
  simp only [Auxiliary2412.lawMeasure_atom]
  rw [Auxiliary2412.tsum_tuple, Auxiliary2412.tsum_tuple]
  let capQ := fun (A' : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Finset (Fin 6 → ℤ)) =>
    normalizedVolume L β (A' (nbQ s u b)) ≤ flowLambda L β ^ (-Γ) ∧
      attachRate L β 1 (A' (nbQ s u b)) ≤ flowLambda L β ^ (-3 * Γ)
  let Tq := fun (t : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n →
      Finset (Fin 6 → ℤ) × Finset Bond) =>
    Auxiliary164.Ex.coeff L r (withCutoff L β (ContactGraph.path s ((u % 2 == 1) != b)) aQ Γ test)
      (fun i => (t i).1) (fun i => (t i).2) *
    (percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b)) univ
        (fun i => (t i).1) (fun i => (t i).2)) *
      ∏ i, if (ContactGraph.path s ((u % 2 == 1) != b)).odd i = false then
        percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ)))
          (t i).1 (t i).2) else 1)
  let K := fun (y : Finset (Fin 6 → ℤ) × Finset Bond)
      (t : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    (mergeRate L ((t (nbQ s u b)).1 : Set (Fin 6 → ℤ)) (y.1 : Set (Fin 6 → ℤ)) *
      (((if flowLambda L β ^ Γ ≤ normalizedVolume L β y.1 then 1 else 0) *
        (if capQ (fun i => (t i).1) then 1 else 0)) *
        percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ)))
          y.1 y.2))) * Tq t
  have key (t : Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ) × Finset Bond) :
      Auxiliary164.Ex.coeff L (embed r)
          (withCutoff L β (ContactGraph.path (s + 1) b) a Γ fun η A ℓ v =>
            if capP A then test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
              (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0)
          (fun i => (t i).1) (fun i => (t i).2) *
        (percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path (s + 1) b) univ
            (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ i, if (ContactGraph.path (s + 1) b).odd i = false then
            percolationMeasure L β (Auxiliary164.Ex.cell (univ \
              ((ContactGraph.path (s + 1) b).oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ)))
              (t i).1 (t i).2) else 1) ≤ K (t (leafPos s u b)) (t ∘ embed) := by
    have h1 := coeff_le s u b hu embed hembed edge hedge L β Γ r a aQ hz ha test capP
      (fun i => (t i).1) (fun i => (t i).2)
    have hm := leaf_merge s u b hu embed hembed L (fun i => (t i).1)
    rw [hm] at h1
    have hj := joint_even_leaf s u b hu embed hembed hleaf univ (fun i => (t i).1) (fun i => (t i).2)
    have he := ev_split_even_leaf s u b hu embed hembed L β hleaf (fun i => (t i).1)
      (fun i => (t i).2)
    rw [hj, he]
    have hc : (if capP (fun i => (t i).1) then (1 : ℝ≥0∞) else 0) ≤
        if capQ (fun i => ((t ∘ embed) i).1) then 1 else 0 := by
      by_cases hp : capP (fun i => (t i).1)
      · have hq : capQ (fun i => ((t ∘ embed) i).1) := by
          have h2 := hcapP _ hp
          simp only [capQ, Function.comp_apply]
          exact h2
        rw [ite_eq_left hp, ite_eq_left hq]
      · rw [ite_eq_right hp]
        exact zero_le
    exact (mul_le_mul_left h1 _).trans (rearr _ _ _ _ _ _ _ _ hc)
  have hodd : (ContactGraph.path s ((u % 2 == 1) != b)).odd (nbQ s u b) = true := by
    rw [par_embed s u b hu embed hembed]
    have hp := leaf_parity s u b hu embed hembed
    rw [hleaf] at hp
    cases h : (ContactGraph.path (s + 1) b).odd (embed (nbQ s u b))
    · rw [h] at hp
      exact absurd hp (by decide)
    · rfl
  refine (tsum_le_tsum key).trans ?_
  refine (split_coord embed (leafPos s u b) (leaf_cover s u b hu embed hembed) K).trans ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun t => ?_
  simp only [K]
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact leaf_sum_bound hL hβ hG hl Γ _ _
    (Finset.subset_biUnion_of_mem (fun i => (t i).1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩)) (capQ (fun i => (t i).1)) id
