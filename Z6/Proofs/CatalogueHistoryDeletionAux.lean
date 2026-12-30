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
public import Z6.Proofs.AlternatingCycleAllEvenDeletionBoundAux
import Z6.Proofs.AlternatingCycleAllEvenDeletionBound
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux

/-!
# Deletion error at one history point

The factor four in the cutoff is absorbed by `4 j ^ γ ≤ j ^ (8γ/9)` for small `j`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2841

/-- The cutoff power `λ ^ (γ log j / log λ)` equals `j ^ γ`. -/
theorem thr {j lam γ : ℝ} (hj : 0 < j) (hl : 0 < lam) (hl1 : lam < 1) :
    lam ^ (γ * Real.log j / Real.log lam) = j ^ γ := by
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
  congr 1
  calc
    _ = (γ * Real.log j) * (Real.log lam / Real.log lam) := by ring
    _ = _ := by rw [div_self (Real.log_neg hl hl1).ne, mul_one, mul_comm]

/-- The factor four in the cutoff: `4 j ^ γ ≤ j ^ (8γ/9)` for small `j`. -/
theorem small_scale {γ : ℝ} (hγ : 0 < γ) :
    ∃ j₄ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℝ, 0 < j → j < j₄ → 4 * j ^ γ ≤ j ^ (8 * γ / 9) := by
  refine ⟨(1 / 4 : ℝ) ^ (9 / γ), ⟨by positivity,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩, ?_⟩
  intro j hj hjj
  have hq : j ^ (γ / 9) ≤ ((1 / 4 : ℝ) ^ (9 / γ)) ^ (γ / 9) :=
    Real.rpow_le_rpow hj.le hjj.le (by positivity)
  rw [← Real.rpow_mul (by norm_num), show 9 / γ * (γ / 9) = 1 by field_simp,
    Real.rpow_one] at hq
  calc
    4 * j ^ γ = (4 * j ^ (γ / 9)) * j ^ (8 * γ / 9) := by
      rw [mul_assoc, ← Real.rpow_add hj, show γ / 9 + 8 * γ / 9 = γ by ring]
    _ ≤ 1 * j ^ (8 * γ / 9) := by gcongr; linarith
    _ = _ := one_mul _

/-- The deletion error at one history point from the alternating small-cluster mass at the
exponent `8γ/9` (the cutoff test), the near losses and the far losses at the retained-volume
threshold `m = j ^ γ ζ`. -/
theorem point {k L : ℕ} {β : ℝ≥0} (hk : 0 < 2 * k) (mk : Fin (2 * k) → ℕ)
    {j γ ca C₁ C₂ C₃ : ℝ} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hj : 0 < j) (hj1 : j < 1)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1) (hγ : 0 < γ) (hγ' : γ ≤ 2e-6)
    (h4 : 4 * j ^ γ ≤ j ^ (8 * γ / 9)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 < C₃)
    (hs : exposureIe L β (ContactGraph.cycle k) ⟨0, hk⟩ mk (fun _ A _ _ =>
      if cutoffWeight L β (ContactGraph.cycle k)
        (8 * γ / 9 * Real.log j / Real.log (flowLambda L β)) A = 0 then 1 else 0) ≤
      C₁ * j ^ ca)
    (hn : ∀ jp : Fin (2 * k), (ContactGraph.cycle k).odd jp = true →
      exposureIe L β (ContactGraph.cycle k) ⟨0, hk⟩ mk
        (Auxiliary1290.nearTest mk (j ^ γ * zetaReal L β) jp) ≤ C₂ * j ^ (γ / 4))
    (hf : ∀ jp : Fin (2 * k), (ContactGraph.cycle k).odd jp = true →
      ∃ (s : Finset (Fin (2 * k))) (f : Fin (2 * k) → ℝ),
        exposureIe L β (ContactGraph.cycle k) ⟨0, hk⟩ mk
          (Auxiliary1290.farTest mk (j ^ γ * zetaReal L β) jp) ≤ ∑ l ∈ s, f l ∧
        ∀ l ∈ s, f l ≤ C₃ * j ^ (2 / 5 - 22 * γ)) :
    deletionError L β (ContactGraph.cycle k) ⟨0, hk⟩ mk
        (γ * Real.log j / Real.log (flowLambda L β)) ≤
      (Fintype.card (Option (Fin (2 * k) × Bool)) * (C₁ + C₂ + ((2 * k : ℕ) : ℝ) * C₃)) *
        j ^ min ca (γ / 9) := by
  have hF : 0 ≤ ((2 * k : ℕ) : ℝ) * C₃ := by positivity
  have hlift (D e : ℝ) (hD : 0 ≤ D) (hD' : D ≤ C₁ + C₂ + ((2 * k : ℕ) : ℝ) * C₃)
      (he : min ca (γ / 9) ≤ e) :
      D * j ^ e ≤ (C₁ + C₂ + ((2 * k : ℕ) : ℝ) * C₃) * j ^ min ca (γ / 9) :=
    mul_le_mul hD' (Real.rpow_le_rpow_of_exponent_ge hj hj1.le he) (Real.rpow_nonneg hj.le _)
      (hD.trans hD')
  have hlaw : Auxiliary1292.law (ContactGraph.cycle k) (ContactGraph.cycle k).evenNeighbourUnion =
      fun ω A => ∀ i, if (ContactGraph.cycle k).odd i then (A i : Set (Fin 6 → ℤ)) ∈
        clustersOff ((ContactGraph.cycle k).evenNeighbourUnion A i) (ω (some i))
        else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)) := by
    funext ω A
    apply propext
    constructor
    · rintro ⟨h1, h2⟩ i
      cases hi : (ContactGraph.cycle k).odd i
      · simpa [hi] using h1 i hi
      · simpa [hi] using h2 i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa [hi] using h i
      · simpa [hi] using h i
  have hfin := Auxiliary1292.raw_lt (L := L) (β := β) (g := ContactGraph.cycle k) (r := ⟨0, hk⟩) hβ
    (by rfl) (fun i => ⟨i, Or.inl rfl⟩) (.inl ⟨k, rfl⟩) mk
  unfold Auxiliary1292.raw at hfin
  rw [hlaw] at hfin
  have hsm : Auxiliary1290.smallTest L β mk (8 * γ / 9 * Real.log j / Real.log (flowLambda L β)) =
      fun _ A _ _ => if cutoffWeight L β (ContactGraph.cycle k)
        (8 * γ / 9 * Real.log j / Real.log (flowLambda L β)) A = 0 then 1 else 0 := by
    funext η A ℓ v
    exact (Auxiliary457.small_eq L β _ A).symm
  have h := Auxiliary1290.estimate (L := L) (β := β) (k := k) (r := ⟨0, hk⟩) (a := mk)
    (γ := γ * Real.log j / Real.log (flowLambda L β))
    (α := 8 * γ / 9 * Real.log j / Real.log (flowLambda L β))
    (E := (C₁ + C₂ + ((2 * k : ℕ) : ℝ) * C₃) * j ^ min ca (γ / 9)) hβ rfl hl
    (by rw [thr hj hl hl1, thr hj hl hl1]; exact h4) (Auxiliary1290.finite_of_input _ mk hfin)
    (by positivity) ?_ ?_ ?_
  · rw [mul_assoc]
    exact h.2
  · rw [hsm]
    exact hs.trans (hlift C₁ ca hC₁ (by linarith) (min_le_left _ _))
  · intro jp hjp
    rw [thr hj hl hl1]
    exact (hn jp hjp).trans (hlift C₂ (γ / 4) hC₂ (by linarith)
      ((min_le_right _ _).trans (by linarith)))
  · intro jp hjp
    rw [thr hj hl hl1]
    obtain ⟨s, f, hsf⟩ := hf jp hjp
    exact (Auxiliary2984.AlternatingCycleAllEvenDeletionBound.far_bound (k := k) hj hj1.le hC₃ hγ'
      hsf).trans (hlift _ (γ / 9) hF (by linarith) (min_le_right _ _))

end Auxiliary2841

end Z6
