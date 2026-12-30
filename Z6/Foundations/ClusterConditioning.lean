module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import PercLib.Percolation.Bond.ClusterLaw

/-!
# Conditioning on a finite cluster

The fixed-cluster exterior law follows from the corresponding product-bond law in PercLib,
transported through the Z6 bridge.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem closeAt_toBondConfig_eq_of_agree (A : Finset (Fin 6 → ℤ))
    (ω ω' : PercLib.Percolation.Bond.Config (Fin 6 → ℤ))
    (h : ∀ a ∉ A, ∀ b ∉ A, (s(a, b) ∈ ω ↔ s(a, b) ∈ ω')) :
    closeAt A (Bridge.toBondConfig ω) = closeAt A (Bridge.toBondConfig ω') := by
  classical
  funext e
  by_cases ht : ∃ a ∈ A, a ∈ e.1
  · simp only [closeAt, ht, ite_true]
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∉ A := by
        intro ha
        apply ht
        exact ⟨a, ha, Sym2.mem_mk_left a b⟩
      have hb : b ∉ A := by
        intro hb
        apply ht
        exact ⟨b, hb, Sym2.mem_mk_right a b⟩
      simp only [closeAt, ht, ite_false]
      apply Bool.eq_iff_iff.mpr
      simpa only [Bridge.toBondConfig_apply] using h a ha b hb

/-- **Conditioning on a cluster.** For a finite set `A` and a site `x`, the event `K_x = A` is
independent of the configuration off `A` (every bond touching `A` closed, `closeAt A`): for every
measurable set `E` of configurations, `P(K_x = A, closeAt A ω ∈ E) = P(K_x = A) P(closeAt A ω ∈
E)`. -/
theorem cluster_conditioning_indep (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) {E : Set (Bond → Bool)} (hE : MeasurableSet E) :
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E) := by
  classical
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β
  let B : Set (PercLib.Percolation.Bond.Config (Fin 6 → ℤ)) :=
    Bridge.toBondConfig ⁻¹' (closeAt A ⁻¹' E)
  have hB : MeasurableSet B := (hE.preimage (measurable_closeAt A)).preimage
    Bridge.measurable_toBondConfig
  have hdet : ∀ ω ω', (∀ a ∉ A, ∀ b ∉ A, (s(a, b) ∈ ω ↔ s(a, b) ∈ ω')) →
      (ω ∈ B ↔ ω' ∈ B) := by
    intro ω ω' h
    change closeAt A (Bridge.toBondConfig ω) ∈ E ↔
      closeAt A (Bridge.toBondConfig ω') ∈ E
    rw [closeAt_toBondConfig_eq_of_agree A ω ω' h]
  by_cases hx : x ∈ A
  · have h := PercLib.Percolation.Bond.law_cluster_eq_inter q x A hx hB hdet
    have hcluster : MeasurableSet {ω : Bond → Bool | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
      simpa only [Set.preimage_ofPred_eq, Bridge.cluster_eq_ofBondConfig] using
        (PercLib.Percolation.Bond.measurableSet_cluster_eq_finset x A hx).preimage
          Bridge.measurable_ofBondConfig
    have hpre : Bridge.toBondConfig ⁻¹'
        {ω : Bond → Bool | cluster ω x = (A : Set (Fin 6 → ℤ))} =
        {ω : PercLib.Percolation.Bond.Config (Fin 6 → ℤ) |
          PercLib.Percolation.Bond.cluster ω x = A} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bridge.cluster_toBondConfig]
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
      (hcluster.inter (hE.preimage (measurable_closeAt A))),
      Measure.map_apply Bridge.measurable_toBondConfig hcluster,
      Measure.map_apply Bridge.measurable_toBondConfig
        (hE.preimage (measurable_closeAt A))]
    change PercLib.Percolation.Bond.law q
        (Bridge.toBondConfig ⁻¹' ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩
          closeAt A ⁻¹' E)) =
      PercLib.Percolation.Bond.law q
          (Bridge.toBondConfig ⁻¹' {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}) *
        PercLib.Percolation.Bond.law q B
    rw [Set.preimage_inter, hpre]
    exact h
  · have hempty : {ω : Bond → Bool | cluster ω x = (A : Set (Fin 6 → ℤ))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hself := mem_cluster_self ω x
      rw [heq] at hself
      exact hx hself
    simp only [hempty, Set.empty_inter, measure_empty, zero_mul]

end Z6

end
