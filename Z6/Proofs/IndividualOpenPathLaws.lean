module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.MarkedRowCrudeSquareBound

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

-- For shape tests, each tuple summand is a constant on the event that its clusters occur.
private theorem aux23_genuine_path_cutoff_split (L n : ℕ) (β : ℝ≥0)
    (a : Fin (n + 1) → ℕ) (γ : ℝ) :
    let g := ContactGraph.path n false
    let root : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let raw := fun F : LabelledTest g a => exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F
    let small : LabelledTest g a := fun _ A _ _ =>
      if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0
    let cut := withCutoff L β g a γ (fun _ _ _ _ => 1)
    raw (fun _ _ _ _ => 1) < ⊤ →
      exposureG L β g root a (fun _ _ _ _ => 1) =
        exposureG L β g root a cut + exposureG L β g root a small := by
  classical
  intro g root raw small cut hfinite
  let summand (F : LabelledTest g a) (ω : Option (Fin g.n) → Bond → Bool)
      (A : Fin g.n → Finset (Fin 6 → ℤ)) :=
    if ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A) ∧
        (0 : Fin 6 → ℤ) ∈ A root then
      labelledWeight L g a F (fun _ => ω none) A / ((A root).card : ℝ≥0∞)
    else 0
  have hclusters (B : Set (Fin 6 → ℤ)) :
      MeasurableSet {ω : Bond → Bool | B ∈ clusters ω} := by
    change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = B}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
  have hmeas (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Measurable (fun ω => summand cut ω A) := by
    apply Measurable.ite
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact ((MeasurableSet.iInter fun i =>
        (hclusters (A i)).preimage (measurable_pi_apply none)).inter
        (MeasurableSet.const _)).inter (MeasurableSet.const _)
    · change Measurable (fun _ : Option (Fin g.n) → Bond → Bool =>
        labelledWeight L g a cut (fun _ _ => false) A / ((A root).card : ℝ≥0∞))
      exact measurable_const
    · exact measurable_const
  have hsplit (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      summand (fun _ _ _ _ => 1) ω A = summand cut ω A + summand small ω A := by
    unfold summand
    split_ifs with h
    · by_cases hbad : ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
      · let i := hbad.choose
        have hi : normalizedVolume L β (A i) < flowLambda L β ^ γ := hbad.choose_spec
        have hcut : cutoffWeight L β g γ A = 0 := by
          unfold cutoffWeight
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [not_le.mpr hi]
        simp [cut, small, withCutoff, hcut, hbad, labelledWeight]
      · have hcut : cutoffWeight L β g γ A = 1 := by
          unfold cutoffWeight
          apply Finset.prod_eq_one
          intro i _
          simp [le_of_not_gt (fun hi => hbad ⟨i, hi⟩)]
        simp [cut, small, withCutoff, hcut, hbad, labelledWeight]
    · simp
  let μ := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  have hadd :
      (∫⁻ ω, ∑' A, summand (fun _ _ _ _ => 1) ω A ∂μ) =
        (∫⁻ ω, ∑' A, summand cut ω A ∂μ) + (∫⁻ ω, ∑' A, summand small ω A ∂μ) := by
    simp_rw [hsplit, tsum_add]
    exact lintegral_add_left (Measurable.tsum hmeas) _
  have hraw (F : LabelledTest g a) : raw F = ∫⁻ ω, ∑' A, summand F ω A ∂μ := by
    dsimp only [raw]
    unfold exposureSum
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    dsimp only [summand]
    split_ifs <;> rfl
  rw [hraw] at hfinite
  have hparts := ENNReal.add_lt_top.mp (hadd ▸ hfinite)
  change (raw (fun _ _ _ _ => 1)).toReal / exposureUnit L β g a =
    (raw cut).toReal / exposureUnit L β g a + (raw small).toReal / exposureUnit L β g a
  rw [hraw _, hraw cut, hraw small, hadd, ENNReal.toReal_add hparts.1.ne hparts.2.ne, add_div]

end Z6

end
