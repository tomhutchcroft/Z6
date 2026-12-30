module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.ConditionalAlternatingExposureChainAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import PercLib.Probability.DeterminedIndependence

/-!
# Conditioning on the root cell

Distinct cells of one configuration in a domain `D` factor into the root cell in `D` and the
remaining cells, distinct in `D` minus the root shape, which are independent of the root cell
(domain Markov property). With the root cell fixed, the root weight `1/|A_root|` is constant, and
the remaining cells are compared with independent cells by the sequential comparison in the
smaller domain, enlarged back to `D` afterwards.
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6
namespace Auxiliary2410.Root

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev FS := Finset Site × Finset Bond

/-- Domain Markov property: an event determined by the bonds touching `U` is independent of the
configuration off `U`. -/
theorem indep_touching (L : ℕ) (β : ℝ≥0) (U : Finset Site) (E : Set Config)
    (hE : MeasurableSet E)
    (hdet : ∀ ω ω' : Config, (∀ e : Bond, (∃ z ∈ U, z ∈ e.1) → ω e = ω' e) → ω ∈ E → ω' ∈ E)
    (X : Set Config) (hX : MeasurableSet X) :
    percolationMeasure L β (E ∩ closeAt U ⁻¹' X) =
      percolationMeasure L β E * percolationMeasure L β (closeAt U ⁻¹' X) := by
  let S : Set (Sym2 Site) := {e | ∃ z ∈ U, z ∈ e}
  have agree {T : Set (Sym2 Site)} {ω ω' : Set (Sym2 Site)} (h : ω ∩ T = ω' ∩ T)
      (e : Bond) (he : e.1 ∈ T) : Bridge.toBondConfig ω e = Bridge.toBondConfig ω' e := by
    apply Bool.eq_iff_iff.mpr
    rw [Bridge.toBondConfig_apply, Bridge.toBondConfig_apply]
    simpa only [Set.mem_inter_iff, he, and_true] using
      (show e.1 ∈ ω ∩ T ↔ e.1 ∈ ω' ∩ T by rw [h])
  have det (ω ω' : Set (Sym2 Site)) (h : ω ∩ S = ω' ∩ S) :
      Bridge.toBondConfig ω ∈ E → Bridge.toBondConfig ω' ∈ E :=
    hdet _ _ fun e he => agree h e he
  have hm := hX.preimage (measurable_closeAt U)
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
    (hE.inter hm), Measure.map_apply Bridge.measurable_toBondConfig hE,
    Measure.map_apply Bridge.measurable_toBondConfig hm, Set.preimage_inter]
  apply PercLib.Probability.prodBernoulli_inter_of_determined _ (disjoint_compl_right (a := S))
    (hE.preimage Bridge.measurable_toBondConfig) (hm.preimage Bridge.measurable_toBondConfig)
  · exact fun ω ω' h => ⟨det ω ω' h, det ω' ω h.symm⟩
  · intro ω ω' h
    change closeAt U (Bridge.toBondConfig ω) ∈ X ↔ closeAt U (Bridge.toBondConfig ω') ∈ X
    have he : closeAt U (Bridge.toBondConfig ω) = closeAt U (Bridge.toBondConfig ω') := by
      funext e
      unfold closeAt
      split_ifs with hs
      · rfl
      · exact agree h e hs
    rw [he]

theorem cut_diff (D : Set Site) (A : Finset Site) (ω : Config) :
    Auxiliary164.Ex.cut (D \ (A : Set Site)) ω = closeAt A (Auxiliary164.Ex.cut D ω) := by
  funext e
  unfold Auxiliary164.Ex.cut closeAt
  by_cases h : ∃ a ∈ A, a ∈ e.1
  · obtain ⟨a, ha, hae⟩ := h
    rw [ite_eq_right_iff.mpr (fun h' => absurd ha ((h' a hae).2)), ite_eq_left ⟨a, ha, hae⟩]
  · rw [ite_eq_right h]
    congr 1
    exact propext ⟨fun h' x hx => (h' x hx).1, fun h' x hx => ⟨h' x hx, fun hxA => h ⟨x, hxA, hx⟩⟩⟩

theorem cut_diff_closeAt (D : Set Site) (A : Finset Site) (ω : Config) :
    Auxiliary164.Ex.cut (D \ (A : Set Site)) (closeAt A ω) = Auxiliary164.Ex.cut (D \ (A : Set Site)) ω := by
  funext e
  unfold Auxiliary164.Ex.cut closeAt
  by_cases h : ∀ x ∈ e.1, x ∈ D \ (A : Set Site)
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right fun ⟨a, ha, hae⟩ => (h a hae).2 ha]
  · rw [ite_eq_right h, ite_eq_right h]

theorem pick_mem' {ω : Config} {A : Finset Site}
    (h : cluster ω (Auxiliary164.Ex.pick A) = (A : Set Site)) : Auxiliary164.Ex.pick A ∈ A := by
  have := mem_cluster_self ω (Auxiliary164.Ex.pick A)
  rw [h] at this
  exact this

theorem records_closeAt {U A : Finset Site} (h : Disjoint A U) (B : Finset Bond) (ω : Config) :
    Auxiliary164.Ex.records A B (closeAt U ω) ↔ Auxiliary164.Ex.records A B ω := by
  unfold Auxiliary164.Ex.records
  refine forall_congr' fun e => iff_congr Iff.rfl (and_congr_right fun he => ?_)
  unfold closeAt
  rw [ite_eq_right fun ⟨z, hz, hze⟩ => Finset.disjoint_left.mp h (he z hze) hz]

/-- A cluster other than the cluster `A` avoids `A`. -/
theorem avoid {τ : Config} {A : Finset Site} (hA : cluster τ (Auxiliary164.Ex.pick A) = (A : Set Site))
    {x : Site} (hx : x ∉ A) : ∀ v ∈ cluster τ x, v ∉ A := by
  intro v hv hvA
  have h1 : cluster τ v = cluster τ x := cluster_eq_of_mem hv
  have h2 : cluster τ v = (A : Set Site) := by
    rw [← hA]; exact cluster_eq_of_mem (by rw [hA]; exact hvA)
  apply hx
  have : x ∈ cluster τ v := by rw [h1]; exact mem_cluster_self τ x
  rw [h2] at this
  exact this

theorem cell_split {ι : Type} [DecidableEq ι] (D : Set Site) (ρ : ι) (S : ι → FS) :
    Seq.distinctCellsI D S = Auxiliary164.Ex.cell D (S ρ).1 (S ρ).2 ∩
      Seq.distinctCellsI (D \ ((S ρ).1 : Set Site)) (fun i : {i // i ≠ ρ} => S i) := by
  ext ω
  set A := (S ρ).1
  set τ := Auxiliary164.Ex.cut D ω
  have hcd : Auxiliary164.Ex.cut (D \ (A : Set Site)) ω = closeAt A τ := cut_diff D A ω
  simp only [Seq.distinctCellsI, Set.mem_inter_iff, Set.mem_ofPred_eq, Auxiliary164.Ex.cell]
  simp only [hcd]
  constructor
  · rintro ⟨hinj, hc⟩
    refine ⟨hc ρ, fun i j h => Subtype.ext (hinj h), fun i => ?_⟩
    obtain ⟨hpD, hcl, hrec⟩ := hc i
    have hpm := pick_mem' hcl
    have hdis : Disjoint (S i).1 A := by
      rw [Finset.disjoint_left]
      intro z hz hzA
      have h1 : cluster τ z = (S i).1 := by
        rw [← hcl]; exact cluster_eq_of_mem (by rw [hcl]; exact hz)
      have h2 : cluster τ z = A := by
        rw [← (hc ρ).2.1]; exact cluster_eq_of_mem (by rw [(hc ρ).2.1]; exact hzA)
      exact i.2 (hinj (Finset.coe_injective (h1.symm.trans h2)))
    have hpA : Auxiliary164.Ex.pick (S i).1 ∉ A := Finset.disjoint_left.mp hdis hpm
    refine ⟨⟨hpD, hpA⟩, ?_, (records_closeAt hdis _ τ).mpr hrec⟩
    rw [Auxiliary270.closeAt_preserves_cluster _ _ _ (avoid (hc ρ).2.1 hpA)]
    exact hcl
  · rintro ⟨hr, hinj, hc⟩
    have hoff : ∀ i : {i // i ≠ ρ}, cluster τ (Auxiliary164.Ex.pick (S i).1) = (S i).1 ∧
        Disjoint (S i).1 A ∧ Auxiliary164.Ex.records (S i).1 (S i).2 τ ∧ Auxiliary164.Ex.pick (S i).1 ∈ D := by
      intro i
      obtain ⟨⟨hpD, hpA⟩, hcl, hrec⟩ := hc i
      have hav := avoid hr.2.1 hpA
      have hcl' : cluster τ (Auxiliary164.Ex.pick (S i).1) = (S i).1 := by
        rw [← Auxiliary270.closeAt_preserves_cluster _ _ _ hav]; exact hcl
      have hdis : Disjoint (S i).1 A := by
        rw [Finset.disjoint_left]
        intro z hz hzA
        have hz' : z ∈ cluster τ (Auxiliary164.Ex.pick (S i).1) := by rw [hcl']; exact hz
        exact hav z hz' hzA
      exact ⟨hcl', hdis, (records_closeAt hdis _ τ).mp hrec, hpD⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hi : i = ρ <;> by_cases hj : j = ρ
      · exact hi.trans hj.symm
      · exfalso
        have h := hoff ⟨j, hj⟩
        have hp := pick_mem' h.1
        have hij' : (S i).1 = (S j).1 := hij
        rw [hi] at hij'
        exact Finset.disjoint_left.mp h.2.1 hp (hij' ▸ hp)
      · exfalso
        have h := hoff ⟨i, hi⟩
        have hp := pick_mem' h.1
        have hij' : (S i).1 = (S j).1 := hij
        rw [hj] at hij'
        exact Finset.disjoint_left.mp h.2.1 hp (hij'.symm ▸ hp)
      · exact congrArg Subtype.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hij)
    · by_cases hi : i = ρ
      · subst hi; exact hr
      · have h := hoff ⟨i, hi⟩
        exact ⟨h.2.2.2, h.1, h.2.2.1⟩

/-- The root cell is independent of the other cells in the domain off the root shape. -/
theorem cell_split_measure (L : ℕ) (β : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Set Site) (ρ : ι) (S : ι → FS) :
    percolationMeasure L β (Seq.distinctCellsI D S) =
      percolationMeasure L β (Auxiliary164.Ex.cell D (S ρ).1 (S ρ).2) *
        percolationMeasure L β
          (Seq.distinctCellsI (D \ ((S ρ).1 : Set Site)) (fun i : {i // i ≠ ρ} => S i)) := by
  set A := (S ρ).1
  set X := Seq.distinctCellsI (D \ (A : Set Site)) (fun i : {i // i ≠ ρ} => S i)
  have hX : X = closeAt A ⁻¹' X := by
    ext ω
    simp only [X, Seq.distinctCellsI, Set.mem_preimage, Set.mem_ofPred_eq, Auxiliary164.Ex.cell,
      cut_diff_closeAt]
  have hXm : MeasurableSet X := by
    simp only [X, Seq.distinctCellsI, Set.ofPred_and]
    refine (MeasurableSet.const _).inter ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => Auxiliary164.Ex.meas_cell _ _ _
  rw [cell_split D ρ S]
  change percolationMeasure L β (Auxiliary164.Ex.cell D A (S ρ).2 ∩ X) = _
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  refine indep_touching L β A _ (Auxiliary164.Ex.meas_cell _ _ _) ?_ X hXm
  intro ω ω' hag h
  rw [Auxiliary164.Ex.mem_cell] at h ⊢
  obtain ⟨⟨hpD, hc⟩, hr⟩ := h
  have hp : Auxiliary164.Ex.pick A ∈ A := pick_mem' hc
  have hagc : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) →
      Auxiliary164.Ex.cut D ω e = Auxiliary164.Ex.cut D ω' e := by
    intro e he
    unfold Auxiliary164.Ex.cut
    rw [hag e he]
  refine ⟨⟨hpD, (Auxiliary59.cluster_eq_of_agree_touching A _ hp _ _ hagc).mp hc⟩, fun e => ?_⟩
  rw [hr e]
  refine and_congr_right fun hin => ?_
  obtain ⟨z, hz⟩ : ∃ z, z ∈ e.1 := ⟨e.1.out.1, Sym2.out_fst_mem e.1⟩
  rw [hagc e ⟨z, hin z hz, hz⟩]

/-- The sequential comparison with the root cell held fixed. -/
theorem compare_rooted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : Set Site) (ρ : ι) (r : ι → Site)
    (w : (ι → FS) → ℝ≥0∞) (hw : ∀ S S', S ρ = S' ρ → S ≤ S' → w S ≤ w S')
    (hr : ∀ S, w S ≠ 0 → ∀ i, i ≠ ρ → r i ∈ (S i).1) :
    (∑' S, percolationMeasure L β (Seq.distinctCellsI D S) * w S) ≤
      ∑' S, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell D (S i).1 (S i).2)) * w S := by
  let e := Equiv.piSplitAt ρ (fun _ : ι => FS)
  have he1 : ∀ x S', e.symm (x, S') ρ = x := fun x S' => by simp [e]
  have he2 : ∀ x S' (j : {j // j ≠ ρ}), e.symm (x, S') j = S' j := fun x S' j => by
    simp [e, j.2]
  have key : ∀ F : FS × ({j // j ≠ ρ} → FS) → ℝ≥0∞, ∑' c, F c = ∑' x, ∑' S', F (x, S') :=
    fun F => tsum_prod (f := fun x S' => F (x, S'))
  rw [← e.symm.tsum_eq, ← e.symm.tsum_eq, key, key]
  refine tsum_le_tsum fun x => ?_
  simp_rw [cell_split_measure L β D ρ, he1, Fintype.prod_eq_mul_prod_subtype_ne _ ρ, he1]
  simp_rw [he2]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  refine Seq.compare_marked (ι := {j // j ≠ ρ}) hβ (D \ (x.1 : Set Site)) (fun _ => D)
    (fun _ => Set.sdiff_subset) (fun j => r j) (fun S' => w (e.symm (x, S'))) ?_ ?_
  · intro S S' h
    refine hw _ _ (by rw [he1, he1]) fun i => ?_
    by_cases hi : i = ρ
    · subst hi; rw [he1, he1]
    · have := h ⟨i, hi⟩
      rw [← he2 x S ⟨i, hi⟩, ← he2 x S' ⟨i, hi⟩] at this
      exact this
  · intro S' hS' j
    have := hr _ hS' j j.2
    rwa [he2] at this

end Auxiliary2410.Root
end Z6
