module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Foundations.TreeGraphBounds
import Z6.External.BK
import all Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.TwoPointDerivPivotalAux

import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.LastVisitPairDeletionBoundAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux2
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Foundations.Brackets
import Z6.Bridge.Critical

/-!
# The first-merger loss

entry:first-loss
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Kernel := Site → ℝ≥0∞

noncomputable section

namespace Auxiliary970

open Auxiliary523 (conv_eq conv_assoc tsum_conv)

private theorem kernel_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let J : Kernel := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ τ2
    ∀ z, K z < ⊤ ∧ (τ2 ⋆ᵣ₊ (fun w => τ w * K w)) z < ⊤ := by
  intro J τ τ2 K z
  have hJ : ∑' w, J w ≠ ⊤ := by
    dsimp only [J]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L)]
    exact ENNReal.ofReal_ne_top
  have hτ : ∑' w, τ w ≠ ⊤ := by
    dsimp only [τ]
    rw [tsum_twoPoint]
    exact (susceptibility_lt_top hβ).ne
  have hτ2 : ∑' w, τ2 w ≠ ⊤ := by
    dsimp only [τ2]
    rw [tsum_conv]
    exact ENNReal.mul_ne_top hτ hτ
  have hK : ∑' w, K w ≠ ⊤ := by
    dsimp only [K]
    rw [tsum_conv]
    exact ENNReal.mul_ne_top hJ hτ2
  have hprod : (∑' w, τ w * K w) ≠ ⊤ :=
    ne_top_of_le_ne_top hK (tsum_le_tsum fun w =>
      mul_le_of_le_one_left' (twoPoint_le_one L β w))
  refine ⟨(ne_top_of_le_ne_top hK (le_tsum _ z)).lt_top, ?_⟩
  apply (ne_top_of_le_ne_top _ (le_tsum (fun x => (τ2 ⋆ᵣ₊ (fun w => τ w * K w)) x) z)).lt_top
  rw [tsum_conv]
  exact ENNReal.mul_ne_top hτ2 hprod

/-- Write the kernel using the two endpoints of the joining bond. -/
private theorem contact_sum (J τ : Kernel) (x z : Site) :
    (∑' u : Site, ∑' v : Site, J (v - u) * (τ (u - x) * τ (z - v))) =
      (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) (z - x) := by
  calc
    _ = ∑' a : Site, ∑' d : Site, J d * (τ a * τ (z - x - d - a)) := by
      rw [← (Equiv.addRight x).tsum_eq]
      refine tsum_congr fun a => ?_
      rw [← (Equiv.addLeft (a + x)).tsum_eq]
      refine tsum_congr fun d => ?_
      simp only [Equiv.coe_addRight, Equiv.coe_addLeft, add_sub_cancel_left, add_sub_cancel_right]
      congr 2
      abel
    _ = _ := by
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, conv_eq]

private theorem exterior_le_add (L : ℕ) (β : ℝ≥0) (A : Finset Site) (v z : Site) :
    twoPoint L β (z - v) ≤ twoPointOff L β A v z +
      ∑ w ∈ A, twoPoint L β (w - v) * twoPoint L β (z - w) := by
  have he : closeAt ∅ = id := by ext ω e; simp [closeAt]
  have h : twoPointOff L β ∅ v z = twoPoint L β (z - v) := by
    rw [twoPointOff]
    simp only [clusterOff_of_notMem (Finset.notMem_empty v), he, id_eq]
    exact Auxiliary13.percolationMeasure_mem_cluster L β v z
  simpa only [h, Finset.empty_union] using
    Auxiliary474.single_lost_le L β ∅ A v (Finset.notMem_empty _) z

private theorem attach_eq (L : ℕ) (β : ℝ≥0) (A : Finset Site) (z : Site) :
    attachMeasure L β A z =
      ∑ u ∈ A, ∑' v : Site, ENNReal.ofReal (interaction L (v - u)) *
        twoPointOff L β A v z := by
  unfold attachMeasure
  change (∑' x : ↥((A : Set Site)ᶜ),
    (fun v => ENNReal.ofReal (attachWeight L A v) * twoPointOff L β A v z) x) = _
  rw [tsum_subtype ((A : Set Site)ᶜ)
    (fun v => ENNReal.ofReal (attachWeight L A v) * twoPointOff L β A v z)]
  have he (v : Site) :
      ((A : Set Site)ᶜ).indicator
        (fun x => ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x z) v =
      ENNReal.ofReal (attachWeight L A v) * twoPointOff L β A v z := by
    by_cases hv : v ∈ A
    · simp [hv, twoPointOff, clusterOff_of_mem hv]
    · simp [hv]
  rw [show ((A : Set Site)ᶜ).indicator
    (fun x => ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x z) =
    (fun v => ENNReal.ofReal (attachWeight L A v) * twoPointOff L β A v z) from funext he]
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
  apply Summable.tsum_finsetSum
  exact fun _ _ => CompleteLattice.summable

private theorem two_marks_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u w : Site) :
    (∑' A : Finset Site, if u ∈ A ∧ w ∈ A then Auxiliary825.rootProb L β A else 0) =
      percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0} := by
  classical
  let E : Set (Bond → Bool) := {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0}
  have hm : MeasurableSet E := (measurableSet_mem_cluster u).inter (measurableSet_mem_cluster w)
  rw [← lintegral_indicator_one hm]
  simp only [Set.indicator_apply, E, Set.mem_ofPred_eq, Pi.one_apply]
  rw [lintegral_comp_cluster_eq_tsum hβ (fun K => if u ∈ K ∧ w ∈ K then 1 else 0)]
  exact tsum_congr fun A => by
    simp only [Finset.mem_coe, Auxiliary825.rootProb]
    split_ifs <;> simp

private theorem average_two_marks {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Site → Site → ℝ≥0∞) :
    (∑' A : Finset Site, Auxiliary825.rootProb L β A * ∑ u ∈ A, ∑ w ∈ A, F u w) =
      ∑' u : Site, ∑' w : Site,
        percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0} * F u w := by
  classical
  calc
    _ = ∑' A : Finset Site, ∑' u : Site, ∑' w : Site,
        (if u ∈ A ∧ w ∈ A then Auxiliary825.rootProb L β A else 0) * F u w := by
      refine tsum_congr fun A => ?_
      rw [← Auxiliary227.tsum_ite_mem_finset A (fun u => ∑ w ∈ A, F u w), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u => ?_
      rw [← Auxiliary227.tsum_ite_mem_finset A (F u)]
      split_ifs with hu
      · rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => by by_cases hw : w ∈ A <;> simp [hu, hw]
      · simp [hu]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun u => ?_
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_right, two_marks_sum hβ]

private theorem tree_at_origin (L : ℕ) (β : ℝ≥0) (u w : Site) :
    percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0} ≤
      ∑' a : Site, twoPoint L β a * twoPoint L β (u - a) * twoPoint L β (w - a) := by
  have he : closeAt ∅ = id := by ext ω e; simp [closeAt]
  have ht := (tree_graph_bounds L β ∅).2.1 0 u w
  simp only [he, id_eq] at ht
  refine ht.trans_eq ?_
  simp only [sub_zero]
  exact tsum_congr fun a => by
    rw [Auxiliary13.twoPoint_sub_comm L β a u, Auxiliary13.twoPoint_sub_comm L β a w]

private theorem deletion_diagram (L : ℕ) (β : ℝ≥0) (z : Site) :
    let J : Kernel := fun a => ENNReal.ofReal (interaction L a)
    let τ := twoPoint L β
    (∑' u : Site, ∑' w : Site,
      percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0} *
        (∑' v : Site, J (v - u) * (τ (w - v) * τ (z - w)))) ≤
      ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (fun a => τ a * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) a)) z := by
  intro J τ
  let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
  let F (u w : Site) := ∑' v : Site, J (v - u) * (τ (w - v) * τ (z - w))
  let T (a u w : Site) := τ a * τ (u - a) * τ (w - a)
  calc
    _ ≤ ∑' u : Site, ∑' w : Site, ∑' a : Site, T a u w * F u w := by
      refine tsum_le_tsum fun u => tsum_le_tsum fun w => ?_
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (tree_at_origin L β u w) _
    _ = ∑' a : Site, ∑' w : Site, ∑' u : Site, T a u w * F u w := by
      rw [tsum_comm (f := fun u w => ∑' a : Site, T a u w * F u w),
        tsum_comm (f := fun a w => ∑' u : Site, T a u w * F u w)]
      exact tsum_congr fun w => tsum_comm
    _ = ∑' a : Site, ∑' w : Site, τ a * τ (z - w) * (τ (w - a) * K (w - a)) := by
      refine tsum_congr fun a => tsum_congr fun w => ?_
      dsimp only [K]
      rw [← contact_sum J τ a w]
      simp only [F, T, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun u => tsum_congr fun v => by ac_rfl
    _ = ∑' a : Site, ∑' d : Site, τ a * τ (z - (d + a)) * (τ d * K d) := by
      refine tsum_congr fun a => ?_
      rw [← (Equiv.addRight a).tsum_eq]
      simp
    _ = _ := by
      change _ = ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (fun d => τ d * K d)) z
      rw [DiscreteConvolution.addRingConvolution_comm (τ ⋆ᵣ₊ τ), conv_eq, tsum_comm]
      refine tsum_congr fun d => ?_
      rw [conv_eq, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [show z - (d + a) = z - d - a by abel]
      ac_rfl

private theorem merger_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    let J : Kernel := fun a => ENNReal.ofReal (interaction L a)
    let τ := twoPoint L β
    let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
    let D := ∑' A, Auxiliary825.rootProb L β A * attachMeasure L β A z
    D ≤ K z ∧ K z ≤ D + ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (fun a => τ a * K a)) z := by
  classical
  intro J τ K D
  let F (u v : Site) := J (v - u) * τ (z - v)
  let E (u w : Site) := ∑' v : Site, J (v - u) * (τ (w - v) * τ (z - w))
  have hK : (∑' A : Finset Site, Auxiliary825.rootProb L β A * ∑ u ∈ A, ∑' v, F u v) = K z := by
    simp_rw [← Auxiliary227.tsum_ite_mem_finset, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine Eq.trans (tsum_congr fun u => ?_) (by simpa [K, sub_zero] using contact_sum J τ 0 z)
    have he (A : Finset Site) :
        Auxiliary825.rootProb L β A * (if u ∈ A then ∑' v, F u v else 0) =
        (if u ∈ A then Auxiliary825.rootProb L β A else 0) * ∑' v, F u v := by
      split_ifs <;> simp
    simp_rw [he, ENNReal.tsum_mul_right, Auxiliary825.rootProb_mem_sum hβ, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun v => by dsimp only [F, τ]; ac_rfl
  have hsplit (A : Finset Site) :
      (∑ u ∈ A, ∑' v, F u v) ≤ attachMeasure L β A z + ∑ u ∈ A, ∑ w ∈ A, E u w := by
    rw [attach_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [E, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
    refine tsum_le_tsum fun v => ?_
    change J (v - u) * τ (z - v) ≤
      J (v - u) * twoPointOff L β A v z +
        ∑ w ∈ A, J (v - u) * (τ (w - v) * τ (z - w))
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_right (exterior_le_add L β A v z) _
  constructor
  · rw [← hK]
    refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
    rw [attach_eq]
    refine Finset.sum_le_sum fun u _ => tsum_le_tsum fun v => mul_le_mul_right ?_ _
    exact Auxiliary227.twoPointOff_le_twoPoint L β A v z
  · rw [← hK]
    calc
      _ ≤ ∑' A : Finset Site, Auxiliary825.rootProb L β A *
          (attachMeasure L β A z + ∑ u ∈ A, ∑ w ∈ A, E u w) :=
        tsum_le_tsum fun A => mul_le_mul_right (hsplit A) _
      _ = D + ∑' u : Site, ∑' w : Site,
          percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ w ∈ cluster ω 0} * E u w := by
        simp_rw [mul_add, tsum_add]
        rw [average_two_marks hβ]
      _ ≤ _ := add_le_add_right (deletion_diagram L β z) _

/-- The endpoints of a possible merger lie in the two distinct marked clusters. -/
private def crossing (u v z : Site) : Set (Bond → Bool) :=
  {ω | u ∈ cluster ω 0 ∧ z ∈ cluster ω v ∧ z ∉ cluster ω 0}

private theorem crossing_measurable (u v z : Site) : MeasurableSet (crossing u v z) :=
  (measurableSet_mem_cluster u).inter
    (((Bridge.measurable_cluster v) (measurableSet_mem z)).inter (measurableSet_mem_cluster z).compl)

private theorem exterior_iff {A : Finset Site} {ω : Bond → Bool} {v z : Site}
    (hA : cluster ω 0 = (A : Set Site)) :
    z ∈ clusterOff A ω v ↔ z ∈ cluster ω v ∧ z ∉ cluster ω 0 := by
  constructor
  · intro hz
    exact ⟨Auxiliary13.mem_cluster_of_closeAt hz.2,
      fun h => Auxiliary227.not_mem_of_mem_cluster_closeAt' hz.1 hz.2 (Finset.mem_coe.mp (hA ▸ h))⟩
  · rintro ⟨hz, hnot⟩
    have hout {x : Site} (hx : x ∈ cluster ω v) : x ∉ A := by
      intro hxA
      have hx0 : x ∈ cluster ω 0 := hA.symm ▸ (Finset.mem_coe.mpr hxA : x ∈ (A : Set Site))
      exact hnot ((cluster_eq_of_mem hx0).symm ▸ ((cluster_eq_of_mem hx) ▸ hz))
    obtain ⟨F, hopen, hend, hforce⟩ := Auxiliary817.connection_witness hz
    refine ⟨hout Relation.ReflTransGen.refl, hforce _ fun e he => ?_⟩
    have hmiss : ¬ ∃ y ∈ A, y ∈ e.1 :=
      fun ⟨y, hy, hye⟩ => hout (hend e he y hye) hy
    simp [closeAt, hmiss, hopen e he]

private theorem crossing_conditioned (L : ℕ) (β : ℝ≥0) (A : Finset Site) (u v z : Site) :
    percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ crossing u v z) =
      if u ∈ A then Auxiliary825.rootProb L β A * twoPointOff L β A v z else 0 := by
  classical
  by_cases hu : u ∈ A
  · rw [ite_eq_left hu]
    let E : Set (Bond → Bool) := {ω | v ∉ A ∧ z ∈ cluster ω v}
    have hm : MeasurableSet E :=
      (MeasurableSet.const (v ∉ A)).inter ((Bridge.measurable_cluster v) (measurableSet_mem z))
    have he : ({ω | cluster ω 0 = (A : Set Site)} ∩ crossing u v z) =
        {ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E := by
      ext ω
      refine and_congr_right fun hA => ?_
      have hu0 : u ∈ cluster ω 0 := hA.symm ▸ (Finset.mem_coe.mpr hu : u ∈ (A : Set Site))
      simp only [crossing, Set.mem_ofPred_eq, hu0, true_and, E, mem_preimage, ← exterior_iff hA, clusterOff]
    rw [he, cluster_conditioning_indep L β A 0 hm]
    rfl
  · have he : ({ω | cluster ω 0 = (A : Set Site)} ∩ crossing u v z) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨hA, hu0, _⟩ => ?_
      exact hu (Finset.mem_coe.mp (hA ▸ hu0))
    simp [hu, he]

private theorem crossing_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (u v z : Site) :
    percolationMeasure L β (crossing u v z) =
      ∑' A : Finset Site, if u ∈ A then Auxiliary825.rootProb L β A * twoPointOff L β A v z else 0 := by
  classical
  let E := crossing u v z
  have hm : MeasurableSet E := crossing_measurable u v z
  rw [← lintegral_indicator_one hm]
  rw [lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ (fun ω _ => E.indicator 1 ω))]
  rw [lintegral_tsum fun A : Finset Site => ((measurable_one.indicator hm).indicator
    (measurableSet_cluster_eq 0 A)).aemeasurable]
  refine tsum_congr fun A => ?_
  let C : Set (Bond → Bool) := {ω | cluster ω 0 = (A : Set Site)}
  have he : C.indicator (E.indicator (1 : (Bond → Bool) → ℝ≥0∞)) = (C ∩ E).indicator 1 := by
    funext ω
    by_cases hc : ω ∈ C <;> by_cases he : ω ∈ E <;> simp [hc, he]
  rw [he, lintegral_indicator_one ((measurableSet_cluster_eq 0 A).inter hm)]
  exact crossing_conditioned L β A u v z

private theorem crossing_rate {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∑' u : Site, ∑' v : Site, Auxiliary2965.rate L u v * percolationMeasure L β (crossing u v z)) =
      ∑' A, Auxiliary825.rootProb L β A * attachMeasure L β A z := by
  classical
  let H (u v : Site) (A : Finset Site) :=
    Auxiliary2965.rate L u v * (if u ∈ A then Auxiliary825.rootProb L β A * twoPointOff L β A v z else 0)
  calc
    _ = ∑' u : Site, ∑' v : Site, ∑' A : Finset Site, H u v A := by
      simp only [H, ENNReal.tsum_mul_left, crossing_sum hβ]
    _ = ∑' A : Finset Site, ∑' u : Site, ∑' v : Site, H u v A := by
      rw [tsum_comm (f := fun A u => ∑' v : Site, H u v A)]
      exact tsum_congr fun u => tsum_comm
    _ = _ := by
      refine tsum_congr fun A => ?_
      rw [attach_eq, ← Auxiliary227.tsum_ite_mem_finset A, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u => ?_
      by_cases hu : u ∈ A
      · simp only [hu, ite_true, ← ENNReal.tsum_mul_left, H]
        exact tsum_congr fun v => by unfold Auxiliary2965.rate; ac_rfl
      · simp [H, hu]

private theorem crossing_disjoint (u v z : Site) : Disjoint (crossing u v z) (crossing v u z) := by
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨hu, hz, hnot⟩ ⟨hv, -, -⟩
  exact hnot ((cluster_eq_of_mem hv).symm ▸ hz)

private theorem crossing_pivotal (u v z : Site) (h : ¬ (s(u, v)).IsDiag) :
    Auxiliary817.Pv z ⟨s(u, v), h⟩ = crossing u v z ∪ crossing v u z := by
  let e : Bond := ⟨s(u, v), h⟩
  have hin {a b : Site} (hab : ¬ (s(a, b)).IsDiag) (heq : e = ⟨s(a, b), hab⟩) :
      crossing a b z ⊆ Auxiliary817.Pv z e := by
    rintro ω ⟨ha, hz, hnot⟩
    have hne := Sym2.mk_isDiag_iff.not.mp hab
    have he : ω e = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have hb : b ∈ cluster ω 0 := ha.tail ⟨hne, heq ▸ he⟩
      exact hnot ((cluster_eq_of_mem hb).symm ▸ hz)
    refine ⟨⟨?_, ?_⟩, he⟩
    · change z ∈ cluster (Function.update ω e true) 0
      have hmono := Auxiliary817.le_update_true ω e
      have hb : b ∈ cluster (Function.update ω e true) 0 :=
        (cluster_mono hmono 0 ha).tail ⟨hne, by rw [← heq, Function.update_self]⟩
      exact hb.trans (cluster_mono hmono b hz)
    · change z ∉ cluster (Function.update ω e false) 0
      rwa [Auxiliary817.update_false_of_eq he]
  apply Subset.antisymm ?_ (union_subset (hin h rfl)
    (hin (by simpa only [Sym2.eq_swap] using h) (Subtype.ext Sym2.eq_swap)))
  rintro ω ⟨hp, he⟩
  change ω e = false at he
  have hnot : z ∉ cluster ω 0 := by
    have h0 := hp.2
    rwa [Auxiliary817.update_false_of_eq he] at h0
  obtain ⟨a, b, hab, heq, ha, hz⟩ := Auxiliary817.pivotal_witness he hp.1 hnot
  have hh : s(u, v) = s(a, b) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ha, hz, hnot⟩
  · exact Or.inr ⟨ha, hz, hnot⟩

private theorem oriented_bond_sum (F : Site × Site → ℝ≥0∞) {u v : Site} (h : u ≠ v) :
    (∑' p : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {s(u, v)}, F p) = F (u, v) + F (v, u) := by
  classical
  let a : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {s(u, v)} := ⟨(u, v), rfl⟩
  let b : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {s(u, v)} := ⟨(v, u), Sym2.eq_swap⟩
  have hab : a ≠ b := fun he => h (congrArg (fun p => p.val.1) he)
  have hm (p : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {s(u, v)}) : p ∈ ({a, b} : Finset _) := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    change s(x, y) = s(u, v) at hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [tsum_eq_sum (s := {a, b}) (fun p hp => (hp (hm p)).elim)]
  have han : a ∉ ({b} : Finset _) := by simpa only [Finset.mem_singleton] using hab
  rw [Finset.sum_insert han, Finset.sum_singleton]

private theorem closed_pivotal_rate {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∑' e : Bond, ENNReal.ofReal (bondRate L e) * percolationMeasure L β (Auxiliary817.Pv z e)) =
      ∑' A, Auxiliary825.rootProb L β A * attachMeasure L β A z := by
  classical
  let μ := percolationMeasure L β
  let F (p : Site × Site) := Auxiliary2965.rate L p.1 p.2 * μ (crossing p.1 p.2 z)
  let G (e : Sym2 Site) := if h : ¬ e.IsDiag then
    ENNReal.ofReal (bondRate L ⟨e, h⟩) * μ (Auxiliary817.Pv z ⟨e, h⟩) else 0
  calc
    _ = ∑' e : Bond, G e.1 := tsum_congr fun e => by simp [G, μ, e.2]
    _ = ∑' e : Sym2 Site, G e := by
      change (∑' e : ↥{e : Sym2 Site | ¬ e.IsDiag}, G e) = _
      rw [tsum_subtype {e : Sym2 Site | ¬ e.IsDiag} G]
      exact tsum_congr fun e => by
        by_cases h : e.IsDiag <;> simp [G, h]
    _ = ∑' e : Sym2 Site, ∑' p : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {e}, F p := by
      refine tsum_congr fun e => ?_
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u = v
        · subst v
          simp only [G, Sym2.mk_isDiag_iff, not_true_eq_false, dite_false]
          have hz (p : (fun p : Site × Site => s(p.1, p.2)) ⁻¹' {s(u, u)}) : F p = 0 := by
            have hp : s(p.val.1, p.val.2) = s(u, u) := p.2
            obtain ⟨hx, hy⟩ := (Sym2.eq_iff.mp hp).elim id id
            simp [F, hx, hy, interaction]
          simp [hz]
        · have h : ¬ (s(u, v)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
          rw [oriented_bond_sum F huv]
          simp only [G, dite_eq_left h, Auxiliary817.bondRate_mk, crossing_pivotal u v z h, F]
          have he : Auxiliary2965.rate L v u = Auxiliary2965.rate L u v := by
            change ENNReal.ofReal (interaction L (u - v)) = ENNReal.ofReal (interaction L (v - u))
            rw [← neg_sub v u, Bridge.interaction_neg]
          rw [he, measure_union (crossing_disjoint u v z) (crossing_measurable v u z), mul_add]
    _ = ∑' p : Site × Site, F p := tsum_fiberwise F (fun p => s(p.1, p.2))
    _ = _ := by
      rw [tsum_prod']
      exact crossing_rate hβ z

private theorem pivotal_derivative_value {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    Auxiliary817.gL L z β = (∑' A, Auxiliary825.rootProb L β A * attachMeasure L β A z).toReal := by
  rw [← closed_pivotal_rate hβ z, ENNReal.tsum_toReal_eq
    (fun e => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [Auxiliary817.gL, Real.toNNReal_coe, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Auxiliary817.bondRate_nonneg L _), measureReal_def]

/-- The probability of a connection lost at the box boundary is bounded by the
uniform root-radius tail from box truncation. -/
private theorem box_value_limit {L : ℕ} {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (z : Site) (N₀ : ℕ)
    (b : ℝ) (hb : b ≤ γ) :
    Tendsto (fun n : ℕ => Auxiliary817.fT L z (n + N₀) b) atTop
      (𝓝 ((twoPoint L b.toNNReal z).toReal)) := by
  let tail (R : ℕ) : Set (Bond → Bool) := {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|}
  let μ := percolationMeasure L b.toNNReal
  have htail : Tendsto (fun R : ℕ => ⨆ c : ℝ≥0, ⨆ (_ : c ≤ γ),
      percolationMeasure L c (tail R)) atTop (𝓝 0) := by
    simpa only [tail, pow_zero, lintegral_one, Measure.restrict_apply_univ] using
      (box_truncation L).2.2 γ hγ 0
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := (htail.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hsmall : μ.real (tail R) < ε := by
    have hbc : b.toNNReal ≤ γ := Real.toNNReal_le_iff_le_coe.mpr hb
    have ht : μ (tail R) < ENNReal.ofReal ε :=
      (le_iSup_of_le b.toNNReal (le_iSup (fun _ : b.toNNReal ≤ γ => μ (tail R)) hbc)).trans_lt hR
    have hreal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ht
    rwa [ENNReal.toReal_ofReal hε.le] at hreal
  refine ⟨R + L, fun n hn => ?_⟩
  let box : Set (Bond → Bool) := {ω | z ∈ cluster (Auxiliary817.tr (n + N₀) ω) 0}
  let full : Set (Bond → Bool) := {ω | z ∈ cluster ω 0}
  have hsub : box ⊆ full := fun ω hω => cluster_mono (Auxiliary817.tr_le _ ω) 0 hω
  have hcover : full ⊆ box ∪ tail R := by
    intro ω hω
    by_cases ht : ω ∈ tail R
    · exact Or.inr ht
    · left
      have hmargin : ∀ i : Fin 6, |(0 : Site) i| + R + L ≤ ((n + N₀ : ℕ) : ℤ) := by
        intro i
        simp only [Pi.zero_apply, abs_zero, zero_add]
        exact_mod_cast hn.trans (Nat.le_add_right n N₀)
      have hc : cluster (Auxiliary817.tr (n + N₀) ω) 0 = cluster ω 0 :=
        ((box_truncation L).1 (n + N₀) R 0 ω hmargin).2 (fun y hy i => by
          simpa only [Pi.zero_apply, sub_zero] using
            (le_of_not_gt fun h => ht ⟨y, hy, i, h⟩ : |y i| ≤ (R : ℤ)))
      change z ∈ cluster (Auxiliary817.tr (n + N₀) ω) 0
      rwa [hc]
  have hl := measureReal_mono (μ := μ) hsub
  have hu := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le (μ := μ) box (tail R))
  change dist (μ.real box) (μ.real full) < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

/-- On a free box the connectivity score of the partition is the two-point observable.
Russo's representation of the same slope is the one used for the uniform bound. -/
private theorem box_generator (L : ℕ) (z : Site) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    HasDerivWithinAt (Auxiliary817.fT L z n) (Auxiliary817.gT L z n b) (Ici 0) b := by
  classical
  let S := Auxiliary839.cube n
  let ρ : S ≃ S := Equiv.refl _
  let score (π : Finset (Finset Site)) : ℝ := if ∃ A ∈ π, (0 : Site) ∈ A ∧ z ∈ A then 1 else 0
  let E : Set (Bond → Bool) := {ω | z ∈ cluster (Auxiliary817.tr n ω) 0}
  have hmem (x : Site) : x ∈ S ↔ ∀ i, |x i| ≤ (n : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩
  have hcut (ω : Bond → Bool) : Auxiliary839.cut (S : Set Site) ω = Auxiliary817.tr n ω := by
    funext e
    have he : (∀ a ∈ e.1, a ∈ (S : Set Site)) ↔ Auxiliary817.InBox n e := by
      simp only [Auxiliary817.InBox, Finset.mem_coe, hmem]
    by_cases h : Auxiliary817.InBox n e
    · rw [Auxiliary839.cut, Auxiliary817.tr, ite_eq_left (he.mpr h), ite_eq_left h]
    · rw [Auxiliary839.cut, Auxiliary817.tr, ite_eq_right (fun ha => h (he.mp ha)), ite_eq_right h]
  have hscore (ω : Bond → Bool) : score (Auxiliary877.windowPartition ρ ω) = E.indicator 1 ω := by
    have hp : (∃ A ∈ Auxiliary877.windowPartition ρ ω, (0 : Site) ∈ A ∧ z ∈ A) ↔ ω ∈ E := by
      constructor
      · rintro ⟨A, hA, h0, hz⟩
        obtain ⟨x, -, hx⟩ := (Auxiliary877.windowPartition_mem ρ ω A).1 hA
        rw [hcut] at hx
        have hroot : (0 : Site) ∈ cluster (Auxiliary817.tr n ω) x :=
          hx.symm ▸ (Finset.mem_coe.mpr h0 : (0 : Site) ∈ (A : Set Site))
        change z ∈ cluster (Auxiliary817.tr n ω) 0
        rwa [cluster_eq_of_mem hroot, hx, Finset.mem_coe]
      · intro hz
        have h0 : (0 : Site) ∈ S := (hmem 0).2 (fun _ => by simp)
        let A : Finset Site := (Finset.univ.filter
          (fun x : S => Auxiliary27.components (ω ∘ Auxiliary877.windowBond ρ) (⟨0, h0⟩ : S) x)).map
            (Auxiliary877.windowEmbedding ρ)
        have hA : cluster (Auxiliary817.tr n ω) 0 = (A : Set Site) := by
          have hc := Auxiliary877.window_cluster ρ ω (⟨0, h0⟩ : S)
          rw [hcut] at hc
          rw [show Auxiliary877.windowEmbedding ρ (⟨0, h0⟩ : S) = 0 from rfl] at hc
          rw [hc]
          ext x
          simp [A]
        exact ⟨A, (Auxiliary877.windowPartition_mem ρ ω A).2 ⟨0, h0, by rwa [hcut]⟩,
          by rw [← Finset.mem_coe, ← hA]; exact Relation.ReflTransGen.refl,
          by rw [← Finset.mem_coe, ← hA]; exact hz⟩
    simp [score, Set.indicator_apply, hp]
  have htr : Measurable (Auxiliary817.tr n) := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases he : Auxiliary817.InBox n e
    · simpa only [Auxiliary817.tr, he, ite_true] using (measurable_pi_apply e : Measurable fun ω : Bond → Bool => ω e)
    · simp [Auxiliary817.tr, he, measurable_const]
  have hm : MeasurableSet E := ((Bridge.measurable_cluster 0) (measurableSet_mem z)).preimage htr
  have hmean : (fun t : ℝ => ∫ ω, score (Auxiliary877.windowPartition ρ ω)
        ∂percolationMeasure L t.toNNReal) = Auxiliary817.fT L z n := by
    funext t
    simp_rw [hscore]
    exact integral_indicator_one hm
  have h := Auxiliary877.window_generator (fun V hF hD => @merger_generator_deriv V hF hD)
    ρ L score hb
  rw [hmean] at h
  have hu : UniqueDiffWithinAt ℝ (Ici 0) b := uniqueDiffOn_Ici 0 _ hb
  exact h.congr_deriv ((h.derivWithin hu).symm.trans ((Auxiliary817.russo_trunc L z n hb).derivWithin hu))

/-- The two-point derivative is the limit of free-box derivatives on a compact subcritical
interval. The box event converges by the root-radius truncation, and uniform integrability
controls the tails of the finite-volume derivative series. -/
private theorem box_to_lattice_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal z).toReal)
      (Auxiliary817.gL L z β) (Ici 0) β := by
  obtain ⟨γ, hβγ, hγ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hβ
  obtain ⟨⟨c, hc, C, hC⟩, -, -⟩ := subcritical_uniform_integrability hL hγ
  have htail : ∀ b : ℝ≥0, b ≤ γ → ∀ n : ℕ,
      percolationMeasure L b {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (max C 0 * Real.exp (-(c * n))) := fun b hb n =>
    ((hC b hb).2.2 n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  obtain ⟨N₀, hN₀⟩ := Auxiliary817.exists_nat_bound z
  refine Auxiliary817.hasDerivWithinAt_of_uniform
    (fun n => Auxiliary817.fT L z (n + N₀)) (fun n => Auxiliary817.gT L z (n + N₀))
    _ _ β.coe_nonneg (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hβγ))
    (fun n b hb => box_generator L z (n + N₀) hb) ?_
    (Auxiliary817.uniform_g hL hγ z hc (le_max_right C 0) htail N₀ hN₀)
  intro b _
  by_cases hb : b ≤ (γ : ℝ)
  · exact box_value_limit hγ z N₀ b hb
  · exact Auxiliary817.tendsto_fT L z N₀ b

end Auxiliary970

open Auxiliary970 in
/-- The two positive convolutions are finite below the critical intensity. -/
theorem entry_first_merger_loss {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K2 := J ⋆ᵣ₊ τ2
    let upper := τ2 ⋆ᵣ₊ (fun z => τ z * K2 z)
    ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
      let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
        0 ≤ loss ∧ loss ≤ (upper z).toReal := by
  intro J τ τ2 K upper z f loss
  obtain ⟨hK, hU⟩ := kernel_finite hβ z
  by_cases hL : 1 ≤ L
  · have hd := (box_to_lattice_derivative hL hβ z).congr_deriv
      (pivotal_derivative_value hβ z)
    have hu : UniqueDiffWithinAt ℝ (Ici 0) (β : ℝ) := uniqueDiffOn_Ici 0 _ β.coe_nonneg
    obtain ⟨hlo, hhi⟩ := merger_bounds hβ z
    have hD := hlo.trans_lt hK
    refine ⟨hd.differentiableWithinAt, hK, hU, ?_, ?_⟩
    · dsimp only [loss, f]
      rw [hd.derivWithin hu]
      exact sub_nonneg.mpr (ENNReal.toReal_mono hK.ne hlo)
    · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD.ne, hU.ne⟩) hhi
      rw [ENNReal.toReal_add hD.ne hU.ne] at hle
      dsimp only [loss, f]
      rw [hd.derivWithin hu]
      exact sub_le_iff_le_add'.mpr hle
  · have h0 : L = 0 := by omega
    subst L
    have hf : f = fun _ => (twoPoint 0 0 z).toReal := by
      funext b
      simp only [f, twoPoint, Auxiliary829.percolationMeasure_zero_left]
    have hK0 : K z = 0 := by
      simp [K, J, Auxiliary829.interaction_zero_left]
    refine ⟨?_, hK, hU, ?_, ?_⟩
    · rw [hf]
      exact differentiableWithinAt_const _
    · simp [loss, hf, hK0]
    · simp [loss, hf, hK0, ENNReal.toReal_nonneg]

end

end Z6
