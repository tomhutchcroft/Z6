module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds

/-! # Same-end exterior deletion -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private abbrev ExteriorSet (A : Finset Site) :=
  {C : Finset Site // Disjoint A C}

private abbrev touching (A : Finset Site) : Set Bond := {e | ∃ a ∈ A, a ∈ e.1}

private abbrev closedCrossCylinder (A C : Finset Site) : Set Config :=
  (touching A ∩ touching C).pi (fun _ => {false})

private abbrev clusterEvent (A : Finset Site) (x : Site) (C : Finset Site) : Set Config :=
  {ω | cluster (closeAt A ω) x = (C : Set Site)}

private theorem measurable_clusterEvent (A : Finset Site) (x : Site) (C : Finset Site) :
    MeasurableSet (clusterEvent A x C) :=
  (measurableSet_cluster_eq x C).preimage (measurable_closeAt A)

private theorem closeAt_comp (A C : Finset Site) (ω : Config) :
    closeAt C (closeAt A ω) = closeAt (A ∪ C) ω := by
  classical
  funext e
  have h : (∃ v ∈ A ∪ C, v ∈ e.1) ↔
      (∃ v ∈ A, v ∈ e.1) ∨ (∃ v ∈ C, v ∈ e.1) := by
    simp only [Finset.mem_union]
    aesop
  simp only [closeAt, h]
  by_cases ha : ∃ v ∈ A, v ∈ e.1 <;> by_cases hc : ∃ v ∈ C, v ∈ e.1 <;>
    simp [ha, hc]

/-- Deleting a set disjoint from a cluster preserves every path within that cluster. -/
private theorem closeAt_preserves_cluster (U : Finset Site) (ω : Config) (y : Site)
    (hU : ∀ v ∈ cluster ω y, v ∉ U) : cluster (closeAt U ω) y = cluster ω y := by
  apply Set.Subset.antisymm (cluster_mono (Auxiliary13.closeAt_le U ω) y)
  intro z hz
  change Relation.ReflTransGen _ y z at hz ⊢
  induction hz with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hpath hedge ih =>
    obtain ⟨hab, hopen⟩ := hedge
    have ha := hU a hpath
    have hb := hU b (Relation.ReflTransGen.tail hpath ⟨hab, hopen⟩)
    exact Relation.ReflTransGen.tail ih ⟨hab, by
      rwa [Auxiliary57.closeAt_exterior U ω ha hb hab]⟩

private theorem fullCluster_event_eq (A C : Finset Site) (x : Site)
    (hAC : Disjoint A C) :
    {ω : Config | cluster ω x = (C : Set Site)} =
      clusterEvent A x C ∩ closedCrossCylinder A C := by
  ext ω
  change cluster ω x = (C : Set Site) ↔
    cluster (closeAt A ω) x = (C : Set Site) ∧ ω ∈ closedCrossCylinder A C
  constructor
  · intro h
    have hout (a : Site) (ha : a ∈ cluster ω x) : a ∉ A :=
      fun haA => Finset.disjoint_left.mp hAC haA (show a ∈ (C : Set Site) from h ▸ ha)
    refine ⟨(closeAt_preserves_cluster A ω x hout).trans h, ?_⟩
    rintro e ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hAC ha (heq ▸ hb)
    have heq : e = ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ :=
      Subtype.ext ((Sym2.mem_and_mem_iff hab).mp ⟨hae, hbe⟩)
    apply Bool.eq_false_iff.mpr
    intro hopen
    rw [heq] at hopen
    have hb' : b ∈ cluster ω x := h.symm ▸ hb
    have ha' : a ∈ cluster ω b :=
      Relation.ReflTransGen.single ⟨hab.symm, by simpa only [Sym2.eq_swap] using hopen⟩
    rw [cluster_eq_of_mem hb'] at ha'
    exact hout a ha' ha
  · rintro ⟨h, hclosed⟩
    have hx : x ∈ C := show x ∈ (C : Set Site) from h ▸ mem_cluster_self (closeAt A ω) x
    apply (Auxiliary59.cluster_eq_of_agree_touching C x hx ω (closeAt A ω) ?_).mpr h
    intro e he
    classical
    by_cases ht : ∃ a ∈ A, a ∈ e.1
    · rw [closeAt, ite_eq_left ht]
      exact hclosed e ⟨ht, he⟩
    · simp [closeAt, ht]

/-- Closing the bonds between the two finite sets is independent of the exterior off the first. -/
private theorem closeAt_inter_closedCross (L : ℕ) (β : ℝ≥0) (A C : Finset Site)
    (E : Set Config) (hE : MeasurableSet E) :
    percolationMeasure L β (closeAt A ⁻¹' E ∩ closedCrossCylinder A C) =
      percolationMeasure L β (closeAt A ⁻¹' E) *
        percolationMeasure L β (closedCrossCylinder A C) := by
  classical
  let S : Set Bond := {e | ∃ a ∈ A, a ∈ e.1}
  let fill (T : Set Bond) (f : T → Bool) (e : Bond) : Bool :=
    if h : e ∈ T then f ⟨e, h⟩ else false
  have hfill (T : Set Bond) : Measurable (fill T) := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases h : e ∈ T
    · simpa only [fill, dite_eq_left h] using (measurable_pi_apply (⟨e, h⟩ : T))
    · simpa only [fill, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : T → Bool => false))
  have hcoords : ProbabilityTheory.iIndepFun (fun e (ω : Config) => ω e)
      (percolationMeasure L β) := by
    unfold percolationMeasure
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b => b) fun _ => measurable_id
  have hind := ProbabilityTheory.iIndepFun.indepFun_set Sᶜ S disjoint_compl_left hcoords
    (fun e => measurable_pi_apply e)
  let D := closedCrossCylinder A C
  have hD : MeasurableSet D := MeasurableSet.pi (Set.to_countable _) fun _ _ =>
    measurableSet_singleton _
  have houter : ∀ ω : Config, fill Sᶜ (fun e => ω e) = closeAt A ω := by
    intro ω
    funext e
    by_cases he : e ∈ S
    · have he' : ∃ a ∈ A, a ∈ e.1 := he
      simp [fill, he, closeAt, he']
    · have he' : ¬ ∃ a ∈ A, a ∈ e.1 := he
      simp [fill, Set.mem_compl_iff, he, closeAt, he']
  have hinner : ∀ ω : Config, fill S (fun e => ω e) ∈ D ↔ ω ∈ D := by
    intro ω
    simp only [D, closedCrossCylinder, Set.mem_pi]
    exact forall_congr' fun e => imp_congr_right fun he => by
      dsimp only [fill]
      rw [dite_eq_left (show e ∈ S from he.1)]
  have hleft : (fun (ω : Config) (e : (Sᶜ : Set Bond)) => ω e) ⁻¹' (fill Sᶜ ⁻¹' E) =
      closeAt A ⁻¹' E := by
    ext ω
    simp only [Set.mem_preimage, houter]
  have hright : (fun (ω : Config) (e : S) => ω e) ⁻¹' (fill S ⁻¹' D) = D := by
    ext ω
    exact hinner ω
  simpa only [hleft, hright] using hind.measure_inter_preimage_eq_mul
    (fill Sᶜ ⁻¹' E) (fill S ⁻¹' D) (hE.preimage (hfill Sᶜ)) (hD.preimage (hfill S))

private theorem closedCrossCylinder_ne_zero (L : ℕ) (β : ℝ≥0) (A C : Finset Site)
    (hAC : Disjoint A C) : percolationMeasure L β (closedCrossCylinder A C) ≠ 0 := by
  classical
  let f : Site × Site → Sym2 Site := fun p => s(p.1, p.2)
  have hf : (f '' ((A : Set Site) ×ˢ (C : Set Site))).Finite :=
    (A.finite_toSet.prod C.finite_toSet).image f
  have hfinite : (touching A ∩ touching C).Finite := by
    apply (hf.preimage (fun _ _ _ _ h => Subtype.ext h)).subset
    rintro e ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hAC ha (heq ▸ hb)
    exact ⟨(a, b), ⟨ha, hb⟩, ((Sym2.mem_and_mem_iff hab).mp ⟨hae, hbe⟩).symm⟩
  let R := hfinite.toFinset
  have hR : (R : Set Bond) = touching A ∩ touching C := hfinite.coe_toFinset
  change percolationMeasure L β ((touching A ∩ touching C).pi (fun _ => {false})) ≠ 0
  rw [← hR, percolationMeasure_eq_bernoulliPi, bernoulliPi,
    Measure.infinitePi_pi (s := R) (t := fun _ : Bond => ({false} : Set Bool))
      _ (fun _ _ => measurableSet_singleton false)]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
    (by simp) (by simp)]
  have hpos : 0 < (unitInterval.toNNReal (unitInterval.symm (percolationProfile L β e)) : ℝ) := by
    rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, coe_percolationProfile, sub_sub_cancel]
    exact Real.exp_pos _
  exact_mod_cast hpos.ne'

/-- The exterior cluster law inherits the conditioning identity through the closed cross-bonds. -/
private theorem exterior_conditioning (L : ℕ) (β : ℝ≥0) (A C : Finset Site) (x : Site)
    (hAC : Disjoint A C)
    (hcond : ∀ (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (C : Set Site)} ∩ closeAt C ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (C : Set Site)} *
          percolationMeasure L β (closeAt C ⁻¹' E))
    (E : Set Config) (hE : MeasurableSet E) :
    percolationMeasure L β (clusterEvent A x C ∩ closeAt (A ∪ C) ⁻¹' E) =
      percolationMeasure L β (clusterEvent A x C) *
        percolationMeasure L β (closeAt (A ∪ C) ⁻¹' E) := by
  let D := closedCrossCylinder A C
  let μ := percolationMeasure L β
  have hD : μ D ≠ 0 := closedCrossCylinder_ne_zero L β A C hAC
  let K : Set Config := {ω | cluster ω x = (C : Set Site)}
  let P := clusterEvent A x C
  let Q := closeAt (A ∪ C) ⁻¹' E
  have hfull : {ω : Config | cluster ω x = (C : Set Site)} = P ∩ D :=
    fullCluster_event_eq A C x hAC
  have hQ : closeAt A ⁻¹' (closeAt C ⁻¹' E) = Q := by
    ext ω
    simp only [Set.mem_preimage, closeAt_comp, Q]
  have hQ' : closeAt C ⁻¹' (closeAt A ⁻¹' E) = Q := by
    ext ω
    simp only [Set.mem_preimage, closeAt_comp, Finset.union_comm C A, Q]
  have hP : μ (P ∩ D) = μ P * μ D :=
    closeAt_inter_closedCross L β A C K (measurableSet_cluster_eq x C)
  have hPQ : μ ((P ∩ Q) ∩ D) = μ (P ∩ Q) * μ D := by
    have he := closeAt_inter_closedCross L β A C (K ∩ closeAt C ⁻¹' E)
      ((measurableSet_cluster_eq x C).inter (hE.preimage (measurable_closeAt C)))
    rw [Set.preimage_inter, hQ] at he
    exact he
  have h := hcond (closeAt A ⁻¹' E) (hE.preimage (measurable_closeAt A))
  rw [hfull, hQ', Set.inter_right_comm P D Q] at h
  change μ ((P ∩ Q) ∩ D) = μ (P ∩ D) * μ Q at h
  rw [hPQ, hP, mul_right_comm (μ P) (μ D) (μ Q)] at h
  exact (ENNReal.mul_left_inj hD (measure_ne_top _ _)).mp h

/-- Below criticality a fixed exterior root lies in a finite cluster almost surely. -/
private theorem lintegral_exterior_partition {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : {x : Site // x ∉ A})
    (f : Config → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂percolationMeasure L β) =
      ∑' C : ExteriorSet A, ∫⁻ ω in clusterEvent A x C.val, f ω ∂percolationMeasure L β := by
  let E := fun C : ExteriorSet A => clusterEvent A x C.val
  have hcover : ∀ᵐ ω ∂percolationMeasure L β, ω ∈ ⋃ C, E C := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    have hf : (cluster (closeAt A ω) x).Finite := hω ⟨_, ⟨x, x.property, rfl⟩⟩
    let C := hf.toFinset
    have hC : (C : Set Site) = cluster (closeAt A ω) x := hf.coe_toFinset
    have hd : Disjoint A C := Finset.disjoint_left.mpr fun y hyA hyC =>
      Auxiliary49.not_mem_of_mem_cluster_closeAt x.property (hC ▸ (show y ∈ (C : Set Site) from hyC)) hyA
    exact Set.mem_iUnion.mpr ⟨⟨C, hd⟩, hC.symm⟩
  have hd : Pairwise (fun C D => Disjoint (E C) (E D)) := by
    intro C D hCD
    apply Set.disjoint_left.mpr
    intro ω hC hD
    apply hCD
    apply Subtype.ext
    exact Finset.coe_inj.mp ((show cluster (closeAt A ω) x = (C.val : Set Site) from hC).symm.trans
      (show cluster (closeAt A ω) x = (D.val : Set Site) from hD))
  calc
    _ = ∫⁻ ω in ⋃ C, E C, f ω ∂percolationMeasure L β := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = _ := lintegral_iUnion (s := E) (fun C => measurable_clusterEvent A x C.val) hd f

private theorem lintegral_finLift_cluster {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : {x : Site // x ∉ A})
    (F : Finset Site → ℝ≥0∞) :
    (∫⁻ ω, finLift F (cluster (closeAt A ω) x) ∂percolationMeasure L β) =
      ∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) * F C.val := by
  rw [lintegral_exterior_partition hβ A x]
  refine tsum_congr fun C => ?_
  rw [setLIntegral_congr_fun (measurable_clusterEvent A x C.val)
    (g := fun _ => F C.val) (fun _ hω => by
      rw [show _ = (C.val : Set Site) from hω, finLift_coe]),
    setLIntegral_const, mul_comm]

private noncomputable abbrev restoredVolume (m : ℕ) (C : Finset Site) (y : Site) : ℝ≥0∞ :=
  open Classical in if y ∈ C then ((C : Set Site).encard : ℝ≥0∞) ^ m else 0

/-- On a fixed exterior cluster event, the moment is the restored volume plus the
moment in the complement of the two deleted sets. -/
private theorem lintegral_exterior_restoration (L : ℕ) (β : ℝ≥0) (A : Finset Site)
    (x : Site) (C : ExteriorSet A) (m : ℕ) (hm : m ≠ 0) (y : Site)
    (hcond : ∀ (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (C.val : Set Site)} ∩ closeAt C.val ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (C.val : Set Site)} *
          percolationMeasure L β (closeAt C.val ⁻¹' E)) :
    (∫⁻ ω in clusterEvent A x C.val,
      ((clusterOff A ω y).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β) =
      percolationMeasure L β (clusterEvent A x C.val) *
        (restoredVolume m C.val y + offMoment L β (A ∪ C.val) m y) := by
  classical
  by_cases hyA : y ∈ A
  · have hyC : y ∉ C.val := Finset.disjoint_left.mp C.property hyA
    simp [clusterOff_of_mem hyA, offMoment_of_mem L β (Finset.mem_union_left C.val hyA) hm,
      restoredVolume, hyC, hm]
  have hE := measurable_clusterEvent A x C.val
  by_cases hyC : y ∈ C.val
  · have hpoint (ω : Config) (hω : ω ∈ clusterEvent A x C.val) :
        clusterOff A ω y = (C.val : Set Site) := by
      change cluster (closeAt A ω) x = (C.val : Set Site) at hω
      rw [clusterOff_of_notMem hyA, cluster_eq_of_mem (hω.symm ▸
        (show y ∈ (C.val : Set Site) from hyC)), hω]
    rw [setLIntegral_congr_fun hE (g := fun _ => ((C.val : Set Site).encard : ℝ≥0∞) ^ m)
        (fun ω hω => by rw [hpoint ω hω]), setLIntegral_const, mul_comm,
      offMoment_of_mem L β (Finset.mem_union_right A hyC) hm]
    simp [restoredVolume, hyC]
  have hyAC : y ∉ A ∪ C.val := by simp [hyA, hyC]
  let f : Config → ℝ≥0∞ := fun ω => ((cluster ω y).encard : ℝ≥0∞) ^ m
  have hf : Measurable f :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster y)).pow_const m
  have hf' (ω : Config) : f (closeAt (A ∪ C.val) ω) =
      ((clusterOff (A ∪ C.val) ω y).encard : ℝ≥0∞) ^ m := by
    rw [clusterOff_of_notMem hyAC]
  have hpoint (ω : Config) (hω : ω ∈ clusterEvent A x C.val) :
      ((clusterOff A ω y).encard : ℝ≥0∞) ^ m = f (closeAt (A ∪ C.val) ω) := by
    change cluster (closeAt A ω) x = (C.val : Set Site) at hω
    have hdisj (v : Site) (hv : v ∈ cluster (closeAt A ω) y) : v ∉ C.val := by
      intro hvC
      have hvx : v ∈ cluster (closeAt A ω) x := hω.symm ▸ (show v ∈ (C.val : Set Site) from hvC)
      have hxy := (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hvx)
      exact hyC (show y ∈ (C.val : Set Site) from
        (hxy.trans hω) ▸ mem_cluster_self (closeAt A ω) y)
    simp only [f, clusterOff_of_notMem hyA, ← closeAt_comp A C.val ω,
      closeAt_preserves_cluster C.val (closeAt A ω) y hdisj]
  let μ := percolationMeasure L β
  let E := clusterEvent A x C.val
  let cut := closeAt (A ∪ C.val)
  have hcut : Measurable cut := measurable_closeAt _
  have hmap : (μ.restrict E).map cut = μ E • μ.map cut :=
    Auxiliary59.map_restrict_of_indep μ E cut hcut
      (exterior_conditioning L β A C.val x C.property hcond)
  calc
    _ = ∫⁻ ω in E, f (cut ω) ∂μ := setLIntegral_congr_fun hE hpoint
    _ = ∫⁻ ω, f ω ∂(μ.restrict E).map cut := (lintegral_map hf hcut).symm
    _ = μ E * offMoment L β (A ∪ C.val) m y := by
      rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_map hf hcut]
      simp only [offMoment, cut, hf', μ]
    _ = _ := by simp [restoredVolume, hyC, E, μ]

/-- Averaged over the cluster at the first root, the deletion loss at the second root
is exactly the restored volume. -/
private theorem tsum_exterior_restoration {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : {x : Site // x ∉ A})
    (m : ℕ) (hm : m ≠ 0) (y : Site)
    (hmono : ∀ C : ExteriorSet A, offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y)
    (hcond : ∀ (C : ExteriorSet A) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (C.val : Set Site)} ∩ closeAt C.val ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (C.val : Set Site)} *
          percolationMeasure L β (closeAt C.val ⁻¹' E)) :
    (∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) *
      (offMoment L β A m y - offMoment L β (A ∪ C.val) m y)) =
      ∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) *
        restoredVolume m C.val y := by
  let p (C : ExteriorSet A) := percolationMeasure L β (clusterEvent A x C.val)
  let b := offMoment L β A m y
  let r (C : ExteriorSet A) := offMoment L β (A ∪ C.val) m y
  have hp : ∑' C, p C = 1 := by
    simpa only [lintegral_one, measure_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, p] using
      (lintegral_exterior_partition hβ A x (fun _ => 1)).symm
  have hbefore : (∑' C, p C * b) = b := by
    rw [ENNReal.tsum_mul_right, hp, one_mul]
  have hfin : (∑' C, p C * r C) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' C, p C * b := tsum_le_tsum fun C => mul_le_mul_right (hmono C) _
      _ = b := hbefore
      _ < ⊤ := Auxiliary47.offMoment_lt_top hβ A m y
  have hsplit : b = ∑' C, p C * (restoredVolume m C.val y + r C) := by
    rw [show b = (∫⁻ ω, ((clusterOff A ω y).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β) from rfl,
      lintegral_exterior_partition hβ A x]
    exact tsum_congr fun C => lintegral_exterior_restoration L β A x C m hm y (hcond C)
  change (∑' C, p C * (b - r C)) = ∑' C, p C * restoredVolume m C.val y
  apply (ENNReal.add_left_inj hfin).mp
  calc
    (∑' C, p C * (b - r C)) + (∑' C, p C * r C) =
        ∑' C, p C * b := by
      rw [← tsum_add]
      exact tsum_congr fun C => by rw [← mul_add, tsub_add_cancel_of_le (hmono C)]
    _ = b := hbefore
    _ = _ := by simpa only [mul_add, tsum_add] using hsplit

private theorem cluster_weight_eq_site (L : ℕ) (A : Finset Site) (ω : Config)
    (H : Set Site → ℝ≥0∞) :
    (∑' C : clustersOff A ω, mergeRate L A C * H C) =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        H (cluster (closeAt A ω) x) := by
  calc
    _ = ∑' C : clustersOff A ω, ∑' x : (C : Set Site),
        ENNReal.ofReal (attachWeight L A x) * H C := by
      exact tsum_congr fun C => by rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_right]
    _ = _ := Auxiliary49.tsum_clustersOff_vertices A ω
      (fun C x => ENNReal.ofReal (attachWeight L A x) * H C)

private theorem measurable_finLift_exterior (A : Finset Site) (x : Site)
    (F : Finset Site → ℝ≥0∞) :
    Measurable fun ω => finLift F (cluster (closeAt A ω) x) := by
  classical
  let g : Option (Finset Site) → ℝ≥0∞ := fun C => C.elim 0 F
  have heq (ω : Config) :
      finLift F (cluster (closeAt A ω) x) = g (Auxiliary45.finiteCluster x (closeAt A ω)) := by
    by_cases h : (cluster (closeAt A ω) x).Finite <;> simp [finLift, Auxiliary45.finiteCluster, g, h]
  simp only [heq]
  exact (measurable_of_countable g).comp
    ((Auxiliary45.measurable_finiteCluster x).comp (measurable_closeAt A))

/-- A merger-weighted cluster sum can be integrated by sampling each of its sites. -/
private theorem lintegral_weighted_cluster_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (F : Finset Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift F C ∂percolationMeasure L β) =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) * F C.val := by
  calc
    _ = ∫⁻ ω, ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        finLift F (cluster (closeAt A ω) x) ∂percolationMeasure L β :=
      lintegral_congr fun ω => cluster_weight_eq_site L A ω (finLift F)
    _ = ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, finLift F (cluster (closeAt A ω) x) ∂percolationMeasure L β := by
      have hm (x : {x : Site // x ∉ A}) : Measurable (fun ω =>
          ENNReal.ofReal (attachWeight L A x) * finLift F (cluster (closeAt A ω) x)) :=
        measurable_const.mul (measurable_finLift_exterior A x F)
      rw [lintegral_tsum fun x => (hm x).aemeasurable]
      exact tsum_congr fun x => lintegral_const_mul _ (measurable_finLift_exterior A x F)
    _ = _ := tsum_congr fun x => by rw [lintegral_finLift_cluster hβ A x]

private theorem weighted_restoredVolume (L : ℕ) (A C : Finset Site) (m : ℕ) :
    (∑' y, ENNReal.ofReal (attachWeight L A y) * restoredVolume m C y) =
      mergeRate L A C * ((C : Set Site).encard : ℝ≥0∞) ^ m := by
  classical
  rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right,
    tsum_subtype (C : Set Site)
      (fun y => ENNReal.ofReal (attachWeight L A y) * ((C : Set Site).encard : ℝ≥0∞) ^ m)]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ C <;> simp [restoredVolume, hy]

private theorem tsum_weighted_swap (A : Finset Site) (p : ExteriorSet A → ℝ≥0∞)
    (w : Site → ℝ≥0∞) (f : ExteriorSet A → Site → ℝ≥0∞) :
    (∑' C, p C * ∑' y, w y * f C y) = ∑' y, w y * ∑' C, p C * f C y := by
  calc
    _ = ∑' C, ∑' y, p C * (w y * f C y) := by simp only [ENNReal.tsum_mul_left]
    _ = ∑' y, ∑' C, w y * (p C * f C y) := by
      rw [tsum_comm]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ = _ := by simp only [ENNReal.tsum_mul_left]

/-- The second merger-rate row is dominated by a constant times the weighted volume moment. -/
private theorem lintegral_square_mergeRate_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (m : ℕ) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 * ((C : Set Site).encard : ℝ≥0∞) ^ m
      ∂percolationMeasure L β) < ⊤ := by
  let w (x : Site) := ENNReal.ofReal (attachWeight L A x)
  let T := mergeRate L A (Set.univ : Set Site)
  have hT : T < ⊤ := Auxiliary57.mergeRate_lt_top L A _
  have hTsum : T = ∑' x, w x := by
    change mergeRate L A (Set.univ : Set Site) = _
    rw [Auxiliary49.mergeRate_finite_left]
    exact tsum_univ w
  have hW (B : Set Site) : mergeRate L A B ≤ T := by
    rw [Auxiliary49.mergeRate_finite_left, hTsum]
    exact tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ B))) w
  let f (x : {x : Site // x ∉ A}) (ω : Config) :=
    w x * ((clusterOff A ω x).encard : ℝ≥0∞) ^ m
  have hf (x) : Measurable (f x) :=
    measurable_const.mul ((Auxiliary49.measurable_off_cluster_card A x).pow_const m)
  calc
    _ ≤ ∫⁻ ω, T * ∑' x, f x ω ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      calc
        _ ≤ ∑' C : clustersOff A ω,
            T * (mergeRate L A C * ((C : Set Site).encard : ℝ≥0∞) ^ m) := by
          apply tsum_le_tsum
          intro C
          change mergeRate L A C ^ 2 * ((C : Set Site).encard : ℝ≥0∞) ^ m ≤
            T * (mergeRate L A C * ((C : Set Site).encard : ℝ≥0∞) ^ m)
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_left (mul_le_mul_left (hW C) _) _
        _ = _ := by
          change _ = T * ∑' x, f x ω
          rw [ENNReal.tsum_mul_left, cluster_weight_eq_site L A ω
            (fun C => (C.encard : ℝ≥0∞) ^ m)]
          congr 1
          refine tsum_congr fun x => ?_
          simp only [f, w, clusterOff_of_notMem x.property]
    _ = T * ∑' x : {x : Site // x ∉ A}, w x * offMoment L β A m x := by
      rw [lintegral_const_mul _ (Measurable.tsum hf),
        lintegral_tsum (fun x => (hf x).aemeasurable)]
      congr 1
      refine tsum_congr fun x => ?_
      exact lintegral_const_mul _ ((Auxiliary49.measurable_off_cluster_card A x).pow_const m)
    _ ≤ T * (T * volumeMoment L β m) := by
      apply mul_le_mul_right
      calc
        _ ≤ ∑' x : {x : Site // x ∉ A}, w x * volumeMoment L β m :=
          tsum_le_tsum fun x => mul_le_mul_right (Auxiliary49.offMoment_le_volumeMoment L β A m x x.2) _
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_right, hTsum]
          exact mul_le_mul_left (tsum_comp_le_tsum_of_injective Subtype.val_injective w) _
    _ < ⊤ := ENNReal.mul_lt_top hT (ENNReal.mul_lt_top hT (volumeMoment_lt_top hβ m))

set_option linter.unusedVariables false in
theorem exterior_same_end_deletion_identity_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m) :
    let ℓ := fun C : Finset (Fin 6 → ℤ) => ∑' x,
      ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let right := ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
    right < ⊤ ∧
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift ℓ C ∂percolationMeasure L β) =
      right := by
  classical
  dsimp only
  refine ⟨lintegral_square_mergeRate_lt_top hβ A m, ?_⟩
  by_cases hL : 1 ≤ L
  · let w (x : Site) := ENNReal.ofReal (attachWeight L A x)
    let loss (C : Finset Site) (y : Site) :=
      offMoment L β A m y - offMoment L β (A ∪ C) m y
    let ℓ (C : Finset Site) := ∑' y, w y * loss C y
    let diag (C : Finset Site) := ∑' y, w y * restoredVolume m C y
    have hright :
        (∫⁻ ω, ∑' C : clustersOff A ω,
          mergeRate L A C * finLift diag C ∂percolationMeasure L β) =
        (∫⁻ ω, ∑' C : clustersOff A ω,
          mergeRate L A C ^ 2 * ((C : Set Site).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β) := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
      refine tsum_congr fun C => ?_
      lift (C : Set Site) to Finset Site using hω C with B hB
      rw [finLift_coe, show diag B = _ from weighted_restoredVolume L A B m, pow_two, mul_assoc]
    change (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift ℓ C ∂percolationMeasure L β) = _
    rw [← hright, lintegral_weighted_cluster_sum hβ A ℓ, lintegral_weighted_cluster_sum hβ A diag]
    refine tsum_congr fun x => congrArg (w x * ·) ?_
    let p (C : ExteriorSet A) := percolationMeasure L β (clusterEvent A x C.val)
    change (∑' C, p C * ∑' y, w y * loss C.val y) =
      ∑' C, p C * ∑' y, w y * restoredVolume m C.val y
    rw [tsum_weighted_swap A p w (fun C y => loss C.val y),
      tsum_weighted_swap A p w (fun C y => restoredVolume m C.val y)]
    refine tsum_congr fun y => congrArg (w y * ·) ?_
    exact tsum_exterior_restoration hβ A x m (by omega) y
      (fun C => ((h_exterior_deletion_loss_nonneg L hL β hβ A C.val C.property m hm).1 y).1)
      (fun C E hE => h_cluster_conditioning_indep L β C.val x E hE)
  · have hzero : L = 0 := by omega
    subst L
    simp [mergeRate, interaction]

end Z6

end
