module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds

/-! # Conditioning infrastructure for deficits revealed by the first root cluster -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary558

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

abbrev ExteriorSet (A : Finset Site) :=
  {C : Finset Site // Disjoint A C}

abbrev touching (A : Finset Site) : Set Bond := {e | ∃ a ∈ A, a ∈ e.1}

abbrev closedCrossCylinder (A C : Finset Site) : Set Config :=
  (touching A ∩ touching C).pi (fun _ => {false})

abbrev clusterEvent (A : Finset Site) (x : Site) (C : Finset Site) : Set Config :=
  {ω | cluster (closeAt A ω) x = (C : Set Site)}

theorem measurable_clusterEvent (A : Finset Site) (x : Site) (C : Finset Site) :
    MeasurableSet (clusterEvent A x C) :=
  (measurableSet_cluster_eq x C).preimage (measurable_closeAt A)

theorem closeAt_comp (A C : Finset Site) (ω : Config) :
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
theorem closeAt_preserves_cluster (U : Finset Site) (ω : Config) (y : Site)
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

theorem fullCluster_event_eq (A C : Finset Site) (x : Site)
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
theorem closeAt_inter_closedCross (L : ℕ) (β : ℝ≥0) (A C : Finset Site)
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

theorem closedCrossCylinder_ne_zero (L : ℕ) (β : ℝ≥0) (A C : Finset Site)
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
theorem exterior_conditioning (L : ℕ) (β : ℝ≥0) (A C : Finset Site) (x : Site)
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
theorem lintegral_exterior_partition {L : ℕ} {β : ℝ≥0}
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

theorem lintegral_finLift_cluster {L : ℕ} {β : ℝ≥0}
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

def Cond (L : ℕ) (β : ℝ≥0) (u : Site) : Prop :=
  ∀ (C : Finset Site) (E : Set Config), MeasurableSet E →
    percolationMeasure L β ({ω | cluster ω u = (C : Set Site)} ∩ closeAt C ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω u = (C : Set Site)} *
        percolationMeasure L β (closeAt C ⁻¹' E)

theorem closeAt_union_le (U C : Finset Site) (ω : Config) :
    closeAt (U ∪ C) ω ≤ closeAt U ω := by
  rw [← closeAt_comp]
  exact Auxiliary13.closeAt_le C _

theorem clusterOff_union_subset (U C : Finset Site) (ω : Config) (x : Site) :
    clusterOff (U ∪ C) ω x ⊆ clusterOff U ω x := by
  intro y hy
  by_cases hx : x ∈ U ∪ C
  · simp [clusterOff_of_mem hx] at hy
  · have hxU : x ∉ U := fun h => hx (Finset.mem_union_left _ h)
    rw [clusterOff_of_notMem hx] at hy
    rw [clusterOff_of_notMem hxU]
    exact cluster_mono (closeAt_union_le U C ω) x hy

theorem offMoment_union_le (L : ℕ) (β : ℝ≥0) (U C : Finset Site) (m : ℕ) (x : Site) :
    offMoment L β (U ∪ C) m x ≤ offMoment L β U m x := by
  unfold offMoment
  refine lintegral_mono fun ω => ?_
  gcongr
  exact clusterOff_union_subset U C ω x

theorem twoPointOff_union_le (L : ℕ) (β : ℝ≥0) (U C : Finset Site) (x y : Site) :
    twoPointOff L β (U ∪ C) x y ≤ twoPointOff L β U x y :=
  measure_mono fun ω hω => clusterOff_union_subset U C ω x hω

theorem pt_u {U : Finset Site} {C : Finset Site} {u : Site} (hu : u ∉ U) {ω : Config}
    (hω : ω ∈ clusterEvent U u C) : clusterOff U ω u = (C : Set Site) := by
  rw [clusterOff_of_notMem hu]
  exact hω

theorem pt_out {U C : Finset Site} {u v : Site} {ω : Config}
    (hω : ω ∈ clusterEvent U u C) (hv : v ∉ C) :
    clusterOff U ω v = clusterOff (U ∪ C) ω v := by
  by_cases hvU : v ∈ U
  · rw [clusterOff_of_mem hvU, clusterOff_of_mem (Finset.mem_union_left _ hvU)]
  · have hvW : v ∉ U ∪ C := by simp [hvU, hv]
    rw [clusterOff_of_notMem hvU, clusterOff_of_notMem hvW, ← closeAt_comp]
    have hω' : cluster (closeAt U ω) u = (C : Set Site) := hω
    refine (closeAt_preserves_cluster C (closeAt U ω) v ?_).symm
    intro w hw hwC
    have hwu : w ∈ cluster (closeAt U ω) u := hω'.symm ▸ (show w ∈ (C : Set Site) from hwC)
    have hxy := (cluster_eq_of_mem hw).symm.trans (cluster_eq_of_mem hwu)
    exact hv (show v ∈ (C : Set Site) from (hxy.trans hω') ▸ mem_cluster_self (closeAt U ω) v)

theorem pt_in {U C : Finset Site} {u v : Site} {ω : Config}
    (hω : ω ∈ clusterEvent U u C) (hd : Disjoint U C) (hv : v ∈ C) :
    clusterOff U ω v = (C : Set Site) := by
  have hvU : v ∉ U := fun h => Finset.disjoint_left.mp hd h hv
  have hω' : cluster (closeAt U ω) u = (C : Set Site) := hω
  rw [clusterOff_of_notMem hvU, cluster_eq_of_mem (hω'.symm ▸ (show v ∈ (C : Set Site) from hv)),
    hω']

theorem pt_in_W {U C : Finset Site} {v : Site} (ω : Config) (hv : v ∈ C) :
    clusterOff (U ∪ C) ω v = ∅ :=
  clusterOff_of_mem (Finset.mem_union_right U hv) ω

def offSet (W : Finset Site) (v : Site) (η : Config) : Set Site :=
  if v ∈ W then ∅ else cluster η v

theorem clusterOff_eq_offSet (W : Finset Site) (v : Site) (ω : Config) :
    clusterOff W ω v = offSet W v (closeAt W ω) := by
  by_cases h : v ∈ W
  · rw [clusterOff_of_mem h, offSet, ite_eq_left h]
  · rw [clusterOff_of_notMem h, offSet, ite_eq_right h]

theorem measurable_offSet (W : Finset Site) (v : Site) : Measurable (offSet W v) := by
  by_cases h : v ∈ W
  · have : offSet W v = fun _ => ∅ := funext fun η => by rw [offSet, ite_eq_left h]
    rw [this]
    exact measurable_const
  · have : offSet W v = fun η => cluster η v := funext fun η => by rw [offSet, ite_eq_right h]
    rw [this]
    exact Bridge.measurable_cluster v

theorem cond_lintegral (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site) (C : Finset Site)
    (hd : Disjoint U C) (hc : Cond L β u) (f : Config → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω in clusterEvent U u C, f (closeAt (U ∪ C) ω) ∂percolationMeasure L β =
      percolationMeasure L β (clusterEvent U u C) *
        ∫⁻ ω, f (closeAt (U ∪ C) ω) ∂percolationMeasure L β := by
  have hcut : Measurable (closeAt (U ∪ C)) := measurable_closeAt _
  have hmap := Auxiliary59.map_restrict_of_indep (percolationMeasure L β) (clusterEvent U u C) _ hcut
    (exterior_conditioning L β U C u hd (hc C))
  calc _ = ∫⁻ a, f a ∂((percolationMeasure L β).restrict (clusterEvent U u C)).map
        (closeAt (U ∪ C)) := (lintegral_map hf hcut).symm
    _ = _ := by
      rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_map hf hcut]

theorem moment_cond (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site) (C : Finset Site)
    (hd : Disjoint U C) (hc : Cond L β u) (m : ℕ) :
    ∫⁻ ω in clusterEvent U u C, ((clusterOff (U ∪ C) ω v).encard : ℝ≥0∞) ^ m
        ∂percolationMeasure L β =
      percolationMeasure L β (clusterEvent U u C) * offMoment L β (U ∪ C) m v := by
  have hf : Measurable fun η : Config => ((offSet (U ∪ C) v η).encard : ℝ≥0∞) ^ m :=
    (Bridge.measurable_coe_encard.comp (measurable_offSet _ v)).pow_const m
  have h := cond_lintegral L β U u C hd hc _ hf
  simp only [← clusterOff_eq_offSet] at h
  exact h

theorem tau_cond (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v y : Site) (C : Finset Site)
    (hd : Disjoint U C) (hc : Cond L β u) :
    percolationMeasure L β (clusterEvent U u C ∩ {ω | y ∈ clusterOff (U ∪ C) ω v}) =
      percolationMeasure L β (clusterEvent U u C) * twoPointOff L β (U ∪ C) v y := by
  have hS : MeasurableSet {η : Config | y ∈ offSet (U ∪ C) v η} :=
    (measurable_offSet _ v) (measurableSet_mem y)
  have h := exterior_conditioning L β U C u hd (hc C) _ hS
  have hpre : closeAt (U ∪ C) ⁻¹' {η : Config | y ∈ offSet (U ∪ C) v η} =
      {ω | y ∈ clusterOff (U ∪ C) ω v} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, clusterOff_eq_offSet]
  rw [hpre] at h
  exact h

end Z6.Auxiliary558

end
