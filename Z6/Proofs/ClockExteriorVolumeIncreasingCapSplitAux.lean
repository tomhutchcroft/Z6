module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.CovarianceSign
import Z6.Foundations.Brackets
import Z6.External.Harris

/-! The rest proves, for an increasing test `h`, that the exterior deficit `m₁(x) E h(|K_y|) - E[|K_x|
h(|K_y|); K_x ≠ K_y]` is nonnegative (conditioning on the first root cluster, domain monotonicity
for the second) and bounded by the same-cluster term (Harris). -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary701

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

/-- The exterior deficit of the test `h` (the `deficit` of the volume split). -/
@[expose] noncomputable def deficitFn (L : ℕ) (β : ℝ≥0) (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site)
    (x y : Site) : ℝ :=
  (offMoment L β U 1 x).toReal *
      (∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β).toReal -
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
        ∂percolationMeasure L β).toReal

theorem clusterOff_union_subset (U C : Finset Site) (ω : Config) (y : Site) :
    clusterOff (U ∪ C) ω y ⊆ clusterOff U ω y := by
  by_cases hy : y ∈ U ∪ C
  · rw [clusterOff_of_mem hy]
    exact Set.empty_subset _
  · have hyU : y ∉ U := fun h => hy (Finset.mem_union_left _ h)
    rw [clusterOff_of_notMem hy, clusterOff_of_notMem hyU, ← closeAt_comp U C ω]
    exact cluster_mono (Auxiliary13.closeAt_le C (closeAt U ω)) y

theorem measurable_volume_comp (h : ℝ≥0∞ → ℝ≥0∞) (hh : Measurable h) (U : Finset Site)
    (y : Site) :
    Measurable fun ω : Config => h ((clusterOff U ω y).encard : ℝ≥0∞) :=
  hh.comp (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U y))

/-- The contribution of one exterior cluster `C` of the first root to the same-cluster-excluded
moment is at most its share of the product of the means. -/
theorem setIntegral_cluster_le {L : ℕ} {β : ℝ≥0} (U : Finset Site) (C : ExteriorSet U)
    (x y : Site) (hx : x ∉ U) (h : ℝ≥0∞ → ℝ≥0∞) (hm : Monotone h)
    (hcond : ∀ (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (C.val : Set Site)} ∩ closeAt C.val ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (C.val : Set Site)} *
          percolationMeasure L β (closeAt C.val ⁻¹' E)) :
    (∫⁻ ω in clusterEvent U x C.val,
      {ω | clusterOff U ω x ≠ clusterOff U ω y}.indicator
        (fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) *
          h ((clusterOff U ω y).encard : ℝ≥0∞)) ω ∂percolationMeasure L β) ≤
      percolationMeasure L β (clusterEvent U x C.val) *
        (((C.val : Set Site).encard : ℝ≥0∞) *
          ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β) := by
  classical
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  have hhm : Measurable h := hm.measurable
  have hE := measurable_clusterEvent U x C.val
  set cC : ℝ≥0∞ := ((C.val : Set Site).encard : ℝ≥0∞) with hcC
  set H := ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂μ with hH
  have hvx (ω : Config) (hω : ω ∈ clusterEvent U x C.val) :
      ((clusterOff U ω x).encard : ℝ≥0∞) = cC := by
    change cluster (closeAt U ω) x = (C.val : Set Site) at hω
    rw [clusterOff_of_notMem hx, hω]
  by_cases hyU : y ∈ U
  · have hy0 (ω : Config) : ((clusterOff U ω y).encard : ℝ≥0∞) = 0 := by
      rw [clusterOff_of_mem hyU]; simp
    have hHeq : H = h 0 := by
      simp only [hH, hy0, lintegral_const, measure_univ, mul_one]
    calc _ ≤ ∫⁻ ω in clusterEvent U x C.val, cC * h 0 ∂μ := by
          refine setLIntegral_mono measurable_const fun ω hω => ?_
          refine (Set.indicator_le_self' (fun _ _ => zero_le) ω).trans ?_
          rw [hvx ω hω, hy0 ω]
      _ = μ (clusterEvent U x C.val) * (cC * H) := by
          rw [setLIntegral_const, hHeq, mul_comm]
  by_cases hyC : y ∈ C.val
  · have hzero : ∀ ω ∈ clusterEvent U x C.val,
        {ω | clusterOff U ω x ≠ clusterOff U ω y}.indicator
          (fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) *
            h ((clusterOff U ω y).encard : ℝ≥0∞)) ω = 0 := by
      intro ω hω
      change cluster (closeAt U ω) x = (C.val : Set Site) at hω
      refine Set.indicator_of_notMem ?_ _
      intro hne
      apply hne
      have hyx : y ∈ cluster (closeAt U ω) x := by
        rw [hω]; exact_mod_cast hyC
      rw [clusterOff_of_notMem hx, clusterOff_of_notMem hyU]
      exact (cluster_eq_of_mem hyx).symm
    rw [setLIntegral_congr_fun hE hzero]
    simp
  have hyUC : y ∉ U ∪ C.val := by simp [hyU, hyC]
  let g : Config → ℝ≥0∞ := fun ω => h ((cluster ω y).encard : ℝ≥0∞)
  have hg : Measurable g :=
    hhm.comp (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster y))
  let cut := closeAt (U ∪ C.val)
  have hcut : Measurable cut := measurable_closeAt _
  have hpoint (ω : Config) (hω : ω ∈ clusterEvent U x C.val) :
      ((clusterOff U ω y).encard : ℝ≥0∞) = ((cluster (cut ω) y).encard : ℝ≥0∞) := by
    change cluster (closeAt U ω) x = (C.val : Set Site) at hω
    have hdisj (v : Site) (hv : v ∈ cluster (closeAt U ω) y) : v ∉ C.val := by
      intro hvC
      have hvx : v ∈ cluster (closeAt U ω) x := hω.symm ▸ (show v ∈ (C.val : Set Site) from hvC)
      have hxy := (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hvx)
      exact hyC (show y ∈ (C.val : Set Site) from
        (hxy.trans hω) ▸ mem_cluster_self (closeAt U ω) y)
    simp only [cut, clusterOff_of_notMem hyU, ← closeAt_comp U C.val ω,
      closeAt_preserves_cluster C.val (closeAt U ω) y hdisj]
  have hmap : (μ.restrict (clusterEvent U x C.val)).map cut =
      μ (clusterEvent U x C.val) • μ.map cut :=
    Auxiliary59.map_restrict_of_indep μ _ cut hcut
      (exterior_conditioning L β U C.val x C.property hcond)
  have hint : (∫⁻ ω in clusterEvent U x C.val, g (cut ω) ∂μ) ≤ μ (clusterEvent U x C.val) * H := by
    rw [← lintegral_map hg hcut, hmap, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hg hcut]
    gcongr
    refine lintegral_mono fun ω => ?_
    simp only [g, cut]
    rw [← clusterOff_of_notMem hyUC]
    exact hm (ENat.toENNReal_le.mpr (Set.encard_le_encard (clusterOff_union_subset U C.val ω y)))
  calc _ ≤ ∫⁻ ω in clusterEvent U x C.val, cC * g (cut ω) ∂μ := by
        refine setLIntegral_mono (measurable_const.mul (hg.comp hcut)) fun ω hω => ?_
        refine (Set.indicator_le_self' (fun _ _ => zero_le) ω).trans ?_
        rw [hvx ω hω, hpoint ω hω]
    _ = cC * ∫⁻ ω in clusterEvent U x C.val, g (cut ω) ∂μ :=
        lintegral_const_mul _ (hg.comp hcut)
    _ ≤ cC * (μ (clusterEvent U x C.val) * H) := by gcongr
    _ = _ := by ring

theorem offMoment_one_eq_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x : Site) (hx : x ∉ U) :
    offMoment L β U 1 x = ∑' C : ExteriorSet U, percolationMeasure L β (clusterEvent U x C.val) *
      ((C.val : Set Site).encard : ℝ≥0∞) := by
  unfold offMoment
  simp only [pow_one]
  rw [lintegral_exterior_partition hβ U ⟨x, hx⟩]
  refine tsum_congr fun C => ?_
  rw [setLIntegral_congr_fun (measurable_clusterEvent U x C.val)
    (g := fun _ => ((C.val : Set Site).encard : ℝ≥0∞)) (fun ω hω => by
      change cluster (closeAt U ω) x = (C.val : Set Site) at hω
      simp only [clusterOff_of_notMem hx, hω]),
    setLIntegral_const, mul_comm]

/-- Conditioning on the first root cluster and domain monotonicity for the second factor. -/
theorem excluded_le_product {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (U : Finset Site) (x y : Site) (hx : x ∉ U) (h : ℝ≥0∞ → ℝ≥0∞) (hm : Monotone h) :
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
        ∂percolationMeasure L β) ≤
      offMoment L β U 1 x * ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β := by
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct U x y),
    lintegral_exterior_partition hβ U ⟨x, hx⟩, offMoment_one_eq_tsum hβ U x hx,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun C => ?_
  refine (setIntegral_cluster_le U C x y hx h hm (fun E hE => hcond C.val x E hE)).trans ?_
  rw [mul_assoc]

private theorem upper_lintegral_le {Ω : Type*} [MeasurableSpace Ω] [Preorder Ω]
    {μ ν : Measure Ω} {c : ℝ≥0∞}
    (h : ∀ A : Set Ω, IsUpperSet A → MeasurableSet A → c * μ A ≤ ν A)
    {f : Ω → ℝ≥0∞} (hf : Monotone f) (hm : Measurable f) :
    c * (∫⁻ ω, f ω ∂μ) ≤ ∫⁻ ω, f ω ∂ν := by
  have ht : Antitone (fun t : ℝ => μ {ω | ENNReal.ofReal t ≤ f ω}) :=
    fun _ _ hab => measure_mono fun _ hω => (ENNReal.ofReal_le_ofReal hab).trans hω
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hm.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le ν hm.aemeasurable,
    ← lintegral_const_mul c ht.measurable]
  exact lintegral_mono fun _ => h _ (fun _ _ hab ha => le_trans ha (hf hab))
    (measurableSet_le measurable_const hm)

theorem harris_lintegral_pair (L : ℕ) (β : ℝ≥0) {f g : (Bond → Bool) → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g) :
    (∫⁻ ω, f ω ∂percolationMeasure L β) * (∫⁻ ω, g ω ∂percolationMeasure L β) ≤
      ∫⁻ ω, f ω * g ω ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  change (∫⁻ ω, f ω ∂μ) * (∫⁻ ω, g ω ∂μ) ≤ ∫⁻ ω, (f * g) ω ∂μ
  rw [← lintegral_withDensity_eq_lintegral_mul μ hmf hmg]
  refine upper_lintegral_le ?_ hg hmg
  intro A hA hmA
  rw [withDensity_apply _ hmA, mul_comm]
  refine upper_lintegral_le ?_ hf hmf
  intro B hB hmB
  rw [Measure.restrict_apply hmB, Set.inter_comm]
  have h := percolationMeasure_harris_events L β hA hB hmA hmB
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top μ A)
    (measure_ne_top μ B)) (measure_ne_top μ (A ∩ B))).mp
  rw [ENNReal.toReal_mul]
  exact h

theorem volume_mono (U : Finset Site) (y : Site) :
    Monotone fun ω : Config => ((clusterOff U ω y).encard : ℝ≥0∞) := by
  intro ω ω' hω
  by_cases hy : y ∈ U
  · simp only [clusterOff_of_mem hy]
    exact le_rfl
  · simp only [clusterOff_of_notMem hy]
    exact ENat.toENNReal_le.mpr (Set.encard_le_encard (monotone_clusterOff U y hω))

theorem measurable_volume (U : Finset Site) (y : Site) :
    Measurable fun ω : Config => ((clusterOff U ω y).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U y)

theorem clusterOff_eq_of_mem {U : Finset Site} {x y : Site} (hx : x ∉ U) (hy : y ∉ U)
    {ω : Config} (h : y ∈ clusterOff U ω x) : clusterOff U ω y = clusterOff U ω x := by
  rw [clusterOff_of_notMem hx] at h ⊢
  rw [clusterOff_of_notMem hy]
  exact cluster_eq_of_mem h

theorem same_set_eq {U : Finset Site} {x y : Site} (hx : x ∉ U) (hy : y ∉ U) :
    {ω : Config | clusterOff U ω x ≠ clusterOff U ω y}ᶜ = {ω | y ∈ clusterOff U ω x} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  constructor
  · intro h
    rw [h, clusterOff_of_notMem hy]
    exact mem_cluster_self _ y
  · intro h
    exact (clusterOff_eq_of_mem hx hy h).symm

theorem hcap_mono (c : ℝ≥0∞) : Monotone fun a : ℝ≥0∞ => a * min a c :=
  fun _ _ hab => mul_le_mul' hab (min_le_min_right c hab)

theorem htail_mono (c : ℝ≥0∞) : Monotone fun a : ℝ≥0∞ => a * (a - c) :=
  fun _ _ hab => mul_le_mul' hab (tsub_le_tsub_right hab c)

theorem sq_split (c a : ℝ≥0∞) : a ^ 2 = a * min a c + a * (a - c) := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h]
    simp [sq]
  · rw [min_eq_right h, ← mul_add, add_tsub_cancel_of_le h, sq]

/-- Finiteness of the lintegral of a test dominated by a multiple of the volume. -/
theorem lintegral_lt_top_of_le_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (y : Site)
    (h : ℝ≥0∞ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hh : ∀ a, h a ≤ c * a) :
    ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β < ⊤ := by
  have h1 : ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β ≤
      c * offMoment L β U 1 y := by
    unfold offMoment
    rw [← lintegral_const_mul' _ _ hc]
    exact lintegral_mono fun ω => by simpa only [pow_one] using hh _
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top hc.lt_top (Auxiliary47.offMoment_lt_top hβ U 1 y))

theorem lintegral_lt_top_of_le_sq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (y : Site)
    (h : ℝ≥0∞ → ℝ≥0∞) (hh : ∀ a, h a ≤ a ^ 2) :
    ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ => hh _) (Auxiliary47.offMoment_lt_top hβ U 2 y)

/-- Nonnegativity of the exterior deficit of an increasing test. -/
theorem deficit_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (U : Finset Site) (x y : Site) (hx : x ∉ U) (h : ℝ≥0∞ → ℝ≥0∞) (hm : Monotone h)
    (hH : ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β < ⊤) :
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
        ∂percolationMeasure L β) < ⊤ ∧
    0 ≤ (offMoment L β U 1 x).toReal *
        (∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β).toReal -
      (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β).toReal := by
  have hle := excluded_le_product hβ hcond U x y hx h hm
  have hprod : offMoment L β U 1 x *
      ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ :=
    (ENNReal.mul_lt_top (Auxiliary47.offMoment_lt_top hβ U 1 x) hH).ne
  refine ⟨lt_of_le_of_lt hle hprod.lt_top, sub_nonneg.2 ?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hprod hle

/-- The deficit is at most the same-cluster term (Harris). -/
theorem deficit_le_same {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x y : Site) (hx : x ∉ U) (hy : y ∉ U) (h : ℝ≥0∞ → ℝ≥0∞)
    (hm : Monotone h) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hh : ∀ a, h a ≤ c * a)
    (hJ : (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β) ≠ ⊤) :
    (offMoment L β U 1 x).toReal *
        (∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂percolationMeasure L β).toReal -
      (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β).toReal ≤
    (∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω x).encard : ℝ≥0∞)
          ∂percolationMeasure L β).toReal := by
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  have hhm : Measurable h := hm.measurable
  have hSm := Auxiliary47.measurable_off_distinct U x y
  have hHar := harris_lintegral_pair L β (f := fun ω => ((clusterOff U ω x).encard : ℝ≥0∞))
    (g := fun ω => h ((clusterOff U ω y).encard : ℝ≥0∞)) (volume_mono U x)
    (fun _ _ hab => hm (volume_mono U y hab)) (measurable_volume U x)
    (measurable_volume_comp h hhm U y)
  have hsplit := lintegral_add_compl (μ := μ)
    (fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞)) hSm
  rw [same_set_eq hx hy] at hsplit
  have hsame : (∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞) ∂μ) =
      ∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ := by
    have hmeas : MeasurableSet {ω : Config | y ∈ clusterOff U ω x} :=
      (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
    refine setLIntegral_congr_fun hmeas fun ω hω => ?_
    rw [clusterOff_eq_of_mem hx hy hω]
  rw [hsame] at hsplit
  have hI : (∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ) ≠ ⊤ := by
    have hmeas : MeasurableSet {ω : Config | y ∈ clusterOff U ω x} :=
      (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
    refine ne_top_of_le_ne_top (b := c * offMoment L β U 2 x) (ENNReal.mul_ne_top hc
      (Auxiliary47.offMoment_lt_top hβ U 2 x).ne) ?_
    unfold offMoment
    rw [← lintegral_const_mul' _ _ hc]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ω => ?_)
    calc _ ≤ ((clusterOff U ω x).encard : ℝ≥0∞) * (c * ((clusterOff U ω x).encard : ℝ≥0∞)) :=
          mul_le_mul' le_rfl (hh _)
      _ = _ := by ring
  have hmH : offMoment L β U 1 x = ∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ := by
    simp only [offMoment, pow_one, hμ]
  have h1 : offMoment L β U 1 x * ∫⁻ ω, h ((clusterOff U ω y).encard : ℝ≥0∞) ∂μ ≤
      (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω y).encard : ℝ≥0∞) ∂μ) +
      ∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * h ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ := by
    rw [hsplit, hmH]
    exact hHar
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hJ, hI⟩) h1
  rw [ENNReal.toReal_add hJ hI, ENNReal.toReal_mul] at h2
  linarith

end Auxiliary701

end Z6
