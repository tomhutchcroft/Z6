module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Coupling the pivotal and volume marks
Condition the two-time law in each direction. For each endpoint the earlier connection requires
all terminal pivotal bonds to be open at the earlier time. The test may depend on the full
terminal configuration. Conversely, conditioning on the early cluster gives the seed law, hence a
density estimate for tests of that cluster.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

namespace Auxiliary624
open Auxiliary218 (supC)
abbrev Cfg := Bond → Bool
abbrev Sample := Cfg × Cfg

private theorem seedConfig_empty (ω r : Bond → Bool) : seedConfig ∅ ω r = ω := by
  classical
  funext e
  simp [seedConfig]

private theorem measurable_later (A : Finset Site) : Measurable (Auxiliary52.later A) := by
  change Measurable (fun q : Sample => ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
  simpa only [seedConfig_empty] using Auxiliary59.measurable_merged A ∅

private abbrev atom (A : Finset Site) : Set (Bond → Bool) :=
  {ω | cluster ω 0 = (A : Set Site)}

private noncomputable abbrev coupledLaw (L : ℕ) (s t : ℝ≥0) : Measure Sample :=
  (percolationMeasure L s).prod (percolationMeasure L (t - s))

private theorem superposed_measurable : Measurable (fun q : Sample => fun e : Bond => q.1 e || q.2 e) := by
  refine measurable_pi_iff.mpr fun e => ?_
  fun_prop

private theorem innerSeedEdges_self (A : Finset Site) :
    Auxiliary59.innerSeedEdges A A = Auxiliary59.innerSeedEdges A ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    change ((∀ z ∈ s(a, b), z ∈ A) ∨ (∀ z ∈ s(a, b), z ∈ A)) ↔
      (∀ z ∈ s(a, b), z ∈ A) ∨ (∀ z ∈ s(a, b), z ∈ (∅ : Finset Site))
    rw [or_self]
    exact ⟨Or.inl, fun h => h.elim id fun he =>
      (Finset.notMem_empty a (he a (Sym2.mem_mk_left a b))).elim⟩

/-- Given the earlier origin cluster, superposition has the wired seed's later cluster law. -/
private theorem conditioned_later_law (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (A : Finset Site) (hA : (0 : Site) ∈ A) :
    ((coupledLaw L s t).restrict (atom A ×ˢ univ)).map
        (fun q : Sample => cluster ((fun e => q.1 e || q.2 e)) 0) =
      percolationMeasure L s (atom A) • (Auxiliary52.seedLaw L s t).map (Auxiliary52.later A) := by
  classical
  let μA := (coupledLaw L s t).restrict (atom A ×ˢ univ)
  let wire := fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A A) (closeAt A q.1) q.2
  have hm : Measurable wire := (Auxiliary59.measurable_forcedUnion _).comp
    (((measurable_closeAt A).comp measurable_fst).prodMk measurable_snd)
  have hcfg : μA.map wire =
      percolationMeasure L s (atom A) • (Auxiliary52.seedLaw L s t).map
        (fun q : Sample => seedConfig A q.1 q.2) := by
    have ha := Auxiliary59.pair_cluster_conditioned_exterior_product L s (t - s) A A 0 0 hA hA
    have hb := Auxiliary59.masked_seed_law L s t hst A A
    have hc := Auxiliary59.double_seed_law L t (t - s) A ∅ (by simp)
    simp only [and_self, Finset.union_idempotent] at ha
    simp only [Finset.union_idempotent, innerSeedEdges_self] at hb
    simp only [Finset.union_empty, seedConfig_empty] at hc
    change μA.map ((fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A A) q.1 q.2) ∘
      Prod.map (closeAt A) id) = _
    rw [← Measure.map_map (Auxiliary59.measurable_forcedUnion _)
      ((measurable_closeAt A).prodMap measurable_id)]
    rw [ha, Measure.map_smul _ (Auxiliary59.measurable_forcedUnion _).aemeasurable,
      innerSeedEdges_self, hb, hc]
  have heq : (fun q : Sample => cluster ((fun e => q.1 e || q.2 e)) 0) =ᵐ[μA]
      fun q => cluster (wire q) 0 := by
    filter_upwards [ae_restrict_mem ((measurableSet_cluster_eq 0 A).prod MeasurableSet.univ)] with q hq
    simpa only [wire, Finset.union_idempotent] using
      Auxiliary59.full_cluster_eq_wired q.1 q.2 A A 0 0 0 hq.1 hq.1
  rw [Measure.map_congr heq]
  change μA.map ((fun ω => cluster ω 0) ∘ wire) = _
  rw [← Measure.map_map (Bridge.measurable_cluster 0) hm, hcfg,
    Measure.map_smul _ (Bridge.measurable_cluster 0).aemeasurable,
    Measure.map_map (Bridge.measurable_cluster 0) (Auxiliary59.measurable_seedConfig A)]
  congr 2
  funext q
  simpa only [Function.comp_apply, Auxiliary52.later, seedConfig_empty] using
    (Auxiliary59.merged_eq_cluster A ∅ q.1 q.2 hA).symm

private def opened (F : Finset Bond) : Set Cfg := {ω | ∀ e ∈ F, ω e = true}

private lemma open_meas (F : Finset Bond) : MeasurableSet (opened F) := by
  simp only [opened, Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply e : Measurable fun ω : Cfg => ω e) (measurableSet_singleton true)

private lemma open_ind (L : ℕ) (b : ℝ≥0) (F : Finset Bond) {S : Set Cfg}
    (hm : MeasurableSet S) (h : ∀ ω ω' : Cfg, (∀ e ∉ F, ω e = ω' e) → (ω ∈ S ↔ ω' ∈ S)) :
    percolationMeasure L b (opened F ∩ S) =
    percolationMeasure L b (opened F) * percolationMeasure L b S :=
  Auxiliary218.indep_percolation L b (disjoint_compl_right (α := Set Bond) (a := ↑F)) (open_meas F)
    hm (fun _ _ he => forall_congr' fun e => forall_congr' fun h => by rw [he e h]) h

private lemma open_ratio {L : ℕ} {s t : ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    (F : Finset Bond) : percolationMeasure L s (opened F) =
      ENNReal.ofReal q ^ F.card * percolationMeasure L t (opened F) := by
  induction F using Finset.induction_on with
  | empty => simp [opened]
  | @insert e F he ih =>
    have step (b : ℝ≥0) : percolationMeasure L b (opened (insert e F)) =
        percolationMeasure L b (opened F) *
          ENNReal.ofReal (1 - Real.exp (-((b : ℝ) * bondRate L e))) := by
      rw [show opened (insert e F) = opened F ∩ {ω | ω e = true} by ext; simp [opened, and_comm],
        open_ind L b F (S := {ω | ω e = true}) ((measurable_pi_apply e : Measurable fun ω : Cfg => ω e) (measurableSet_singleton true))
          (fun _ _ h => by simp only [mem_ofPred_eq, h e he]), Auxiliary218.percolation_eval_true]
    rw [step, ih, step, Finset.card_insert_of_notMem he, pow_succ]
    rcases Auxiliary218.bondRate_cases L e with h|h
    · simp [h]
    rw [h, hp, mul_comm _ q, ENNReal.ofReal_mul hq]; ring

private lemma force_integral (L : ℕ) (b : ℝ≥0) (F : Finset Bond) (f : Cfg → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ ω in opened F, f ω ∂percolationMeasure L b) =
    percolationMeasure L b (opened F) * ∫⁻ ω, f (fun e => if e ∈ F then true else ω e)
      ∂percolationMeasure L b := by
  let g : Cfg → Cfg := fun ω e => if e ∈ F then true else ω e
  have hg : Measurable g := measurable_pi_iff.mpr fun e => by
    by_cases he : e ∈ F <;> simp [g, he, measurable_pi_apply]
  have h := Auxiliary59.map_restrict_of_indep (percolationMeasure L b) (opened F) g hg fun S hS =>
    open_ind L b F (hg hS) fun ω ω' he => by
      have eq : g ω = g ω' := by funext e; by_cases h : e ∈ F <;> simp [g,h,he]
      simp only [mem_preimage, eq]
  rw [← lintegral_map hf hg, ← smul_eq_mul, ← lintegral_smul_measure, ← h, lintegral_map hf hg]
  refine lintegral_congr_ae ((ae_restrict_mem (open_meas F)).mono fun ω hw => congrArg f ?_)
  funext e
  exact (ite_eq_right_iff.mpr fun he => (hw e he).symm).symm

variable {L : ℕ} {s t : ℝ≥0} {q : ℝ}

private lemma late (L : ℕ) (hst : s ≤ t) :
    MeasurePreserving supC (coupledLaw L s t) (percolationMeasure L t) :=
  ⟨superposed_measurable, Auxiliary59.superposition_law L s t hst⟩

-- Force the bonds in F open before testing the terminal configuration.
-- The remaining random bonds are independent of the earlier states in F.
private lemma survive (hst : s ≤ t) (hq : 0 ≤ q)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    (F : Finset Bond) {f : Cfg → ℝ≥0∞} (hf : Measurable f) (hz : ∀ ω ∉ opened F, f ω = 0) :
    (∫⁻ p, (opened F).indicator (fun _ => f (supC p)) p.1 ∂coupledLaw L s t) =
      ∫⁻ ω, ENNReal.ofReal q ^ F.card * f ω ∂percolationMeasure L t := by
  have hm : Measurable (fun p : Sample => supC p) := superposed_measurable
  have hg : Measurable (fun ω : Cfg => fun e => if e ∈ F then true else ω e) :=
    measurable_pi_iff.mpr fun e => by by_cases he : e ∈ F <;> simp [he, measurable_pi_apply]
  have hf' : (∫⁻ ω, f ω ∂percolationMeasure L t) =
      ∫⁻ ω in opened F, f ω ∂percolationMeasure L t := by
    rw [← lintegral_indicator (open_meas F)]
    exact lintegral_congr fun ω => by by_cases h : ω ∈ opened F <;> simp [h,hz]
  simp only [Set.indicator_apply]
  rw [lintegral_const_mul _ hf, hf', force_integral _ _ _ _ hf, ← mul_assoc,
    ← open_ratio hq hp]
  erw [← (late L hst).lintegral_comp (hf.comp hg),
    lintegral_prod_symm _ ((hf.comp hg).comp hm).aemeasurable,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  erw [lintegral_prod_symm _ (Measurable.ite (measurable_fst (open_meas F))
    (hf.comp hm) (measurable_const (a := (0 : ℝ≥0∞)))).aemeasurable]
  refine lintegral_congr fun r => ?_
  change (∫⁻ ω, (opened F).indicator (fun ω => f (supC (ω,r))) ω ∂_) = _
  rw [lintegral_indicator (open_meas F), force_integral L s F (fun ω => f (supC (ω,r)))
    (hf.comp (hm.comp measurable_prodMk_right))]
  congr 1
  refine lintegral_congr fun ω => congrArg f ?_
  funext e
  by_cases he : e ∈ F <;> simp [supC,he]

private def event (x : Site) (F : Finset Bond) : Set Cfg :=
  {ω | x ∈ cluster ω 0 ∧ pivotalBonds ω 0 x = F}

private lemma event_meas (x : Site) (F : Finset Bond) : MeasurableSet (event x F) := by
  have hp : Measurable fun ω => pivotalBonds ω 0 x := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    have h := Auxiliary218.measurableSet_mem_cluster' x 0
    exact ((measurable_pi_apply e : Measurable fun ω : Cfg => ω e) (measurableSet_singleton true)).inter
      (h.inter (h.preimage (show Measurable (fun ω : Cfg => Function.update ω e false) by fun_prop)).compl)
  exact (Auxiliary218.measurableSet_mem_cluster' x 0).inter (hp (measurableSet_singleton (F : Set Bond)))

private lemma earlier_le (p : Sample) : p.1 ≤ supC p :=
  fun e => Bool.le_iff_imp.mpr fun he => by simp [supC, he]

private lemma bound_site (hst : s ≤ t) (hq : 0 ≤ q)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    {f : Cfg → ℝ≥0∞} (hf : Measurable f) (x : Site) :
    (∫⁻ p, if x ∈ cluster p.1 0 then f (supC p) else 0 ∂coupledLaw L s t) ≤
      ∫⁻ ω, if x ∈ cluster ω 0 then ENNReal.ofReal q ^ pivotalDist ω 0 x * f ω else 0
        ∂percolationMeasure L t := by
  let g (F : Finset Bond) := (event x F).indicator f
  have gm (F) : Measurable (g F) := hf.indicator (event_meas x F)
  let u (F : Finset Bond) (p : Sample) := (opened F).indicator (fun _ => g F (supC p)) p.1
  have um (F) : Measurable (u F) :=
    ((gm F).comp (late L hst).measurable).ite (measurable_fst (open_meas F)) measurable_const
  have hu (F) := survive hst hq hp F (gm F) (fun ω h => Set.indicator_of_notMem
    (show ω ∉ event x F from fun he => h fun e he' =>
      (show e ∈ pivotalBonds ω 0 x from he.2.symm ▸ he').1) f)
  calc
    _ ≤ ∫⁻ p, ∑' F, u F p ∂coupledLaw L s t := by
      apply lintegral_mono
      intro p
      dsimp only
      split_ifs with hx
      · have hy := cluster_mono (earlier_le p) 0 hx
        let F := (pivotalBonds_finite hy).toFinset
        have he : supC p ∈ event x F := ⟨hy, (Set.Finite.coe_toFinset _).symm⟩
        have ho : p.1 ∈ opened F := fun e he' =>
          (pivotalBonds_antitone (earlier_le p) hx ((Set.Finite.mem_toFinset _).mp he')).1
        exact le_trans (le_of_eq (show f (supC p) = u F p by simp [u,g,he,ho]))
          (le_tsum (fun i => u i p) F)
      · exact zero_le
    _ = _ := by
      rw [lintegral_tsum fun i => (um i).aemeasurable]
      unfold u
      simp_rw [hu]
      rw [← lintegral_tsum (f := fun (i : Finset Bond) ω => ENNReal.ofReal q ^ i.card * g i ω)
        (fun i : Finset Bond => (measurable_const.mul (gm i)).aemeasurable)]
      refine lintegral_congr fun ω => ?_
      by_cases hx : x ∈ cluster ω 0
      · let F := (pivotalBonds_finite hx).toFinset
        have he : ω ∈ event x F := ⟨hx, (Set.Finite.coe_toFinset _).symm⟩
        rw [tsum_eq_single F, ite_eq_left hx, pivotalDist, he.2, Set.ncard_coe_finset]
        · simp [g,he]
        intro G hG
        have hs : ω ∉ event x G := fun h => hG (Finset.coe_inj.mp (h.2.symm.trans he.2))
        simp [g, hs]
      · simp [g,event,hx]

noncomputable abbrev mass (ω : Cfg) := ((cluster ω 0).encard : ℝ≥0∞).toReal
noncomputable abbrev weight (q : ℝ) (ω : Cfg) := ∑' x : cluster ω 0, q ^ pivotalDist ω 0 x

lemma mass_meas : Measurable mass := measurable_encard_cluster.ennreal_toReal

lemma test_meas (g : ℕ → ℝ) : Measurable fun ω : Cfg =>
    ∑' x : cluster ω 0, g (pivotalDist ω 0 x) := by
  have h (ω : Cfg) := tsum_subtype (cluster ω 0) (fun x => g (pivotalDist ω 0 x))
  simp_rw [h, Set.indicator_apply]
  exact Measurable.tsum fun x => Measurable.ite (Auxiliary218.measurableSet_mem_cluster' x 0)
    (Measurable.of_discrete.comp (Auxiliary107.pivotalDist_measurable 0 x)) measurable_const

lemma sum_one {ω : Cfg} (h : (cluster ω 0).Finite) :
    (∑' _x : cluster ω 0, (1 : ℝ)) = mass ω := by
  let := h.fintype
  have e := congrArg ENNReal.toReal (ENNReal.tsum_set_one (cluster ω 0))
  simpa [tsum_fintype, mass] using e

private lemma sum_bound (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hq : 0 ≤ q)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    {f : Cfg → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω => weight q ω * f ω) (percolationMeasure L t)) :
    (∫ p, mass p.1 * f (supC p) ∂coupledLaw L s t) ≤
      ∫ ω, weight q ω * f ω ∂percolationMeasure L t := by
  have hm : Measurable (fun p : Sample => mass p.1 * f (supC p)) :=
    (mass_meas.comp measurable_fst).mul (hf.comp Auxiliary218.measurable_supC)
  have hn (ω) : 0 ≤ weight q ω := tsum_nonneg fun _ => pow_nonneg hq _
  have hnn : 0 ≤ᵐ[percolationMeasure L t] fun ω => weight q ω * f ω :=
    ae_of_all _ fun ω => mul_nonneg (hn ω) (hf0 ω)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => mul_nonneg
      ENNReal.toReal_nonneg (hf0 (supC p))) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn hi.1]
  apply ENNReal.toReal_mono (by rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]; finiteness)
  let g (ω : Cfg) := ENNReal.ofReal (f ω)
  have gm : Measurable g := hf.ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ∑' x : Site, if x ∈ cluster p.1 0 then g (supC p) else 0 ∂coupledLaw L s t := by
      refine lintegral_mono fun p => ?_
      dsimp only
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply le_trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_toReal_le (a := ((cluster p.1 0).encard : ℝ≥0∞)))
        (show 0 ≤ g (supC p) from bot_le))
      rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right,
        tsum_subtype _ (fun _ => (1 : ℝ≥0∞) * g (supC p))]
      simp [Set.indicator_apply]
    _ ≤ ∫⁻ ω, ∑' x : Site, if x ∈ cluster ω 0 then ENNReal.ofReal q ^ pivotalDist ω 0 x * g ω
        else 0 ∂percolationMeasure L t := by
      rw [lintegral_tsum, lintegral_tsum]
      · exact tsum_le_tsum fun x => bound_site hst hq hp gm x
      · intro x
        exact (Measurable.ite (Auxiliary218.measurableSet_mem_cluster' x 0)
          ((measurable_const.pow (Auxiliary107.pivotalDist_measurable 0 x)).mul gm) measurable_const).aemeasurable
      · intro x
        exact (Measurable.ite (measurable_fst (Auxiliary218.measurableSet_mem_cluster' x 0))
          (gm.comp Auxiliary218.measurable_supC) measurable_const).aemeasurable
    _ = _ := by
      refine lintegral_congr_ae ((Auxiliary257.ae_cluster_finite ht).mono fun ω hω => ?_)
      let := hω.fintype
      dsimp only
      rw [ENNReal.ofReal_mul (hn ω), weight, ENNReal.ofReal_tsum_of_nonneg
        (fun _ => pow_nonneg hq _) (hasSum_fintype _ |>.summable), ← ENNReal.tsum_mul_right,
        tsum_subtype _ (fun x => ENNReal.ofReal (q ^ pivotalDist ω 0 x) * g ω)]
      simp only [Set.indicator_apply, ENNReal.ofReal_pow hq, g]
-- Split into the atoms of the earlier cluster to identify the density D.
private lemma transport (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    (∫⁻ p, Auxiliary52.mass (cluster (supC p) 0) * F (cluster p.1 0) ∂coupledLaw L s t) /
      susceptibility L t =
    volumeBiased L s (fun A => finLift (seedSpatialMoment L s t 0) A * F A) := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  rw [volumeBiased_eq_tsum hs]
  let μ := coupledLaw L s t
  let E (A : Finset Site) : Set Sample := atom A ×ˢ univ
  have hE (A : Finset Site) : MeasurableSet (E A) :=
    (measurableSet_cluster_eq 0 A).prod MeasurableSet.univ
  have hd : Pairwise (Function.onFun Disjoint E) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ ha hb => h (Finset.coe_inj.mp (ha.1.symm.trans hb.1))
  have hc : (⋃ A, E A) =ᵐ[μ] (univ : Set Sample) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (t-s))).ae
      (Auxiliary257.ae_cluster_finite hs)] with p hp
    obtain ⟨A,hA⟩ := hp.exists_finset_coe
    exact iff_of_true (Set.mem_iUnion.mpr ⟨A,hA.symm, trivial⟩) trivial
  rw [← Measure.restrict_univ (μ := coupledLaw L s t), ← Measure.restrict_congr_set hc,
    lintegral_iUnion hE hd, div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases hA : (0 : Site) ∈ A
  · have hf : Measurable (fun p : Sample => cluster (supC p) 0) :=
      (Bridge.measurable_cluster 0).comp Auxiliary218.measurable_supC
    have he : (∫⁻ p in E A, Auxiliary52.mass (cluster (supC p) 0) * F (cluster p.1 0) ∂μ) =
        (∫⁻ p in E A, Auxiliary52.mass (cluster (supC p) 0) ∂μ) * F A := by
      erw [← lintegral_mul_const _ (Bridge.measurable_coe_encard.comp hf)]
      exact lintegral_congr_ae ((ae_restrict_mem (hE A)).mono fun p hp => by
        simp only [Function.comp_apply, Auxiliary52.mass, show cluster p.1 0 = (A : Set Site) from hp.1])
    have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0,hA⟩).ne'
    have ht0 := (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
    have hs0 := (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
    rw [he, ← lintegral_map Bridge.measurable_coe_encard hf]
    unfold μ E supC
    rw [conditioned_later_law L hst A hA, lintegral_smul_measure, smul_eq_mul,
      lintegral_map Bridge.measurable_coe_encard (measurable_later A),
      finLift_coe, ← Auxiliary52.posOp_one L s t ⟨0,hA⟩, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe]
    simp only [Auxiliary52.posOp, Pi.one_apply, mul_one, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl ht0) (Or.inr ha)]
    nth_rw 1 [← one_mul ((percolationMeasure L s) (atom A)),
      ← ENNReal.mul_inv_cancel ha (ENNReal.natCast_ne_top _)]
    nth_rw 1 [← one_mul ((percolationMeasure L s) (atom A)),
      ← ENNReal.mul_inv_cancel hs0 (susceptibility_lt_top hs).ne]
    simp only [Auxiliary52.mass, atom]
    ring
  · have hnone : atom A = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
      hA (show (0 : Site) ∈ (A : Set Site) from
        (show cluster ω 0 = (A : Set Site) from hω) ▸ mem_cluster_self ω 0)
    simp [E, hnone]

private lemma vb_mono (hs : (s : ℝ≥0∞) < criticalIntensity L) {f g : Set Site → ℝ≥0∞}
    (h : ∀ A : Finset Site, A.Nonempty → f A ≤ g A) :
    volumeBiased L s f ≤ volumeBiased L s g := by
  unfold volumeBiased
  gcongr ?_ / _
  refine lintegral_mono_ae ((Auxiliary257.ae_cluster_finite hs).mono fun ω hω => ?_)
  have h0 := mem_cluster_self ω 0
  obtain ⟨A,hA⟩ := hω.exists_finset_coe
  rw [← hA] at h0 ⊢
  exact mul_le_mul_right (h A ⟨0,h0⟩) _

private lemma density (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {ε : ℝ} (he : 0 ≤ ε)
    (hD : eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) p.1)
      1 (rootedLaw L s) ≤ ENNReal.ofReal ε) (f : Set Site → ℝ≥0∞) (hf : ∀ A, f A ≤ 1) :
    |(volumeBiased L s (fun A => finLift (seedSpatialMoment L s t 0) A * f A)).toReal -
      (volumeBiased L s f).toReal| ≤ ε := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  let d := seedSpatialMoment L s t 0
  let e (A : Set Site) := ‖finLift (fun B => (d B).toReal - 1) A‖ₑ
  have hE : volumeBiased L s e ≤ ENNReal.ofReal ε := by
    rw [← Auxiliary257.lintegral_fst_rootedLaw hs]
    rwa [eLpNorm_one_eq_lintegral_eNorm (Auxiliary257.aemeasurable_rootedLaw _ _ _).aestronglyMeasurable] at hD
  have hd (A : Finset Site) (ha : A.Nonempty) :
      finLift d A * f A ≤ f A + e A ∧ f A ≤ finLift d A * f A + e A := by
    have hfin : d A ≠ ⊤ := by unfold d; rw [← Auxiliary52.row_total L s t ha]; exact Auxiliary52.row_finite hs ht ha
    have hf' : f A ≠ ⊤ := (lt_of_le_of_lt (hf A) (by simp)).ne
    simp only [e, finLift_coe, ← ofReal_norm, Real.norm_eq_abs]
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (hf A)
    rw [ENNReal.toReal_one] at h
    apply And.intro <;> apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp <;>
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)] <;>
      nlinarith [abs_le.mp (le_refl |(d A).toReal-1|), ENNReal.toReal_nonneg (a := f A),
        mul_le_of_le_one_right (abs_nonneg ((d A).toReal-1)) h]
  have hu := vb_mono hs (f := fun A => finLift d A * f A) (g := fun A => f A + e A) (fun A ha => (hd A ha).1)
  have hl := vb_mono hs (g := fun A => finLift d A * f A + e A) (f := f) (fun A ha => (hd A ha).2)
  rw [Auxiliary2967.vb_add hs] at hu hl
  have hft : volumeBiased L s f ≤ 1 := (vb_mono hs (f := f) (g := fun _ => 1) (fun A _ => hf A)).trans_eq (Auxiliary2967.vb_one hs)
  have hft' : volumeBiased L s f ≠ ⊤ := (hft.trans_lt (by simp)).ne
  have het := (hE.trans_lt ENNReal.ofReal_lt_top).ne
  have hdt := (hu.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hft',
    lt_top_iff_ne_top.mpr het⟩)).ne
  replace hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hft',het⟩) hu
  replace hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt,het⟩) hl
  replace hE := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal he] at hE
  rw [ENNReal.toReal_add hft' het] at hu
  rw [ENNReal.toReal_add hdt het] at hl
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma ratio {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Cfg}
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hw : MeasurePreserving W μ (percolationMeasure L t)) {f : Ω → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    ((∫⁻ x, Auxiliary52.mass (cluster (W x) 0) * ENNReal.ofReal (f x) ∂μ) / susceptibility L t).toReal =
    (∫ x, mass (W x) * f x ∂μ) / chiReal L t := by
  rw [ENNReal.toReal_div, chiReal_coe, ← integral_toReal (f := fun x => Auxiliary52.mass (cluster (W x) 0) * ENNReal.ofReal (f x))
    (((measurable_encard_cluster.comp hw.measurable).mul hf.ennreal_ofReal).aemeasurable)]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _), mass, Auxiliary52.mass]
  filter_upwards [hw.quasiMeasurePreserving.ae (ae_encard_cluster_ne_top ht)] with x hx
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hx) ENNReal.ofReal_lt_top

lemma moments (ht : (t : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    let Z := normalizedVolume L t
    let m := fun ω => mass ω * Z (cluster ω 0) ^ k
    Integrable m (percolationMeasure L t) ∧
    (∫ ω, m ω ∂percolationMeasure L t) / chiReal L t =
      (volumeBiased L t fun A => ENNReal.ofReal (Z A) ^ k).toReal := by
  have hz := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hn (A) : 0 ≤ normalizedVolume L t A := div_nonneg ENNReal.toReal_nonneg hz.le
  constructor
  · have hfin := (integrable_toReal_iff
      (measurable_encard_cluster.pow_const (k+1)).aemeasurable
      ((ae_encard_cluster_ne_top ht).mono fun _ h => ENNReal.pow_ne_top h)).mpr
      (volumeMoment_lt_top ht (k+1)).ne
    simpa only [mass, normalizedVolume, ENNReal.toReal_mul, ENNReal.toReal_pow, pow_succ', div_pow, mul_div_assoc]
      using hfin.div_const (zetaReal L t ^ k)
  · simp_rw [← ENNReal.ofReal_pow (hn _)]
    exact (ratio ht (MeasurePreserving.id _) ((mass_meas.div_const _).pow_const k)
      (fun _ => pow_nonneg (hn _) k)).symm

lemma mass_int (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    Integrable mass (percolationMeasure L t) ∧ (∫ ω, mass ω ∂percolationMeasure L t) = chiReal L t :=
  ⟨(integrable_toReal_iff measurable_encard_cluster.aemeasurable
    (ae_encard_cluster_ne_top ht)).mpr (susceptibility_lt_top ht).ne,
   (integral_toReal measurable_encard_cluster.aemeasurable
    ((ae_encard_cluster_ne_top ht).mono fun _ h => lt_top_iff_ne_top.mpr h)).trans (chiReal_coe _ _).symm⟩

private lemma pull {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Cfg}
    (hw : MeasurePreserving W μ (percolationMeasure L t)) {f : Cfg → ℝ} (hf : Measurable f) :
    (∫ x, f (W x) ∂μ) = ∫ ω, f ω ∂percolationMeasure L t :=
  (integral_map hw.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [hw.map_eq])

private lemma clip_test {r : ℝ} (hr : 0 < r) (X V M Z : Sample → ℝ)
    {μ : Measure Sample} (hi : Integrable X μ) (hv : Measurable V)
    (hp : ∀ᵐ p ∂μ, X p ∈ Icc 0 (M p) ∧ V p ∈ Icc 0 (Z p))
    (h1 : Integrable (fun p => M p * Z p) μ)
    (h3 : Integrable (fun p => M p * Z p ^ 3) μ) :
    |r * (∫ p, X p * V p ∂μ) - (∫ p, X p * min (r * V p) 1 ∂μ)| ≤
      r ^ 3 * ∫ p, M p * Z p ^ 3 ∂μ := by
  have hi' : Integrable (fun p => X p * V p) μ := h1.mono'
    (hi.1.mul hv.aestronglyMeasurable) (hp.mono fun p h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.1.1 h.2.1)]
      exact mul_le_mul h.1.2 h.2.2 h.2.1 (h.1.1.trans h.1.2))
  have hi'' := hi.mul_bdd (c := 1) (g := fun p => min (r * V p) 1)
    ((measurable_const.mul hv).min measurable_const :
      Measurable fun p => min (r * V p) 1).aestronglyMeasurable
    (hp.mono fun p h => by rw [Real.norm_eq_abs, abs_of_nonneg
      (le_min (mul_nonneg hr.le h.2.1) zero_le_one)]; exact min_le_right _ _)
  rw [← integral_const_mul, ← integral_sub (hi'.const_mul r) hi'', ← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae ((hi'.const_mul r).sub hi'').abs (h3.const_mul _)
  filter_upwards [hp] with p h
  obtain ⟨⟨hx,hxm⟩,hy,hv⟩ := h
  rw [Pi.sub_apply, mul_left_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hx (sub_nonneg.mpr (min_le_left _ _))),
    mul_left_comm (r ^ 3), ← mul_pow]
  apply mul_le_mul hxm _ (sub_nonneg.mpr (min_le_left _ _)) (hx.trans hxm)
  rcases le_total (r * V p) 1 with h|h
  · rw [min_eq_left h, sub_self]; exact pow_nonneg (mul_nonneg hr.le (hy.trans hv)) _
  rw [min_eq_right h]
  have hb := mul_le_mul_of_nonneg_left hv hr.le
  exact (sub_le_self _ zero_le_one).trans (hb.trans (le_self_pow₀ (h.trans hb) (by decide)))

private lemma late_test (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hq : 0 ≤ q)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    (hi : Integrable (weight q) (percolationMeasure L t))
    {f : Cfg → ℝ} (hf : Measurable f) (hf' : ∀ ω, f ω ∈ Icc (0:ℝ) 1) :
    |(∫ p, weight q (supC p) * f (supC p) ∂coupledLaw L s t) -
      (∫ p, mass p.1 * f (supC p) ∂coupledLaw L s t)| ≤
    (∫ ω, weight q ω ∂percolationMeasure L t) - chiReal L s := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hw : Measurable (weight q) := test_meas (q ^ ·)
  have hb (ω) : ‖f ω‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (hf' ω).1] using (hf' ω).2
  have hi' := hi.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  have he : MeasurePreserving Prod.fst (coupledLaw L s t) (percolationMeasure L s) :=
    measurePreserving_fst
  have hm := he.integrable_comp_of_integrable (mass_int hs).1
  have hm' := hm.mul_bdd (hf.comp Auxiliary218.measurable_supC).aestronglyMeasurable
    (ae_of_all _ fun p => hb (supC p))
  rw [pull (late L hst) (f := fun ω => weight q ω * f ω) (hw.mul hf),
    abs_of_nonneg (sub_nonneg.mpr (sum_bound hst ht hq hp hf (fun ω => (hf' ω).1) hi'))]
  have h := sum_bound hst ht hq hp (f := fun ω => 1 - f ω) (measurable_const.sub hf)
    (fun ω => sub_nonneg.mpr (hf' ω).2) (by simp only [mul_sub,mul_one]; exact hi.sub hi')
  simp only [mul_sub, mul_one] at h
  erw [integral_sub hm hm', integral_sub hi hi', pull he mass_meas, (mass_int hs).2] at h
  simp only [Function.comp_apply] at h
  linarith

private lemma early_test (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {ε : ℝ} (he : 0 ≤ ε)
    (hD : eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) p.1)
      1 (rootedLaw L s) ≤ ENNReal.ofReal ε)
    {f : Set Site → ℝ} (hf : Measurable f) (hf' : ∀ A, f A ∈ Icc (0:ℝ) 1) :
    |(∫ p, mass (supC p) * f (cluster p.1 0) ∂coupledLaw L s t) / chiReal L t -
      (∫ p, mass p.1 * f (cluster p.1 0) ∂coupledLaw L s t) / chiReal L s| ≤ ε := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have h := density hst ht he hD (fun A => ENNReal.ofReal (f A)) fun A =>
    ENNReal.ofReal_le_one.mpr (hf' A).2
  have hm : Measurable (fun p : Sample => f (cluster p.1 0)) :=
    hf.comp ((Bridge.measurable_cluster 0).comp measurable_fst)
  have hn (p : Sample) := (hf' (cluster p.1 0)).1
  rw [← transport hst ht, volumeBiased] at h
  have hw : MeasurePreserving Prod.fst (coupledLaw L s t) (percolationMeasure L s) :=
    measurePreserving_fst
  rw [← ratio ht (late L hst) hm hn, ← ratio hs hw hm hn,
    hw.lintegral_comp (f := fun ω => Auxiliary52.mass (cluster ω 0) * ENNReal.ofReal (f (cluster ω 0)))
      (measurable_encard_cluster.mul (hf.comp (Bridge.measurable_cluster 0)).ennreal_ofReal)]
  exact h

private lemma chain {r H J S u v w y a b B E D : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hab : a/b ≤ 3) (hB : 0 ≤ B)
    (h1 : |r*H-u| ≤ B) (h2 : |u-v| ≤ D) (h3 : |r*J-v| ≤ B)
    (h4 : |r*J-w| ≤ B) (h5 : |w/a-y/b| ≤ E) (h6 : |r*S-y| ≤ B) :
    |H/a-S/b| ≤ (6*(B/a)+D/a+E)/r := by
  have hbb : B/b ≤ 3*(B/a) := by
    rw [show B/b = a/b*(B/a) by field_simp]
    gcongr
  have div {x y d : ℝ} (h : |x-y| ≤ d) (z : ℝ) (hz : 0 < z) :
      |x/z-y/z| ≤ d/z := by rw [← sub_div, abs_div, abs_of_pos hz]; gcongr
  rw [le_div_iff₀ hr, mul_comm, ← abs_of_pos hr, ← abs_mul, mul_sub,
    ← mul_div_assoc, ← mul_div_assoc]
  exact abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp (div h1 a ha), abs_le.mp (div h2 a ha),
      abs_le.mp (div h3 a ha), abs_le.mp (div h4 a ha), abs_le.mp h5, abs_le.mp (div h6 b hb), hbb])

-- Clip both marks at 1/r. The two mixed products X Z and M A coincide.
-- The late test controls the first replacement, the early test the second.
-- The same terminal cubic moment bounds all four clipping errors.
lemma comparison (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) = (1 - Real.exp (-((t : ℝ) * entryJ L))) * q)
    (hi : Integrable (weight q) (percolationMeasure L t))
    {r ε B : ℝ} (hr : 0 < r) (he : 0 ≤ ε)
    (hD : eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) p.1)
      1 (rootedLaw L s) ≤ ENNReal.ofReal ε)
    (hab : chiReal L t / chiReal L s ≤ 3)
    (hB : (volumeBiased L t (fun A => ENNReal.ofReal (normalizedVolume L t A) ^ 3)).toReal ≤ B) :
    |(∫ ω, normalizedVolume L t (cluster ω 0) * weight q ω ∂percolationMeasure L t) / chiReal L t -
      zetaReal L s / zetaReal L t| ≤
      (6*(r^3*B)+((∫ ω, weight q ω ∂percolationMeasure L t) / chiReal L t -
        chiReal L s / chiReal L t)+ε)/r := by
  let μ := coupledLaw L s t
  let X (p : Sample) := mass p.1
  let M (p : Sample) := mass (supC p)
  let Z (p : Sample) := M p / zetaReal L t
  let A (p : Sample) := X p / zetaReal L t
  let W (p : Sample) := weight q (supC p)
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hz := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hw := late L hst
  have ha : MeasurePreserving Prod.fst μ (percolationMeasure L s) := measurePreserving_fst
  have hX : Integrable X μ := ha.integrable_comp_of_integrable (mass_int hs).1
  have hM : Integrable M μ := hw.integrable_comp_of_integrable (mass_int ht).1
  have hW : Integrable W μ := hw.integrable_comp_of_integrable hi
  have hZ : Measurable Z := (mass_meas.comp hw.measurable).div_const _
  have hA : Measurable A := (mass_meas.comp measurable_fst).div_const _
  have h1 : Integrable (fun p => M p * Z p) μ :=
    hw.integrable_comp_of_integrable (g := fun ω => mass ω * normalizedVolume L t (cluster ω 0)) (by simpa only [pow_one] using (moments ht 1).1)
  have h3 : Integrable (fun p => M p * Z p ^ 3) μ := hw.integrable_comp_of_integrable (moments ht 3).1
  have hm (p) : M p ∈ Icc 0 (M p) := ⟨ENNReal.toReal_nonneg,le_rfl⟩
  have hzx (p) : Z p ∈ Icc 0 (Z p) := ⟨div_nonneg (hm p).1 hz.le, le_rfl⟩
  have hxm : ∀ᵐ p ∂μ, X p ∈ Icc 0 (M p) := by
    filter_upwards [hw.quasiMeasurePreserving.ae (ae_encard_cluster_ne_top ht)] with p h
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono h
      (ENat.toENNReal_mono (Set.encard_le_encard (cluster_mono (earlier_le p) 0)))⟩
  have haz : ∀ᵐ p ∂μ, A p ∈ Icc 0 (Z p) := hxm.mono fun p h =>
    ⟨div_nonneg h.1 hz.le,div_le_div_of_nonneg_right h.2 hz.le⟩
  have hwm : ∀ᵐ p ∂μ, W p ∈ Icc 0 (M p) := by
    filter_upwards [hw.quasiMeasurePreserving.ae (Auxiliary257.ae_cluster_finite ht)] with p h
    let := h.fintype
    refine ⟨tsum_nonneg fun _ => pow_nonneg hq.1 _, ?_⟩
    unfold M W weight
    rw [← sum_one h, tsum_fintype, tsum_fintype]
    exact Finset.sum_le_sum fun _ _ => pow_le_one₀ hq.1 hq.2
  have clip := clip_test hr
  have hWZ := clip W Z M Z hW hZ (hwm.mono fun p h => ⟨h,hzx p⟩) h1 h3
  have hXZ := clip X Z M Z hX hZ (hxm.mono fun p h => ⟨h,hzx p⟩) h1 h3
  have hMA := clip M A M Z hM hA (haz.mono fun p h => ⟨hm p,h⟩) h1 h3
  have hXA := clip X A M Z hX hA (hxm.and haz) h1 h3
  have hJ : (fun p => M p * A p) = fun p => X p * Z p := by
    funext p; unfold A Z; ring
  rw [hJ] at hMA
  let F (C : Set Site) := min (r * normalizedVolume L t C) 1
  have hF : Measurable F := (measurable_const.mul
    (Bridge.measurable_coe_encard.ennreal_toReal.div_const _)).min measurable_const
  have hF' (C) : F C ∈ Icc (0:ℝ) 1 := ⟨le_min (mul_nonneg hr.le
    (div_nonneg ENNReal.toReal_nonneg hz.le)) zero_le_one,min_le_right _ _⟩
  have hl := late_test hst ht hq.1 hp hi (f := fun ω => F (cluster ω 0))
    (hF.comp (Bridge.measurable_cluster 0)) (fun _ => hF' _)
  have hd := early_test hst ht he hD hF hF'
  have hpos := Auxiliary2967.chi_pos_at ht
  have hres := chain hr hpos (Auxiliary2967.chi_pos_at hs) hab ((abs_nonneg _).trans hWZ)
    hWZ hl hXZ hMA hd hXA
  have eq1 : (∫ p, W p * Z p ∂μ) =
      ∫ ω, normalizedVolume L t (cluster ω 0) * weight q ω ∂percolationMeasure L t := by
    rw [← pull hw (f := fun ω => normalizedVolume L t (cluster ω 0) * weight q ω)
      ((mass_meas.div_const _).mul (test_meas (q ^ ·)))]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have eq2 : (∫ p, X p * A p ∂μ) / chiReal L s = zetaReal L s / zetaReal L t := by
    have hx := pull ha (mass_meas.pow_const 2)
    have hc := integral_toReal (measurable_encard_cluster.pow_const 2).aemeasurable
      ((ae_encard_cluster_ne_top hs).mono fun _ h => ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr h))
    simp only [ENNReal.toReal_pow] at hc
    change (∫ p, X p * (X p / _) ∂μ) / _ = _
    simp_rw [← mul_div_assoc, ← sq]
    erw [integral_div, hx, hc, volumeSecondMoment_toReal_eq hs]
    have hsv : 0 < chiReal L s := Auxiliary2967.chi_pos_at hs
    field_simp
  have eq3 : (∫ p, M p * Z p ^ 3 ∂μ) / chiReal L t ≤ B := by
    erw [pull hw (mass_meas.mul ((mass_meas.div_const (zetaReal L t)).pow_const 3)),
      (moments ht 3).2]
    exact hB
  rw [eq1,eq2,mul_div_assoc, sub_div] at hres
  exact hres.trans (by gcongr)

lemma log_coupling_bound {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hd' := Real.sqrt_pos.mpr hd
  have hlog : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    have e := Real.log_pow (1 / Real.sqrt d) 2
    simpa [div_pow, Real.sq_sqrt hd.le] using e
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd')
  rw [hlog]
  calc
    _ ≤ d * (2 * (1 / Real.sqrt d)) := by gcongr; linarith
    _ = 2 * Real.sqrt d := by
      field_simp
      nlinarith only [Real.sq_sqrt hd.le]

private theorem integral_clock {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < (s : ℝ)) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (fun x => flowG L x * chiReal L x) volume (s : ℝ) t ∧
      (∫ x in (s : ℝ)..(t : ℝ), flowG L x * chiReal L x) = flowTime L t - flowTime L s := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hdomain (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨hs.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'⟩
  have hderiv (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
    obtain ⟨hx₀, hxcrit⟩ := hdomain x hx
    have hd := ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxcrit⟩).differentiableAt.hasDerivAt).log
      (chiReal_pos hxcrit).ne'
    change HasDerivAt (flowTime L) _ x at hd
    have heq : deriv (flowTime L) x = flowG L x * chiReal L x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxcrit]
    rw [← heq, hd.deriv]
    exact hd
  have hcont : ContinuousOn (fun x => flowG L x * chiReal L x) (Icc (s : ℝ) (t : ℝ)) := by
    have hc : ContinuousOn (chiReal L) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => (Auxiliary269.analyticOnNhd_chiReal L x (hdomain x hx)).continuousAt.continuousWithinAt
    have hd : ContinuousOn (deriv (chiReal L)) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => ((Auxiliary269.analyticOnNhd_chiReal L).deriv x
        (hdomain x hx)).continuousAt.continuousWithinAt
    refine (hd.div hc fun x hx => (chiReal_pos (hdomain x hx).2).ne').congr ?_
    intro x hx
    have hχ := chiReal_pos (hdomain x hx).2
    change flowG L x * chiReal L x = deriv (chiReal L) x / chiReal L x
    rw [flowG_eq_deriv L (hdomain x hx).1]
    field_simp
  have hint : IntervalIntegrable _ volume (s : ℝ) t := hcont.intervalIntegrable_of_Icc hst'
  rw [← uIcc_of_le hst'] at hderiv
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint⟩

lemma integral_variance {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < (s : ℝ)) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d)
    (hη : ∀ b : ℝ≥0, s ≤ b → b ≤ t → eta1 L b ≤ ENNReal.ofReal (2 * d))
    (hJ : IntervalIntegrable (fun x => flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) volume (s : ℝ) t) :
    (∫ x in (s : ℝ)..(t : ℝ), flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) ≤
      2 * Real.sqrt d * (flowTime L t - flowTime L s) := by
  obtain ⟨hint, heq⟩ := integral_clock hst hs ht
  rw [← heq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hst) hJ (hint.const_mul _)
  intro x hx
  obtain ⟨hl, hu⟩ := hx
  have hx₀ : 0 ≤ x := s.coe_nonneg.trans hl
  have hxcrit : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hu).trans_lt (by simpa using ht)
  have hηx := hη x.toNNReal (by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀])
    (by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀])
  have hηr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hηx
  rw [ENNReal.toReal_ofReal (by positivity)] at hηr
  have hsqrt : Real.sqrt (2 * d) ≤ 2 * Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  rw [mul_comm (2 * Real.sqrt d)]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hηr).trans hsqrt)
    (mul_nonneg (flowG_nonneg hxcrit) (chiReal_pos hxcrit).le)

-- Dominate slopes on the closed interval, including the one-sided limits.
lemma integral_derivative {μ : Measure Cfg} (F G : ℝ → Cfg → ℝ) {B : Cfg → ℝ}
    (hB : Integrable B μ) (hi : ∀ x ∈ Icc (0:ℝ) 1, Integrable (F x) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F y ω) (G x ω) x ∧ ‖G x ω‖ ≤ B ω)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => ∫ ω, F y ω ∂μ) (∫ ω, G x ω ∂μ) (Icc 0 1) x := by
  let l := 𝓝[Icc (0:ℝ) 1 \ {x}] x
  let S (y : ℝ) (ω : Cfg) := slope (fun z => F z ω) x y
  have hl : ∀ᶠ y in l, y ∈ Icc 0 1 \ {x} := self_mem_nhdsWithin
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h : Tendsto (fun y => ∫ ω, S y ω ∂μ) l (𝓝 (∫ ω, G x ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B _ _ hB
    · filter_upwards [hd] with ω hω
      exact hasDerivWithinAt_iff_tendsto_slope.mp (hω x hx).1.hasDerivWithinAt
    · filter_upwards [hl] with y hy
      simp only [S,slope_def_field]
      exact (((hi y hy.1).sub (hi x hx)).div_const _).1
    · filter_upwards [hl] with y hy
      filter_upwards [hd] with ω hω
      unfold S
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))]
      exact (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun z => G z ω) (fun z hz => (hω z hz).1.hasDerivWithinAt)
        (fun z hz => (hω z hz).2) hx hy.1
  refine h.congr' ?_
  filter_upwards [hl] with y hy
  simp only [S,slope_def_field,integral_div,integral_sub (hi y hy.1) (hi x hx)]

lemma jets {μ : Measure Cfg} {χ C : ℝ} (hc : 0 < χ) (j : ℕ) (F : ℕ → ℝ → Cfg → ℝ)
    {B : Cfg → ℝ} (hi : Integrable B μ) (hb : (∫ ω, B ω ∂μ) / χ ≤ C)
    (hm : ∀ k x, Measurable (F k x))
    (hd : ∀ᵐ ω ∂μ, ∀ k ≤ j, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F k y ω) (F (k+1) x ω) x ∧
      ‖F k x ω‖ ≤ B ω ∧ ‖F (k+1) x ω‖ ≤ B ω) :
    let f := fun x => (∫ ω, F 0 x ω ∂μ) / χ
    ContDiffOn ℝ j f (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1,
      Integrable (F 0 x) μ ∧ |iteratedDerivWithin j f (Icc 0 1) x| ≤ C := by
  intro f
  have hi' (k) (hk : k ≤ j) (x) (hx : x ∈ Icc (0:ℝ) 1) : Integrable (F k x) μ :=
    hi.mono' (hm k x).aestronglyMeasurable (hd.mono fun _ h => (h k hk x hx).2.1)
  have eq (k) (hk : k ≤ j) {x} (hx : x ∈ Icc (0:ℝ) 1) :=
    (integral_derivative (F k) (F (k+1)) hi (hi' k hk) (hd.mono fun ω h y hy =>
      ⟨(h k hk y hy).1,(h k hk y hy).2.2⟩) hx).div_const χ
  have H (k) (hk : k ≤ j) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k f (Icc 0 1) x = (∫ ω, F k x ω ∂μ) / χ ∧
      HasDerivWithinAt (iteratedDerivWithin k f (Icc 0 1))
        ((∫ ω, F (k+1) x ω ∂μ) / χ) (Icc 0 1) x := by
    induction k generalizing x with
    | zero => rw [iteratedDerivWithin_zero]; exact ⟨rfl,eq 0 hk hx⟩
    | succ k ih =>
        have e y hy := (ih (by omega) y hy).2.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
        rw [iteratedDerivWithin_succ]
        exact ⟨e x hx,(eq _ hk hx).congr e (e x hx)⟩
  refine ⟨contDiffOn_of_differentiableOn_deriv (n := j) fun k hk x hx =>
    (H k (by exact_mod_cast hk) x hx).2.differentiableWithinAt, fun x hx => ⟨hi' 0 (by omega) x hx,?_⟩⟩
  rw [(H j le_rfl x hx).1, abs_div, abs_of_pos hc, ← Real.norm_eq_abs]
  exact le_trans (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hi
    (hd.mono fun _ h => (h j le_rfl x hx).2.1)) hc.le) hb

end Auxiliary624
end Z6
