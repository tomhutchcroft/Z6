module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.AttachmentNormalizationAux

/-!
# Opposite-side seed mergers for the clock generator

Reroot both sides at the first contact before switching the joining bond.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary629
open Classical Auxiliary631 TreeWitnesses
noncomputable section

abbrev Config := Bond → Bool
variable {L : ℕ} {β : ℝ≥0}

def mark (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b c : Site) : ℝ≥0∞ :=
  finLift (fun F => ENNReal.ofReal (clockDeficit L β F 1 1 b c)) (cluster ω b) *
    g (pivotalDist ω b c)

theorem mark_meas (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (b c : Site) :
    Measurable fun ω => mark L β g ω b c :=
  ((Auxiliary631.measurable_finLift _).comp (Bridge.measurable_cluster b)).mul
    ((measurable_of_countable g).comp (Auxiliary631.measurable_pivotalDist b c))

def rootWeight (Z : Config → Site → ℝ≥0∞) (ω : Config) : ℝ≥0∞ :=
  (∑' b, if b ∈ cluster ω 0 then Z ω b else 0) / ((cluster ω 0).encard : ℝ≥0∞)

theorem root_meas {Z : Config → Site → ℝ≥0∞} (h : ∀ b, Measurable fun ω => Z ω b) :
    Measurable (rootWeight Z) :=
  (Measurable.tsum fun b => Measurable.ite (measurableSet_mem_cluster_at b 0)
    (h b) measurable_const).div measurable_encard_cluster

def after (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b : Site) : ℝ≥0∞ :=
  ∑' c, if c ∈ cluster ω b then (pivotalDist ω b c : ℝ≥0∞) * mark L β g ω b c else 0

theorem after_meas (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (b : Site) :
    Measurable fun ω => after L β g ω b :=
  Measurable.tsum fun c => Measurable.ite (measurableSet_mem_cluster_at c b)
    (((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (Auxiliary631.measurable_pivotalDist b c)).mul (mark_meas L β g b c)) measurable_const

theorem sum_cluster {ω : Config} {b : Site} {F : Finset Site}
    (h : cluster ω b = (F : Set Site)) (f : Site → ℝ≥0∞) :
    (∑' c, if c ∈ cluster ω b then f c else 0) = ∑ c ∈ F, f c := by
  rw [tsum_eq_sum (s := F) (fun c hc => ite_neg' (by simpa [h] using hc))]
  exact Finset.sum_congr rfl fun c hc => ite_pos' (by simpa [h] using hc)

def atom (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) (ω : Config) : ℝ≥0∞ :=
  if cluster ω 0 = (F : Set Site) ∧ (toBonds F.sym2).filter (fun e => ω e = true) = E ∧
    pivotalDist ω b c = N then ((cluster ω 0).encard : ℝ≥0∞)⁻¹ else 0

theorem atom_meas (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    Measurable (atom F E b c N) := by
  have hm : MeasurableSet {ω : Config | (toBonds F.sym2).filter (fun e => ω e = true) = E} := by
    have eq : {ω : Config | (toBonds F.sym2).filter (fun e => ω e = true) = E} =
        ⋂ e : Bond, {ω : Config | (e ∈ toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} := by
      ext ω; simp [Finset.ext_iff]
    rw [eq]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ E
    · simpa only [he, iff_true] using ms_const_and (e ∈ toBonds F.sym2) (ms_open e)
    · simpa only [he, iff_false, Set.compl_ofPred] using
        (ms_const_and (e ∈ toBonds F.sym2) (ms_open e)).compl
  exact Measurable.ite ((measurableSet_cluster_eq 0 _).inter
    (hm.inter ((Auxiliary631.measurable_pivotalDist b c) (measurableSet_singleton N))))
    measurable_encard_cluster.inv measurable_const

theorem mass_atom (L : ℕ) (β : ℝ≥0) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    F18.seedClockMass L β F E b c N = ∫⁻ ω, atom F E b c N ω ∂percolationMeasure L β := by
  refine lintegral_congr fun ω => ?_
  by_cases h : (cluster ω 0).Finite
  · have he : h.toFinset = F ↔ cluster ω 0 = (F : Set Site) := by
      rw [← Finset.coe_inj, h.coe_toFinset]
    simp only [finLift, h, dite_true, he, atom, div_eq_mul_inv, ite_mul, one_mul, zero_mul]
  · have hn : cluster ω 0 ≠ (F : Set Site) := fun he => h (he.symm ▸ F.finite_toSet)
    simp [finLift, h, atom, hn]

theorem atom_sum (F : Finset Site) (b c : Site) (f : ℕ → ℝ≥0∞) (ω : Config) :
    (∑ E ∈ (toBonds F.sym2).powerset, ∑' N, atom F E b c N ω * f N) =
      if cluster ω 0 = (F : Set Site) then
        ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * f (pivotalDist ω b c) else 0 := by
  rw [Finset.sum_eq_single_of_mem ((toBonds F.sym2).filter (fun e => ω e = true))
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  · rw [tsum_eq_single (pivotalDist ω b c)]
    · simp [atom, ite_mul]
    · intro n hn; simp [atom, Ne.symm hn]
  · intro E _ hE; simp [atom, Ne.symm hE]

def seedSum (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (F : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ∑ E ∈ (toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F, ∑' N : ℕ, atom F E b c N ω *
    (ENNReal.ofReal (clockDeficit L β F 1 1 b c) * (N * g N))

theorem seed_meas (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (F : Finset Site) :
    Measurable (seedSum L β g F) :=
  Finset.measurable_fun_sum _ fun E _ => Finset.measurable_fun_sum _ fun b _ =>
    Finset.measurable_fun_sum _ fun c _ => Measurable.tsum fun N =>
      (atom_meas F E b c N).mul_const _

theorem seed_eq (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config)
    (h : (cluster ω 0).Finite) :
    ∑' F, seedSum L β g F ω = rootWeight (after L β g) ω := by
  rw [tsum_eq_single h.toFinset]
  · generalize hF : h.toFinset = F
    have he : cluster ω 0 = (F : Set Site) := by rw [← hF, h.coe_toFinset]
    unfold seedSum rootWeight
    rw [sum_cluster he, div_eq_mul_inv, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : cluster ω b = (F : Set Site) :=
      (cluster_eq_of_mem (show b ∈ cluster ω 0 by simpa [he] using hb)).trans he
    unfold after
    rw [sum_cluster hb', Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [atom_sum F b c (fun N => ENNReal.ofReal (clockDeficit L β F 1 1 b c) * (N * g N)),
      ite_pos' he, mark, hb', finLift_coe]
    ac_rfl
  · intro F hF
    have hn : cluster ω 0 ≠ (F : Set Site) := fun he => hF
      (Finset.coe_injective (he.symm.trans h.coe_toFinset.symm))
    simp [seedSum, atom, hn]

theorem clock_expansion (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ℕ → ℝ≥0∞) :
    (∫⁻ N, (N : ℝ≥0∞) * g N ∂clockMuH L β) =
      ∫⁻ ω, rootWeight (after L β g) ω ∂percolationMeasure L β := by
  have hae : rootWeight (after L β g) =ᵐ[percolationMeasure L β]
      fun ω => ∑' F, seedSum L β g F ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    exact (seed_eq L β g ω (hω 0)).symm
  rw [lintegral_congr_ae hae, lintegral_tsum fun F => (seed_meas L β g F).aemeasurable,
    clockMuH, lintegral_map (measurable_of_countable _) measurable_snd]
  unfold clockSeedH F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  refine tsum_congr fun F => ?_
  unfold seedSum
  rw [lintegral_finsetSum _ fun E _ => Finset.measurable_fun_sum _ fun b _ =>
    Finset.measurable_fun_sum _ fun c _ => Measurable.tsum fun N =>
      (atom_meas F E b c N).mul_const _]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [lintegral_finsetSum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    Measurable.tsum fun N => (atom_meas F E b c N).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum _ fun c _ =>
    Measurable.tsum fun N => (atom_meas F E b c N).mul_const _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_tsum fun N => ((atom_meas F E b c N).mul_const _).aemeasurable]
  refine tsum_congr fun N => ?_
  rw [mass_atom, lintegral_mul_const _ (atom_meas F E b c N)]

theorem mark_shift (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (a : Site) (ω : Config) (b c : Site) :
    mark L β g (shiftConfig a ω) (b+a) (c+a) = mark L β g ω b c := by
  have he : pivotalBonds (shiftConfig a ω) (b+a) (c+a) =
      (bondTranslate a) '' pivotalBonds ω b c := by
    ext e
    obtain ⟨d, rfl⟩ := (bondTranslate a).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds_shift]
  unfold mark pivotalDist
  rw [he, Set.ncard_image_of_injective _ (bondTranslate a).injective, cluster_shiftConfig]
  congr 1
  exact finLift_image a _ _ (fun F => by rw [clockDeficit_translate]) _

def cutTerm (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b c : Site) (e : Bond) :=
  if e ∈ pivotalBonds ω b c then mark L β g ω b c else 0

theorem after_eq (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b : Site) :
    after L β g ω b = ∑' c, ∑' e, cutTerm L β g ω b c e := by
  refine tsum_congr fun c => ?_
  by_cases hc : c ∈ cluster ω b
  · rw [ite_pos' hc]
    have he : ∀ e, cutTerm L β g ω b c e =
        (pivotalBonds ω b c).indicator (fun _ => mark L β g ω b c) e := fun _ => by
      simp [cutTerm, Set.indicator_apply]
    rw [tsum_congr he, ← tsum_subtype, ENNReal.tsum_set_const,
      ← (pivotalBonds_finite hc).cast_ncard_eq, ENat.toENNReal_coe, pivotalDist]
  · rw [ite_neg' hc]
    exact (tsum_eq_zero_iff.mpr fun e => ite_neg' fun hp => hc hp.2.1).symm

theorem after_shift (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (a : Site) (ω : Config) (b : Site) :
    after L β g (shiftConfig a ω) (b + a) = after L β g ω b := by
  rw [after_eq, after_eq, ← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun c => ?_
  rw [← (bondTranslate a).tsum_eq]
  refine tsum_congr fun e => ?_
  exact if_congr (pivotalBonds_shift a ω b c e) (mark_shift L β g a ω b c) rfl

theorem clock_at_zero (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ℕ → ℝ≥0∞) :
    (∫⁻ N, (N : ℝ≥0∞) * g N ∂clockMuH L β) =
      ∫⁻ ω, after L β g ω 0 ∂percolationMeasure L β :=
  (clock_expansion hβ g).trans (reroot_sum hβ _ (after_meas L β g) (after_shift L β g))

def joins (ω : Config) (b c : Site) (e : Bond) : Prop :=
  ω e = false ∧ cluster ω b ≠ cluster ω c ∧
    ∃ u ∈ cluster ω b, ∃ v ∈ cluster ω c, e.val = s(u,v)

theorem joins_shift (a : Site) (ω : Config) (b c : Site) (e : Bond) :
    joins (shiftConfig a ω) (b+a) (c+a) (bondTranslate a e) ↔ joins ω b c e := by
  unfold joins
  rw [shiftConfig_apply_bondTranslate, cluster_ne_iff, cluster_ne_iff,
    add_mem_cluster_shiftConfig_iff, cluster_shiftConfig, cluster_shiftConfig]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, he⟩
    refine ⟨u, hu, v, hv, ?_⟩
    have he' := congrArg (Sym2.map (fun x : Site => x - a)) he
    change Sym2.map _ (Sym2.map (· + a) e.val) = _ at he'
    simpa [Sym2.map_map, Function.comp_def] using he'
  · rintro ⟨u, hu, v, hv, he⟩
    refine ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, ?_⟩
    change Sym2.map (· + a) e.val = _
    rw [he]; rfl

theorem joins_meas (b c : Site) (e : Bond) : MeasurableSet {ω | joins ω b c e} := by
  have he : {ω | joins ω b c e} =
      (shiftConfig (-b)) ⁻¹' {ω : Config | joins ω 0 (c + -b) (bondTranslate (-b) e)} := by
    ext ω
    simpa using (joins_shift (-b) ω b c e).symm
  rw [he]
  exact (ms_cond _ _).preimage (shiftConfig (-b)).measurable

def joinTerm (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b c : Site) (e : Bond) :=
  if joins ω b c e then ENNReal.ofReal (bondRate L e) *
    mark L β g (Function.update ω e true) b c else 0

def before (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b : Site) : ℝ≥0∞ :=
  ∑' c, ∑' e, joinTerm L β g ω b c e

theorem join_meas (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (b c : Site) (e : Bond) :
    Measurable fun ω => joinTerm L β g ω b c e :=
  Measurable.ite (joins_meas b c e)
    (((mark_meas L β g b c).comp (measurable_update_const e true)).const_mul _) measurable_const

theorem before_meas (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (b : Site) :
    Measurable fun ω => before L β g ω b :=
  Measurable.tsum fun c => Measurable.tsum (join_meas L β g b c)

theorem before_shift (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (a : Site) (ω : Config) (b : Site) :
    before L β g (shiftConfig a ω) (b + a) = before L β g ω b := by
  unfold before
  rw [← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun c => ?_
  rw [← (bondTranslate a).tsum_eq]
  refine tsum_congr fun e => if_congr (joins_shift a ω b c e) ?_ rfl
  change ENNReal.ofReal (bondRate L (bondTranslate a e)) *
    mark L β g (Function.update (shiftConfig a ω) (bondTranslate a e) true) (b+a) (c+a) = _
  rw [bondRate_bondTranslate, update_shift, mark_shift]

theorem switch_term (hS : SwitchInput) (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ℕ → ℝ≥0∞) (c : Site) (e : Bond) :
    (∫⁻ ω, joinTerm L β g ω 0 c e ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β) *
      ∫⁻ ω, cutTerm L β g ω 0 c e ∂percolationMeasure L β := by
  by_cases he : bondRate L e = entryJ L
  · refine Eq.trans ?_ (switch_pair hS hL hβ0 hβ e he 0 c _ (mark_meas L β g 0 c))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    simp only [joinTerm, joins, he, mul_ite, mul_zero]
  · have hz : (fun ω => cutTerm L β g ω 0 c e) =ᵐ[percolationMeasure L β] 0 := by
      filter_upwards [ae_closed_of_rate_ne e he] with ω hω
      exact ite_neg' fun hp => Bool.false_ne_true (hω.symm.trans hp.1)
    rw [lintegral_congr_ae hz]
    simp [joinTerm, (bondRate_eq_zero_or e).resolve_left he]

theorem switched (hS : SwitchInput) (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ℕ → ℝ≥0∞) :
    (∫⁻ ω, rootWeight (before L β g) ω ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β) * ∫⁻ N, (N : ℝ≥0∞) * g N ∂clockMuH L β := by
  have hm (c : Site) (e : Bond) : Measurable fun ω => cutTerm L β g ω 0 c e :=
    Measurable.ite (ms_pivotal 0 c e) (mark_meas L β g 0 c) measurable_const
  unfold rootWeight
  rw [clock_at_zero hβ, reroot_sum hβ _ (before_meas L β g) (before_shift L β g)]
  simp_rw [after_eq, before]
  rw [lintegral_tsum fun c => (Measurable.tsum (join_meas L β g 0 c)).aemeasurable,
    lintegral_tsum fun c => (Measurable.tsum (hm c)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [lintegral_tsum fun e => (join_meas L β g 0 c e).aemeasurable,
    lintegral_tsum fun e => (hm c e).aemeasurable, ← ENNReal.tsum_mul_left]
  exact tsum_congr (switch_term hS hL hβ0 hβ g c)

def cap (L : ℕ) (β : ℝ≥0) := (volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal

theorem cap_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ cap L β := mul_self_nonneg _

theorem deficit_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) ≤ ENNReal.ofReal (cap L β) := by
  let J (b : Site) (x : {x : Site // x ∉ F}) := ENNReal.ofReal (interaction L (x.1 - b))
  have hJ (b : Site) : ∑' x, J b x ≤ 1 := by
    refine (tsum_comp_le_tsum_of_injective (f := fun x : {x : Site // x ∉ F} => x.val - b)
      ((Equiv.subRight b).injective.comp Subtype.val_injective)
      (fun z => ENNReal.ofReal (interaction L z))).trans (tsum_ofReal_interaction_le_one L)
  rw [Auxiliary631.ofReal_clockDeficit_eq hβ]
  calc
    _ ≤ ∑' x, ∑' y, J b x * J c y * ENNReal.ofReal (cap L β) := by
      refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg _ _)
        (Bridge.interaction_nonneg _ _)), ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (deficit_le hβ F x y)) _
    _ ≤ _ := by
      simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      simpa using mul_le_mul_left (mul_le_mul' (hJ b) (hJ c)) (ENNReal.ofReal (cap L β))

private theorem pivotal_bound {ω : Config} (hfin : (cluster ω 0).Finite)
    (v : cluster ω 0) : pivotalDist ω 0 v ≤ (cluster ω 0).ncard := by
  obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
    (G := openGraph ω) 0 v).2 v.2).exists_isPath
  have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds ω 0 v)
    (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
    (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
    p.edges.toFinset.finite_toSet
  have hsub : (p.support.toFinset : Set Site) ⊆ cluster ω 0 := by
    intro z hz
    exact (SimpleGraph.reachable_iff_reflTransGen (G := openGraph ω) 0 z).1
      ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
  have hlen := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hlen
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    p.length_edges] at hed
  exact hed.trans ((Nat.le_succ _).trans hlen)

theorem clock_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ℕ → ℝ≥0∞) {M : ℝ}
    (hg : ∀ n, g n ≤ ENNReal.ofReal M) :
    (∫⁻ N, (N : ℝ≥0∞) * g N ∂clockMuH L β) ≠ ⊤ := by
  rw [clock_at_zero hβ]
  let D := ENNReal.ofReal (cap L β) * ENNReal.ofReal M
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (b := volumeMoment L β 2 * D)
    (ENNReal.mul_ne_top (volumeMoment_lt_top hβ 2).ne hD) ?_
  rw [volumeMoment, ← lintegral_mul_const' _ _ hD]
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hf := hω 0
  have he := hf.coe_toFinset.symm
  unfold after
  rw [sum_cluster he]
  calc
    _ ≤ ∑ _c ∈ hf.toFinset, ((cluster ω 0).ncard : ℝ≥0∞) * D := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hc' : c ∈ cluster ω 0 := by simpa using hc
      refine mul_le_mul' (Nat.cast_le.mpr (pivotal_bound hf ⟨c, hc'⟩)) ?_
      unfold mark
      rw [he, finLift_coe]
      exact mul_le_mul' (deficit_bound hβ _ _ _) (hg _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hf,
        ← hf.cast_ncard_eq, ENat.toENNReal_coe, pow_two, mul_assoc]

def edges (ω : Config) (F C : Finset Site) : Finset Bond :=
  (toBonds (F ∪ C).sym2).filter (fun e =>
    ω e = false ∧ ∃ u ∈ F, ∃ v ∈ C, e.val = s(u, v))

theorem mem_edges_iff {ω : Config} {b c : Site} {F C : Finset Site}
    (hb : cluster ω b = (F : Set Site)) (hc : cluster ω c = (C : Set Site))
    (hne : cluster ω b ≠ cluster ω c) (e : Bond) :
    e ∈ edges ω F C ↔ joins ω b c e := by
  unfold joins edges
  rw [Finset.mem_filter, and_iff_right_of_imp (by
    rintro ⟨_, u, hu, v, hv, he⟩
    rw [mem_toBonds, he, Finset.mk_mem_sym2_iff]
    exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩)]
  rw [and_iff_right hne, hb, hc]
  rfl

def block (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (F C : Finset Site) : ℝ≥0∞ :=
  ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ edges ω F C, ENNReal.ofReal (bondRate L e) *
    (ENNReal.ofReal (clockDeficit L β (F ∪ C) 1 1 b c) *
      g (pivotalDist (Function.update ω e true) b c))

theorem join_sum (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) {ω : Config}
    {b c : Site} {F C : Finset Site} (hb : cluster ω b = (F : Set Site))
    (hc : cluster ω c = (C : Set Site)) (hne : cluster ω b ≠ cluster ω c) :
    (∑' e, joinTerm L β g ω b c e) =
    ∑ e ∈ edges ω F C, ENNReal.ofReal (bondRate L e) *
      (ENNReal.ofReal (clockDeficit L β (F ∪ C) 1 1 b c) *
        g (pivotalDist (Function.update ω e true) b c)) := by
  have h := mem_edges_iff hb hc hne
  unfold joinTerm
  rw [tsum_eq_sum (s := edges ω F C) (fun e he => ite_neg' (mt (h e).mpr he))]
  refine Finset.sum_congr rfl fun e he => ?_
  have hj := (h e).mp he
  obtain ⟨u, hu, v, hv, heq⟩ := hj.2.2
  rw [ite_pos' hj, mark, cluster_update_true_merge heq hu hv, hb, hc,
    ← Finset.coe_union, finLift_coe]

abbrev Others (ω : Config) := {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}

theorem before_group (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (b : Site)
    (hb : b ∈ cluster ω 0) :
    before L β g ω b = ∑' B : Others ω, ∑' c, if c ∈ B.val then
      ∑' e, joinTerm L β g ω b c e else 0 := by
  refine Eq.trans ?_ (tsum_group_clusters ω (cluster ω 0) ⟨0, rfl⟩
    (fun _ c => ∑' e, joinTerm L β g ω b c e))
  refine tsum_congr fun c => ?_
  by_cases hc : c ∈ cluster ω 0
  · rw [ite_neg' (not_not.mpr hc)]
    exact tsum_eq_zero_iff.mpr fun e =>
      ite_neg' fun hj => hj.2.1 ((cluster_eq_of_mem hb).trans (cluster_eq_of_mem hc).symm)
  · exact (ite_pos' hc).symm

def blocks (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) (ω : Config) (F : Finset Site)
    (B : Others ω) := finLift (block L β g ω F) B.val

theorem before_blocks (L : ℕ) (β : ℝ≥0) (g : ℕ → ℝ≥0∞) {ω : Config}
    (hf : ∀ x, (cluster ω x).Finite) {F : Finset Site} (hF : cluster ω 0 = (F : Set Site)) :
    rootWeight (before L β g) ω =
      (∑' B, blocks L β g ω F B) / ((cluster ω 0).encard : ℝ≥0∞) := by
  unfold rootWeight
  rw [sum_cluster hF, Finset.sum_congr rfl (fun b hb =>
    before_group L β g ω b (by simpa [hF] using hb)), ← tsum_finsum_comm]
  congr 1
  refine tsum_congr fun B => ?_
  obtain ⟨y, hy⟩ := B.property.1
  have hC := (hf y).coe_toFinset.symm
  rw [blocks, ← hy, hC, finLift_coe, block]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : cluster ω b = cluster ω 0 := cluster_eq_of_mem (by simpa [hF] using hb)
  rw [← hC, sum_cluster hC]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : cluster ω c = cluster ω y := cluster_eq_of_mem (by simpa using hc)
  refine join_sum L β g (hb'.trans hF) (hc'.trans hC) ?_
  rw [hb', hc', hy]
  exact Ne.symm B.property.2

def pos (φ : ℕ → ℝ) (n : ℕ) := ENNReal.ofReal (φ n)

theorem pos_sub (φ : ℕ → ℝ) (n : ℕ) :
    (pos φ n).toReal - (pos (-φ) n).toReal = φ n := by
  simp only [pos, ENNReal.toReal_ofReal', Pi.neg_apply]
  rcases le_total (φ n) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

theorem block_real (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (ω : Config) (F C : Finset Site) :
    (block L β (pos φ) ω F C).toReal =
      ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ edges ω F C, bondRate L e *
        clockDeficit L β (F ∪ C) 1 1 b c * (pos φ (pivotalDist (Function.update ω e true) b c)).toReal := by
  unfold block
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => by unfold pos; finiteness)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => by unfold pos; finiteness)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => by unfold pos; finiteness)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (bondRate_nonneg _ _),
    ENNReal.toReal_ofReal (clockDeficit_nonneg hβ _ _ _), mul_assoc]

def rawOpp (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (A : Set Site) :=
  finLift (fun F =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, finLift (fun C =>
      ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ edges ω F C,
        bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
          φ (pivotalDist (Function.update ω e true) b c)) B.val) A

def weighted (f : Config → Set Site → ℝ) (ω : Config) :=
  f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal

def predMass (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :=
  rootWeight (before L β (pos φ))

theorem block_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (ω : Config)
    (F : Finset Site) (B : Others ω) :
    (blocks L β (pos φ) ω F B).toReal - (blocks L β (pos (-φ)) ω F B).toReal =
      finLift (fun C => ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ edges ω F C,
        bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
          φ (pivotalDist (Function.update ω e true) b c)) B.val := by
  by_cases hf : B.val.Finite
  · unfold blocks
    rw [← hf.coe_toFinset, finLift_coe, finLift_coe, finLift_coe,
      block_real hβ, block_real hβ]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, pos_sub]
  · simp [blocks, finLift, hf]

theorem pred_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) {ω : Config}
    (hf : ∀ x, (cluster ω x).Finite)
    (hp : predMass L β φ ω ≠ ⊤) (hn : predMass L β (-φ) ω ≠ ⊤) :
    (predMass L β φ ω).toReal - (predMass L β (-φ) ω).toReal =
      weighted (rawOpp L β φ) ω := by
  let F := (hf 0).toFinset
  have hF : cluster ω 0 = (F : Set Site) := (hf 0).coe_toFinset.symm
  have ht (ψ : ℕ → ℝ) (h : predMass L β ψ ω ≠ ⊤) :
      (∑' B, blocks L β (pos ψ) ω F B) ≠ ⊤ := by
    unfold predMass at h
    rw [before_blocks L β _ hf hF] at h
    intro he
    rw [he, ENNReal.top_div, ite_neg' (encard_ne_top_of_finite (hf 0))] at h
    exact h rfl
  have hs (ψ : ℕ → ℝ) (h : predMass L β ψ ω ≠ ⊤) :
      (predMass L β ψ ω).toReal = (∑' B, (blocks L β (pos ψ) ω F B).toReal) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    rw [predMass, before_blocks L β _ hf hF, ENNReal.toReal_div,
      ENNReal.tsum_toReal_eq fun B => ne_top_of_le_ne_top (ht ψ h) (le_tsum _ B)]
  rw [hs _ hp, hs _ hn, ← sub_div, ← (ENNReal.summable_toReal (ht _ hp)).tsum_sub
    (ENNReal.summable_toReal (ht _ hn)), weighted]
  congr 1
  unfold rawOpp
  conv_rhs => arg 2; rw [hF]
  rw [finLift_coe]
  exact tsum_congr (block_sub hβ φ ω F)

theorem pos_result (hS : SwitchInput) (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) {M : ℝ}
    (hφ : ∀ n, φ n ≤ M) :
    (∀ᵐ ω ∂percolationMeasure L β, predMass L β φ ω < ⊤) ∧
    Integrable (fun ω => (predMass L β φ ω).toReal) (percolationMeasure L β) ∧
    Integrable (fun n : ℕ => (n : ℝ) * (pos φ n).toReal) (clockMuH L β) ∧
    (∫ ω, (predMass L β φ ω).toReal ∂percolationMeasure L β) =
      switchingFactor L β * ∫ n : ℕ, (n : ℝ) * (pos φ n).toReal ∂clockMuH L β := by
  have hc := clock_finite hβ (pos φ) (fun n => ENNReal.ofReal_le_ofReal (hφ n))
  have hp : (∫⁻ ω, predMass L β φ ω ∂percolationMeasure L β) ≠ ⊤ := by
    rw [predMass, switched hS hL hβ0 hβ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc
  have hm := (root_meas (before_meas L β (pos φ))).aemeasurable (μ := percolationMeasure L β)
  have hm' : AEMeasurable (fun n : ℕ => (n : ℝ≥0∞) * pos φ n) (clockMuH L β) :=
    (measurable_of_countable _).aemeasurable
  have he : (fun n : ℕ => (n : ℝ) * (pos φ n).toReal) =
      fun n : ℕ => ((n : ℝ≥0∞) * pos φ n).toReal := by
    funext n; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [he]
  refine ⟨ae_lt_top' hm hp, integrable_toReal_of_lintegral_ne_top hm hp,
    integrable_toReal_of_lintegral_ne_top hm' hc, ?_⟩
  unfold predMass
  rw [integral_toReal hm (ae_lt_top' hm hp), integral_toReal hm' (ae_lt_top' hm' hc),
    switched hS hL hβ0 hβ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (switchingFactor_pos hL hβ0).le]

theorem opposite_result (hS : SwitchInput) (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (weighted (rawOpp L β φ)) (percolationMeasure L β) ∧
    Integrable (fun N : ℕ => (N : ℝ) * φ N) (clockMuH L β) ∧
    rootBracketReal L β (rawOpp L β φ) =
      switchingFactor L β * (∫ N, (N : ℝ) * φ N ∂clockMuH L β) := by
  obtain ⟨M, hM⟩ := hφ
  obtain ⟨hp, ip, jp, ep⟩ := pos_result hS hL hβ0 hβ φ
    (M := M) (fun n => (le_abs_self _).trans (hM ⟨n, rfl⟩))
  obtain ⟨hn, ineg, jneg, en⟩ := pos_result hS hL hβ0 hβ (-φ)
    (M := M) (fun n => (neg_le_abs _).trans (hM ⟨n, rfl⟩))
  have hraw : (fun ω => (predMass L β φ ω).toReal - (predMass L β (-φ) ω).toReal)
      =ᵐ[percolationMeasure L β] weighted (rawOpp L β φ) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, hp, hn] with ω hf h1 h2
    exact pred_sub hβ φ hf h1.ne h2.ne
  have he : (fun n : ℕ => (n : ℝ) * φ n) =
      fun n : ℕ => (n : ℝ) * (pos φ n).toReal - (n : ℝ) * (pos (-φ) n).toReal := by
    funext n; rw [← mul_sub, pos_sub]
  refine ⟨(ip.sub ineg).congr hraw, he.symm ▸ jp.sub jneg, ?_⟩
  change (∫ ω, weighted (rawOpp L β φ) ω ∂percolationMeasure L β) = _
  rw [integral_congr_ae hraw.symm, integral_sub ip ineg, ep, en, he, integral_sub jp jneg,
    mul_sub]

end
end Auxiliary629
end Z6
