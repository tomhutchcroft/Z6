/-
Parts of this file are adapted, with changes, from:
* PercLib/Percolation/Bond/ClusterPartition.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
* PercLib/Percolation/Bond/MomentDerivatives.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
* PercLib/Percolation/Bond/ThresholdConvergence.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
* PercLib/Percolation/Bond/ZeroOne.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Sec2

import Z6.Bridge.Law
import Z6.Evolution.GeneratorAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.BoxTruncation
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-! # Earlier attachment rate on a mixed window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary836

abbrev Site := Fin 6 → ℤ

open PercLib.Probability PercLib.Probability.FiniteProfile

private theorem integral_cutoff {ι : Type*} (p : ι → unitInterval) (S : Finset ι)
    (g : Set ι → ℝ) : (∫ ω, g (ω ∩ S) ∂prodBernoulli p) =
      ∫ η : Set S, g (Subtype.val '' η) ∂prodBernoulli (fun e : S => p e) := by
  classical
  rw [← prodBernoulli_map_restrict, integral_map (measurable_preimage_set _).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  rfl

private theorem cutoff_generator (L : ℕ) (S : Finset (Sym2 Site)) (g : Set (Sym2 Site) → ℝ)
    (β : ℝ≥0) :
    let J := Bridge.boxKernel L
    let law := fun t : ℝ => prodBernoulli (PercLib.Percolation.Bond.intensityProfile J t.toNNReal)
    HasDerivWithinAt (fun t => ∫ ω, g (ω ∩ S) ∂law t)
      (∫ ω, ∑ e ∈ S, (J e : ℝ) * (g (insert e (ω ∩ S)) - g (ω ∩ S)) ∂law β)
      (Ici 0) (β : ℝ) := by
  classical
  intro J law
  let G := fun η : Set S => g (Subtype.val '' η)
  let W := fun t : ℝ => fun e : S => 1 - Real.exp (-t * J e)
  let p := fun t : ℝ => PercLib.Percolation.Bond.intensityProfile J t.toNNReal
  have he (t : ℝ) (ht : 0 ≤ t) (e : S) : (p t e : ℝ) = W t e := by
    simp only [p, PercLib.Percolation.Bond.intensityProfile, W, Real.coe_toNNReal _ ht, neg_mul]
  have hx (t : ℝ) (ht : 0 ≤ t) (h : Set (Sym2 Site) → ℝ) :
      (∫ ω, h (ω ∩ S) ∂law t) = expectation (W t) (fun ω => h (Subtype.val '' toSet ω)) := by
    rw [integral_cutoff, integral_prodBernoulli_eq_expectation]
    exact congrArg (fun q => expectation q _) (funext (he t ht))
  have h := (Auxiliary27.expectation_opening_deriv (fun e : S => (J e : ℝ)) β (fun ω => G (toSet ω)))
    |>.hasDerivWithinAt (s := Ici 0)
  apply (h.congr (fun t ht => hx t ht g) (hx β β.coe_nonneg g)).congr_deriv
  rw [hx β β.coe_nonneg (fun η => ∑ e ∈ S, (J e : ℝ) * (g (insert e η) - g η))]
  apply congrArg (expectation _)
  funext ω
  simp only [G, toSet_force_true, Set.image_insert_eq]
  exact Finset.sum_attach S (fun e => (J e : ℝ) * (g (insert e (Subtype.val '' toSet ω)) - g (Subtype.val '' toSet ω)))

/-- A cofinal family of finite-volume derivatives tending jointly to the target slope
gives the derivative of the pointwise limit, also at the left endpoint. -/
private theorem derivative_limit {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.NeBot] (S : Set ℝ) (hS : Convex ℝ S) (b : ℝ) (hb : b ∈ S)
    (f df : ι → ℝ → E) (F : ℝ → E) (d : E)
    (hf : ∀ i t, t ∈ S → HasDerivWithinAt (f i) (df i t) S t)
    (hlim : ∀ t ∈ S, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hdf : Tendsto (fun p : ι × ℝ => df p.1 p.2) (l ×ˢ 𝓝[S] b) (𝓝 d)) :
    HasDerivWithinAt F d S b := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := Metric.tendsto_nhds.mp hdf ε hε
  obtain ⟨I, hI, U, hU, hIU⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let V := Metric.ball b δ ∩ S
  have hbV : b ∈ V := ⟨Metric.mem_ball_self hδ,hb⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ))
    self_mem_nhdsWithin] with t ht
  have hl := (((hlim t ht.2).sub (hlim b hb)).sub_const ((t - b) • d)).norm
  apply le_of_tendsto hl
  filter_upwards [hI] with i hi
  have hder (x) (hx : x ∈ V) :
      HasDerivWithinAt (fun y => f i y - y • d) (df i x - d) V x := by
    exact (hf i x hx.2 |>.mono inter_subset_right).sub
      (by simpa using (hasDerivWithinAt_id x V).smul_const d)
  have hbound (x) (hx : x ∈ V) : ‖df i x - d‖ ≤ ε := by
    have := hIU (show (i,x) ∈ I ×ˢ U from ⟨hi,hsub hx⟩)
    simpa only [dist_eq_norm] using (show dist (df i x) d < ε from this).le
  have hh := ((convex_ball b δ).inter hS).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound hbV ht
  simpa only [sub_smul, sub_sub_sub_comm] using hh

private abbrev Edge := Sym2 Site
private abbrev Cl := PercLib.Percolation.Bond.cluster (V := Site)
private abbrev Clock := Edge → unitInterval
private noncomputable abbrev clocks : Measure Clock := Measure.infinitePi (fun _ => volume)
private noncomputable abbrev profile (L : ℕ) (b : ℝ) :=
  PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal
private def sampled (L : ℕ) (b : ℝ) (u : Clock) : Set Edge := {e | u e ≤ profile L b e}

private theorem connected_cluster_eq (v : Set Edge) (a b : Site) (hab : b ∈ Cl v a) :
    Cl v a = Cl v b := by
  open PercLib.Percolation.Bond in
  ext y
  exact ⟨fun h => conn_trans ((PercLib.Percolation.Bond.mem_cluster_comm v a b).mp hab) h,
    fun h => conn_trans hab h⟩

section
open PercLib.Percolation.Bond
variable {V : Type*}

private theorem cluster_subset_of_forall_mem_imp {ω ω' P : Config V} (hω : ω ⊆ P) {C : Set V} {x : V}
    (hC : PercLib.Percolation.Bond.cluster P x ⊆ C) (h : ∀ a ∈ C, ∀ b ∈ C, s(a, b) ∈ ω → s(a, b) ∈ ω') :
    PercLib.Percolation.Bond.cluster ω x ⊆ PercLib.Percolation.Bond.cluster ω' x := by
  intro y hy
  change (openGraph ω).Reachable x y at hy
  change (openGraph ω').Reachable x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hy ⊢
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    refine ih.tail ?_
    have hrb : (openGraph ω).Reachable x b := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hxb
    have hrc : (openGraph ω).Reachable x c :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hxb.tail hbc)
    have hb : b ∈ C := hC (hrb.mono (openGraph_mono hω))
    have hc : c ∈ C := hC (hrc.mono (openGraph_mono hω))
    rw [openGraph_adj_iff] at hbc ⊢
    exact ⟨h b hb c hc hbc.1, hbc.2⟩

/-- Two configurations below `P` that agree on the pairs inside a set containing the
`P`-PercLib.Percolation.Bond.cluster of `x` have the same PercLib.Percolation.Bond.cluster at `x`. -/
private theorem cluster_eq_of_forall_mem_iff {ω ω' P : Config V} (hω : ω ⊆ P) (hω' : ω' ⊆ P)
    {C : Set V} {x : V} (hC : PercLib.Percolation.Bond.cluster P x ⊆ C)
    (h : ∀ a ∈ C, ∀ b ∈ C, (s(a, b) ∈ ω ↔ s(a, b) ∈ ω')) : PercLib.Percolation.Bond.cluster ω x = PercLib.Percolation.Bond.cluster ω' x :=
  (cluster_subset_of_forall_mem_imp hω hC fun a ha b hb => (h a ha b hb).1).antisymm
    (cluster_subset_of_forall_mem_imp hω' hC fun a ha b hb => (h a ha b hb).2)

private theorem cluster_insert_subset (ω : Config V) (a b x : V) :
    PercLib.Percolation.Bond.cluster (insert s(a, b) ω) x ⊆ PercLib.Percolation.Bond.cluster ω x ∪ PercLib.Percolation.Bond.cluster ω a ∪ PercLib.Percolation.Bond.cluster ω b := by
  intro y hy
  change (openGraph (insert s(a, b) ω)).Reachable x y at hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact Or.inl (Or.inl (PercLib.Percolation.Bond.mem_cluster_self ω x))
  | @tail z w _ hadj ih =>
    rw [openGraph_adj_iff, mem_insert_iff] at hadj
    obtain ⟨he | he, hne⟩ := hadj
    · rcases Sym2.eq_iff.1 he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (PercLib.Percolation.Bond.mem_cluster_self ω _)
      · exact Or.inl (Or.inr (PercLib.Percolation.Bond.mem_cluster_self ω _))
    · have hzw : (openGraph ω).Reachable z w :=
        SimpleGraph.Adj.reachable ((openGraph_adj_iff ω z w).2 ⟨he, hne⟩)
      rcases ih with (h | h) | h
      · exact Or.inl (Or.inl (SimpleGraph.Reachable.trans h hzw))
      · exact Or.inl (Or.inr (SimpleGraph.Reachable.trans h hzw))
      · exact Or.inr (SimpleGraph.Reachable.trans h hzw)

private theorem cluster_insert_of_mem (ω : Config V) (a b x : V)
    (hx : x ∈ PercLib.Percolation.Bond.cluster ω a ∪ PercLib.Percolation.Bond.cluster ω b) :
    PercLib.Percolation.Bond.cluster (insert s(a, b) ω) x = PercLib.Percolation.Bond.cluster ω a ∪ PercLib.Percolation.Bond.cluster ω b := by
  have hab : (insert s(a, b) ω) ∈ conn a b := by
    by_cases h : a = b
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact mem_conn_of_mem h (mem_insert _ _)
  have hmono : ∀ y z, ω ∈ conn y z → insert s(a, b) ω ∈ conn y z :=
    fun y z h => conn_mono (subset_insert _ _) h
  apply Subset.antisymm
  · intro y hy
    rcases cluster_insert_subset ω a b x hy with (h | h) | h
    · rcases hx with hx | hx
      · exact Or.inl (conn_trans hx h)
      · exact Or.inr (conn_trans hx h)
    · exact Or.inl h
    · exact Or.inr h
  · have hxa : insert s(a, b) ω ∈ conn x a := by
      rcases hx with hx | hx
      · rw [conn_symm]; exact hmono _ _ hx
      · rw [conn_symm] at hab
        exact conn_trans (by rw [conn_symm]; exact hmono _ _ hx) hab
    rintro y (hy | hy)
    · exact conn_trans hxa (hmono _ _ hy)
    · exact conn_trans (conn_trans hxa hab) (hmono _ _ hy)

/-- Opening `s(a, b)` does not change the PercLib.Percolation.Bond.cluster of a vertex outside `K_a ∪ K_b`. -/
private theorem cluster_insert_of_not_mem (ω : Config V) (a b x : V)
    (hx : x ∉ PercLib.Percolation.Bond.cluster ω a ∪ PercLib.Percolation.Bond.cluster ω b) :
    PercLib.Percolation.Bond.cluster (insert s(a, b) ω) x = PercLib.Percolation.Bond.cluster ω x := by
  refine Subset.antisymm ?_ (PercLib.Percolation.Bond.cluster_mono (subset_insert _ _) x)
  intro y hy
  change (openGraph (insert s(a, b) ω)).Reachable x y at hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact PercLib.Percolation.Bond.mem_cluster_self ω x
  | @tail z u _ hadj ih =>
    rw [openGraph_adj_iff, mem_insert_iff] at hadj
    obtain ⟨he | he, hne⟩ := hadj
    · exfalso
      apply hx
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (h1 ▸ (PercLib.Percolation.Bond.mem_cluster_comm ω x z).1 ih)
      · exact Or.inr (h2 ▸ (PercLib.Percolation.Bond.mem_cluster_comm ω x z).1 ih)
    · exact conn_trans ih (SimpleGraph.Adj.reachable ((openGraph_adj_iff ω z u).2 ⟨he, hne⟩))

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open Classical in
end

private theorem sampled_mp (L : ℕ) (b : ℝ) :
    MeasurePreserving (sampled L b) clocks (prodBernoulli (profile L b)) :=
  ⟨measurable_setOfPred.comp (by fun_prop), infinitePi_volume_map_setOf_le_eq_prodBernoulli _⟩

private theorem sampled_mono (L : ℕ) {b c : ℝ} (h : b ≤ c) (u : Clock) :
    sampled L b u ⊆ sampled L c u := fun e he => he.trans (PercLib.Percolation.Bond.intensityProfile_mono _ (Real.toNNReal_mono h) e)

private theorem cluster_eventual {ι : Type*} {l : Filter ι} {u : ι → Set Edge}
    {v w : Set Edge} {x : Site} (hvw : v ⊆ w) (huw : ∀ᶠ i in l, u i ⊆ w)
    (hfin : (Cl w x).Finite) (he : ∀ e, ∀ᶠ i in l, e ∈ u i ↔ e ∈ v) :
    ∀ᶠ i in l, Cl (u i) x = Cl v x := by
  let K := Cl w x
  have hE := (hfin.prod hfin).image (fun z : Site × Site => s(z.1,z.2))
  filter_upwards [huw, hE.eventually_all.mpr (fun e _ => he e)] with i hi h
  exact cluster_eq_of_forall_mem_iff hi hvw (C := K) Subset.rfl
    (fun a ha b hb => h _ ⟨(a,b), ⟨ha,hb⟩, rfl⟩)

private theorem sample_config_mp (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving (fun u => Bridge.toBondConfig (sampled L b u)) clocks (percolationMeasure L b) := by
  have h : MeasurePreserving Bridge.toBondConfig
      (PercLib.Percolation.Bond.law (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b))
      (percolationMeasure L b) := ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  apply h.comp
  simpa only [profile, Real.toNNReal_coe, PercLib.Percolation.Bond.law] using sampled_mp L b

private theorem sample_good {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (b : ℝ) :
    ∀ᵐ u ∂clocks, (∀ x, (Cl (sampled L c u) x).Finite) ∧
      ∀ e, u e ≠ profile L b e := by
  apply Filter.Eventually.and
  · simpa only [Cl, Bridge.cluster_toBondConfig] using
      (sample_config_mp L c).quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hc)
  · rw [ae_all_iff]
    intro e
    have h : clocks {u | u e = profile L b e} = 0 := by
      change clocks ((fun u : Clock => u e) ⁻¹' {profile L b e}) = 0
      rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton _),
        Measure.infinitePi_map_eval]
      exact measure_singleton _
    exact measure_eq_zero_iff_ae_notMem.mp h

private theorem sampled_eventual_edge (L : ℕ) (b : ℝ≥0) (u : Clock) (e : Edge)
    (havoid : u e ≠ profile L b e) :
    ∀ᶠ t : ℝ in 𝓝 (b : ℝ), e ∈ sampled L t u ↔ e ∈ sampled L b u := by
  have hcont : Continuous (fun t : ℝ => (profile L t e : ℝ)) := by
    change Continuous (fun t : ℝ => 1 - Real.exp (-(t.toNNReal : ℝ) * (Bridge.boxKernel L e : ℝ)))
    fun_prop
  have hne : (u e : ℝ) ≠ (profile L b e : ℝ) := fun h => havoid (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hcont.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hh => iff_of_true hh.le h.le
  · exact (hcont.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hh =>
        iff_of_false (not_le.mpr hh) (not_le.mpr h)

private theorem sample_cluster_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    {u : Clock} (hfin : ∀ x, (Cl (sampled L c u) x).Finite) (havoid : ∀ e, u e ≠ profile L b e)
    (x : Site) :
    ∀ᶠ p : Finset Edge × ℝ in atTop ×ˢ 𝓝 (b : ℝ),
      Cl (sampled L p.2 u ∩ p.1) x = Cl (sampled L b u) x := by
  refine cluster_eventual (sampled_mono L hbc.le u) ?_ (hfin x) ?_
  · filter_upwards [tendsto_snd.eventually (Iio_mem_nhds (show (b:ℝ) < c from hbc))] with p hp
    exact inter_subset_left.trans (sampled_mono L hp.le u)
  intro e
  have ha := sampled_eventual_edge L b u e (havoid e)
  filter_upwards [tendsto_snd.eventually ha, tendsto_fst.eventually (eventually_ge_atTop {e})]
    with p ht he
  simpa [Finset.singleton_subset_iff.mp he] using ht

private noncomputable abbrev sz (A : Set Site) : ℝ≥0∞ := A.encard
private noncomputable abbrev rate (L : ℕ) (e : Edge) : ℝ≥0∞ := (Bridge.boxKernel L e : ℝ≥0∞)

open Classical in
private noncomputable def boundRow (L : ℕ) (ω : Bond → Bool) (a b : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω 0 then rate L s(a,b) * (sz (cluster ω 0) + sz (cluster ω b)) else 0

private theorem rate_pair (L : ℕ) (a b : Site) :
    rate L s(a,b) = ENNReal.ofReal (interaction L (b-a)) := by
  rw [← Bridge.coe_boxKernel_mk, ENNReal.ofReal_coe_nnreal]

private theorem boundRow_measurable (L : ℕ) (a b : Site) :
    Measurable (fun ω => boundRow L ω a b) := by
  exact (measurable_const.mul ((Auxiliary2965.measurable_size 0).add (Auxiliary2965.measurable_size b))).ite
    (Auxiliary2965.measurable_mem 0 a) measurable_const

private theorem secondMoment_finite_from_ui {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : volumeMoment L b 2 < ⊤ := by
  let m : (Bond → Bool) → ℝ≥0∞ := fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2
  have hm : Measurable m := measurable_encard_cluster.pow_const 2
  have hUI := (subcritical_uniform_integrability hL hb).2.1 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hUI.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp)))
  let S := {ω | (N : ℝ≥0∞) ≤ m ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have ht : (∫⁻ ω in S, m ω ∂percolationMeasure L b) < 1 :=
    calc
      _ ≤ ⨆ (_ : b ≤ b), ∫⁻ ω in S, m ω ∂percolationMeasure L b :=
        le_iSup (fun _ : b ≤ b => ∫⁻ ω in S, m ω ∂percolationMeasure L b) le_rfl
      _ ≤ ⨆ (t : ℝ≥0) (_ : t ≤ b), ∫⁻ ω in S, m ω ∂percolationMeasure L t :=
        le_iSup (fun t : ℝ≥0 => ⨆ (_ : t ≤ b), ∫⁻ ω in S, m ω ∂percolationMeasure L t) b
      _ < 1 := hN N le_rfl
  have hc : (∫⁻ ω in Sᶜ, m ω ∂percolationMeasure L b) ≤ N := by
    calc _ ≤ ∫⁻ _ in Sᶜ, (N : ℝ≥0∞) ∂percolationMeasure L b := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS.compl] with ω hω
          exact le_of_lt (lt_of_not_ge hω)
         _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact mul_le_of_le_one_right' prob_le_one
  change (∫⁻ ω, m ω ∂percolationMeasure L b) < ⊤
  rw [← lintegral_add_compl m hS]
  exact ENNReal.add_lt_top.mpr ⟨ht.trans (by simp), hc.trans_lt (by simp)⟩

private theorem boundRow_int {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' p : Site × Site, boundRow L ω p.1 p.2 ∂percolationMeasure L β) < ⊤ := by
  classical
  let S := fun ω => sz (cluster ω 0)
  let H := fun (ω : Bond → Bool) (a b : Site) =>
    (cluster ω 0).indicator (fun a => rate L s(a,b) * (2*S ω)) a
  have hpt ω a b : boundRow L ω a b ≤ H ω a b + Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b := by
    by_cases ha : a ∈ cluster ω 0 <;> by_cases hb : b ∈ cluster ω 0
    · simp only [boundRow, ha, ite_true, H, Set.indicator_of_mem, Auxiliary2965.pairRow, hb,
        not_true_eq_false, and_false, ite_false, add_zero, cluster_eq_of_mem hb, S, two_mul]
      rfl
    · simp only [boundRow, ha, ite_true, H, Set.indicator_of_mem, Auxiliary2965.pairRow, hb,
        not_false_eq_true, and_self, mul_one, rate_pair, S, mul_add, two_mul]
      gcongr
      exact le_add_self
    all_goals simp [boundRow, H, Auxiliary2965.pairRow, ha]
  have hH (ω) : (∑' p : Site × Site, H ω p.1 p.2) = 2 * S ω ^ 2 := by
    rw [tsum_prod']
    have hrow (a : Site) : (∑' b, H ω a b) = (cluster ω 0).indicator (fun _ => 2*S ω) a := by
      by_cases ha : a ∈ cluster ω 0
      · simp only [H, Set.indicator_of_mem ha, ENNReal.tsum_mul_right, rate_pair, Auxiliary2965.rate_row L a hL, one_mul]
      · simp [H, ha]
    simp_rw [hrow]
    rw [← tsum_subtype, ENNReal.tsum_set_const]
    dsimp only [S, sz]
    ring
  calc
    _ ≤ ∫⁻ ω, (2*S ω^2 + ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b)
      ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← hH, ← tsum_prod' (f := fun p : Site × Site => Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 p.1 p.2), ← tsum_add]
      exact tsum_le_tsum (fun p => hpt ω p.1 p.2)
    _ = 2*volumeMoment L β 2 + Auxiliary2965.mergerRows L β := by
      have hm : Measurable (fun ω => S ω ^ 2) := measurable_encard_cluster.pow_const 2
      have hm2 : Measurable (fun ω => 2 * S ω ^ 2) := measurable_const.mul hm
      rw [lintegral_add_left hm2, lintegral_const_mul _ hm]
      rfl
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (secondMoment_finite_from_ui hL hβ),
      Auxiliary2965.mergerRows_lt_top hL hβ⟩

open PercLib.Percolation.Bond in
private theorem increment_bound {L : ℕ} (g : Set Site → ℝ) (C : ℝ≥0∞)
    (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) {v w : Set Edge} (hvw : v ⊆ w)
    (hw : ∀ x, (Cl w x).Finite) (a b : Site) :
    ‖(Bridge.boxKernel L s(a,b) : ℝ) * (g (Cl (insert s(a,b) v) 0) - g (Cl v 0))‖ₑ ≤
      (2*C) * (boundRow L (Bridge.toBondConfig w) a b + boundRow L (Bridge.toBondConfig w) b a) := by
  classical
  have hs (x) : sz (Cl v x) ≤ sz (Cl w x) := by
    exact_mod_cast encard_le_encard (PercLib.Percolation.Bond.cluster_mono hvw x)
  have hf (x) := (hw x).subset (PercLib.Percolation.Bond.cluster_mono hvw x)
  have hside (x y : Site) (hx : (0 : Site) ∈ Cl v x) :
      ‖(Bridge.boxKernel L s(x,y) : ℝ) * (g (Cl (insert s(x,y) v) 0) - g (Cl v 0))‖ₑ ≤
        (2*C) * boundRow L (Bridge.toBondConfig w) x y := by
    have heq : Cl v 0 = Cl v x := (connected_cluster_eq v x 0 hx).symm
    have hxw : x ∈ Cl w 0 := PercLib.Percolation.Bond.cluster_mono hvw 0 ((PercLib.Percolation.Bond.mem_cluster_comm v _ _).1 hx)
    simp only [boundRow, Bridge.cluster_toBondConfig, Cl] at hxw ⊢
    rw [ite_eq_left hxw, eNorm_mul, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, cluster_insert_of_mem v x y 0 (Or.inl hx)]
    have hu : sz (Cl v x ∪ Cl v y) ≤ sz (Cl v 0) + sz (Cl v y) := by
      rw [heq]
      exact_mod_cast encard_union_le (Cl v x) (Cl v y)
    calc
      _ ≤ rate L s(x,y) * (C * (sz (Cl w 0) + sz (Cl w y)) + C * (sz (Cl w 0) + sz (Cl w y))) := by
        refine mul_le_mul_right (eNorm_sub_le.trans (add_le_add ?_ ?_)) _
        · exact (hg _ ((hf x).union (hf y))).trans (mul_le_mul_right (hu.trans (add_le_add (hs 0) (hs y))) C)
        · exact (hg _ (hf 0)).trans (mul_le_mul_right ((hs 0).trans le_self_add) C)
      _ = _ := by dsimp only [Cl, rate]; ring
  by_cases ha : (0 : Site) ∈ Cl v a
  · exact (hside a b ha).trans (mul_le_mul_right le_self_add _)
  by_cases hb : (0 : Site) ∈ Cl v b
  · rw [Sym2.eq_swap]
    exact (hside b a hb).trans (mul_le_mul_right le_add_self _)
  dsimp only [Cl]
  rw [cluster_insert_of_not_mem v a b 0 (fun h => h.elim ha hb), sub_self, mul_zero, eNorm_zero]
  exact bot_le

private noncomputable def edgeBound (L : ℕ) (C : ℝ≥0∞) (ω : Bond → Bool) (e : Edge) :=
  (2*C) * (boundRow L ω e.out.1 e.out.2 + boundRow L ω e.out.2 e.out.1)

private theorem edgeBound_measurable (L : ℕ) (C : ℝ≥0∞) :
    Measurable (fun ω => ∑' e, edgeBound L C ω e) :=
  Measurable.tsum (fun e => measurable_const.mul
    ((boundRow_measurable L e.out.1 e.out.2).add (boundRow_measurable L e.out.2 e.out.1)))

private theorem edgeBound_int {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    (∫⁻ ω, ∑' e, edgeBound L C ω e ∂percolationMeasure L b) < ⊤ := by
  let B := fun ω (p : Site × Site) => boundRow L ω p.1 p.2
  have hinj : Function.Injective (fun e : Edge => e.out) := fun e f h => by
    simpa only [Sym2.mk_fst_out_snd_out] using congrArg (fun p : Site × Site => s(p.1,p.2)) h
  have hsum (ω) : (∑' e, edgeBound L C ω e) ≤ (2*C*2) * ∑' p, B ω p := by
    simp only [edgeBound, ENNReal.tsum_mul_left, tsum_add]
    rw [mul_assoc (2*C) 2, two_mul (∑' p, B ω p)]
    apply mul_le_mul_right
    apply add_le_add (tsum_comp_le_tsum_of_injective hinj (B ω))
    exact tsum_comp_le_tsum_of_injective ((Equiv.prodComm Site Site).injective.comp hinj) (B ω)
  apply (lintegral_mono hsum).trans_lt
  have hm : Measurable (fun ω => ∑' p, B ω p) := Measurable.tsum fun p => boundRow_measurable L p.1 p.2
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top (by finiteness) (boundRow_int hL hb)

@[expose] noncomputable def openDelta (L : ℕ) (g : Set Site → ℝ) (v : Set (Sym2 Site))
    (e : Sym2 Site) : ℝ :=
  (Bridge.boxKernel L e : ℝ) *
    (g (PercLib.Percolation.Bond.cluster (insert e v) 0) -
      g (PercLib.Percolation.Bond.cluster v 0))

private theorem openDelta_bound {L : ℕ} (g : Set Site → ℝ) (C : ℝ≥0∞)
    (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) {v w : Set Edge} (h : v ⊆ w)
    (hw : ∀ x, (Cl w x).Finite) (e : Edge) :
    ‖openDelta L g v e‖ₑ ≤ edgeBound L C (Bridge.toBondConfig w) e := by
  simpa only [openDelta, edgeBound, Sym2.mk_fst_out_snd_out] using
    increment_bound (L := L) g C hg h hw e.out.1 e.out.2

private theorem openDelta_eventual {ι : Type*} {l : Filter ι} {v : ι → Set Edge} {w : Set Edge}
    (h : ∀ x, ∀ᶠ i in l, Cl (v i) x = Cl w x) (L : ℕ) (g : Set Site → ℝ) (e : Edge) :
    ∀ᶠ i in l, openDelta L g (v i) e = openDelta L g w e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    filter_upwards [h 0, h a, h b] with i h0 ha hb
    dsimp only [openDelta, Cl] at *
    by_cases hm : (0 : Site) ∈ Cl w a ∪ Cl w b
    · have hm' : (0 : Site) ∈ Cl (v i) a ∪ Cl (v i) b := by simpa only [Cl, ha, hb] using hm
      simp only [cluster_insert_of_mem _ _ _ _ hm',
        cluster_insert_of_mem _ _ _ _ hm, ha, hb, h0]
    · have hm' : (0 : Site) ∉ Cl (v i) a ∪ Cl (v i) b := by simpa only [Cl, ha, hb] using hm
      simp only [cluster_insert_of_not_mem _ _ _ _ hm',
        cluster_insert_of_not_mem _ _ _ _ hm, h0]

private theorem measurable_Cl (x : Site) : Measurable (fun v => Cl v x) :=
  measurable_set_iff.mpr fun y => measurableSet_setOfPred.mp (PercLib.Percolation.Bond.measurableSet_conn x y)

private theorem openDelta_meas {L : ℕ} {g : Set Site → ℝ} (hm : Measurable g) (e : Edge) :
    Measurable (fun v => openDelta L g v e) := by
  have he : Measurable (fun v : Set Edge => insert e v) := by
    simpa only [singleton_union, id_eq] using (measurable_const (a := ({e} : Set Edge))).union measurable_id
  exact measurable_const.mul (((hm.comp (measurable_Cl 0)).comp he).sub (hm.comp (measurable_Cl 0)))

private theorem generator_limit {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) :
    Tendsto (fun p : Finset Edge × ℝ => ∫ u, ∑ e ∈ p.1,
      openDelta L g (sampled L p.2 u ∩ p.1) e ∂clocks)
      (atTop ×ˢ 𝓝 (b : ℝ)) (𝓝 (∫ u, ∑' e, openDelta L g (sampled L b u) e ∂clocks)) := by
  classical
  let B := fun u => edgeBound L C (Bridge.toBondConfig (sampled L c u))
  let M := fun u => ∑' e, B u e
  have hmM : Measurable M := (edgeBound_measurable L C).comp (sample_config_mp L c).measurable
  have hi : (∫⁻ u, M u ∂clocks) < ⊤ := by
    dsimp only [M, B]
    rw [(sample_config_mp L c).lintegral_comp (edgeBound_measurable L C)]
    exact edgeBound_int hL hc hC
  have hM := ae_lt_top' hmM.aemeasurable hi.ne
  have hgood := sample_good hc b
  let V := fun (p : Finset Edge × ℝ) u => sampled L p.2 u ∩ (p.1 : Set Edge)
  let D := fun p u e => openDelta L g (V p u) e
  let E := fun (p : Finset Edge × ℝ) u e => if e ∈ p.1 then D p u e else 0
  let l : Filter (Finset Edge × ℝ) := atTop ×ˢ 𝓝 (b : ℝ)
  have hsub : ∀ᶠ p in l, ∀ u, V p u ⊆ sampled L c u := by
    filter_upwards [tendsto_snd.eventually (Iio_mem_nhds (show (b : ℝ) < c from hbc))] with p hp u
    exact inter_subset_left.trans (sampled_mono L hp.le u)
  have hbd (p) (u) (h : V p u ⊆ sampled L c u) (hf : ∀ x, (Cl (sampled L c u) x).Finite)
      (e : Edge) : ‖E p u e‖ₑ ≤ B u e := by
    dsimp only [E]
    split_ifs
    · exact openDelta_bound g C hg h hf e
    · simp
  have hEq (p) (u) : (∑' e, E p u e) = ∑ e ∈ p.1, D p u e := by
    rw [tsum_eq_sum (s := p.1) (fun e he => by simp [E, he])]
    exact Finset.sum_congr rfl fun e he => by simp [E, he]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => (M u).toReal)
  · exact Eventually.of_forall fun p => (Finset.measurable_fun_sum p.1 fun e _ =>
      (openDelta_meas hm e).comp ((sampled_mp L p.2).measurable.inter measurable_const)).aestronglyMeasurable
  · filter_upwards [hsub] with p hp
    filter_upwards [hgood, hM] with u hu huM
    change ‖∑ e ∈ p.1, D p u e‖ ≤ _
    rw [← hEq]
    have h := (eNorm_tsum_le_tsum_eNorm (f := E p u)).trans (tsum_le_tsum (hbd p u (hp u) hu.1))
    simpa only [toReal_eNorm] using ENNReal.toReal_mono huM.ne h
  · exact integrable_toReal_of_lintegral_ne_top hmM.aemeasurable hi.ne
  · filter_upwards [hgood, hM] with u hu huM
    change Tendsto (fun p => ∑ e ∈ p.1, D p u e) l _
    simp_rw [← hEq]
    apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal huM.ne)
    · intro e
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [tendsto_fst.eventually (eventually_ge_atTop {e}),
        openDelta_eventual (fun x => sample_cluster_limit hbc hu.1 hu.2 x) L g e] with p hp he
      simpa only [E, Finset.singleton_subset_iff.mp hp, ite_true] using he
    · filter_upwards [hsub] with p hp e
      have hBe : B u e ≠ ⊤ := ne_top_of_le_ne_top huM.ne (le_tsum (B u) e)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hBe (hbd p u (hp u) hu.1 e)

private theorem clock_moment {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    let M := fun u => C * sz (Cl (sampled L c u) 0)^k
    Measurable M ∧ (∫⁻ u, M u ∂clocks) < ⊤ := by
  let B := fun (ω : Bond → Bool) => C * sz (cluster ω 0)^k
  have hm : Measurable B := measurable_const.mul (measurable_encard_cluster.pow_const k)
  have hi : (∫⁻ ω, B ω ∂percolationMeasure L c) < ⊤ := by
    rw [show (∫⁻ ω, B ω ∂percolationMeasure L c) = C * volumeMoment L c k from lintegral_const_mul _ (measurable_encard_cluster.pow_const k)]
    exact ENNReal.mul_lt_top hC.lt_top (volumeMoment_lt_top hc k)
  simpa only [B, Function.comp_def, Bridge.cluster_toBondConfig, Cl] using
    And.intro (hm.comp (sample_config_mp L c).measurable) (((sample_config_mp L c).lintegral_comp hm).trans_lt hi)

private noncomputable def boxEdges (n : ℕ) : Finset Edge :=
  let U : Finset Site := Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))
  (U ×ˢ U).image (fun p => s(p.1, p.2))

private theorem mem_boxEdges (n : ℕ) (e : Edge) :
    e ∈ boxEdges n ↔ ∀ a ∈ e, ∀ i, |a i| ≤ (n : ℤ) := by
  classical
  let U : Finset Site := Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))
  change e ∈ (U ×ˢ U).image (fun p => s(p.1, p.2)) ↔ _
  have hs (a : Site) : a ∈ U ↔ ∀ i, |a i| ≤ (n : ℤ) := by
    change a ∈ Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ)) ↔ _
    rw [Finset.mem_Icc]
    exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro h a ha
      obtain ⟨⟨u, v⟩, huv, he⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_product.mp huv
      rw [← he] at ha
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact (hs _).mp hh.1
      · exact (hs _).mp hh.2
    · intro h
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨(hs x).mpr (h x (Sym2.mem_mk_left x y)),
          (hs y).mpr (h y (Sym2.mem_mk_right x y))⟩, rfl⟩

private theorem cutoff_cluster_ae_eventually {v : Set Edge} (L : ℕ) (hv : (Cl v 0).Finite) :
    ∀ᶠ I : Finset Edge in atTop, Cl (v ∩ I) 0 = Cl v 0 := by
  classical
  have hf : ((Cl v 0) ×ˢ (Set.univ : Set (Fin 6))).Finite :=
    hv.prod (Set.finite_univ)
  obtain ⟨R, hR⟩ := (hf.image (fun p : Site × Fin 6 => (p.1 p.2).natAbs)).bddAbove
  have hr (x : Site) (hx : x ∈ Cl v 0) (i : Fin 6) : |x i| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hR (show (x i).natAbs ∈ _ from ⟨(x, i), ⟨hx, Set.mem_univ _⟩, rfl⟩)
  let n := R + L
  let ω := Bridge.toBondConfig v
  have hinside : ∀ x ∈ cluster ω 0, ∀ i, |x i - (0 : Site) i| ≤ (R : ℤ) := by
    intro x hx i
    rw [show (0 : Site) i = 0 by rfl, sub_zero]
    exact hr x (by simpa only [ω, Bridge.cluster_toBondConfig] using hx) i
  have hmargin : ∀ i, |(0 : Site) i| + (R : ℤ) + (L : ℤ) ≤ (n : ℤ) := by
    intro i
    simp [n]
  have h :=
    ((box_truncation_of_inputs
      (fun _ hL _ hb => subcritical_uniform_integrability hL hb) L).1 n R 0 ω hmargin).2 hinside
  have hcfg : Bridge.toBondConfig (v ∩ (boxEdges n : Set Edge)) =
      (fun e : Bond => if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false) := by
    classical
    funext e
    simp only [Bridge.toBondConfig, Set.mem_inter_iff, Finset.mem_coe, mem_boxEdges]
    by_cases he : ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ)
    · rw [ite_eq_left he]
      change decide _ = decide ((e : Bond).1 ∈ v)
      by_cases hve : (e : Bond).1 ∈ v
      · simpa only [hve, true_and, decide_true, decide_eq_true_eq] using he
      · simp [hve]
    · simp [he]
  have h' : Cl (v ∩ (boxEdges n : Set Edge)) 0 = Cl v 0 := by
    simp only [Cl, ← Bridge.cluster_toBondConfig, hcfg]
    exact h
  filter_upwards [eventually_ge_atTop (boxEdges n)] with I hI
  apply (PercLib.Percolation.Bond.cluster_mono inter_subset_left 0).antisymm
  change Cl v 0 ⊆ Cl (v ∩ (I : Set Edge)) 0
  rw [← h']
  exact PercLib.Percolation.Bond.cluster_mono
    (inter_subset_inter_right v (show (boxEdges n : Set Edge) ⊆ I from hI)) 0

private theorem value_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) :
    Tendsto (fun S : Finset Edge => ∫ u, g (Cl (sampled L b u ∩ S) 0) ∂clocks)
      atTop (𝓝 (∫ u, g (Cl (sampled L b u) 0) ∂clocks)) := by
  let M := fun u => C * sz (Cl (sampled L c u) 0)
  obtain ⟨hmM,hi⟩ : Measurable M ∧ (∫⁻ u, M u ∂clocks) < ⊤ := by simpa only [pow_one] using clock_moment hc 1 C hC
  apply tendsto_integral_filter_of_dominated_convergence (fun u => (M u).toReal)
  · exact Eventually.of_forall fun S => ((hm.comp (measurable_Cl 0)).comp
      ((sampled_mp L b).measurable.inter measurable_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun S => by
      filter_upwards [sample_good hc b, ae_lt_top' hmM.aemeasurable hi.ne] with u hu huM
      have h := PercLib.Percolation.Bond.cluster_mono
        (show sampled L b u ∩ (S : Set Edge) ⊆ sampled L c u from inter_subset_left.trans (sampled_mono L hbc.le u)) 0
      have hsz : sz (Cl (sampled L b u ∩ S) 0) ≤ sz (Cl (sampled L c u) 0) := by exact_mod_cast encard_le_encard h
      have hle : ‖g (Cl (sampled L b u ∩ S) 0)‖ₑ ≤ M u := by
        exact
          (hg _ ((hu.1 0).subset h)).trans (mul_le_mul_right hsz C)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono huM.ne hle
  · exact integrable_toReal_of_lintegral_ne_top hmM.aemeasurable hi.ne
  · filter_upwards [sample_good hc b] with u hu
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [cutoff_cluster_ae_eventually L ((hu.1 0).subset
      (PercLib.Percolation.Bond.cluster_mono (sampled_mono L hbc.le u) 0))] with S h
    exact congrArg g h

private theorem sample_integral (L : ℕ) (t : ℝ) {g : Set Edge → ℝ} (hm : Measurable g) :
    (∫ v, g v ∂prodBernoulli (profile L t)) = ∫ u, g (sampled L t u) ∂clocks := by
  have h := sampled_mp L t
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]

private theorem root_integral_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ) (t : ℝ) {g : Set Site → E} (hm : StronglyMeasurable g) :
    (∫ ω, g (cluster ω 0) ∂percolationMeasure L t.toNNReal) = ∫ u, g (Cl (sampled L t u) 0) ∂clocks := by
  have H := sample_config_mp L t.toNNReal
  have h : StronglyMeasurable (fun ω => g (cluster ω 0)) := hm.comp_measurable (Bridge.measurable_cluster 0)
  rw [← H.map_eq, integral_map H.measurable.aemeasurable h.aestronglyMeasurable]
  have he : sampled L (t.toNNReal : ℝ) = sampled L t := by
    funext u
    ext e
    simp only [sampled, profile, Set.mem_ofPred_eq, Real.toNNReal_coe]
  simp only [he, Bridge.cluster_toBondConfig, Cl]

/-- Infinite-volume opening formula for a measurable observable with linear growth
on finite rooted clusters, including the right derivative at intensity zero. -/
theorem rooted_opening_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * (A.encard : ℝ≥0∞)) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, g (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ v, ∑' e, openDelta L g v e
        ∂prodBernoulli (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b)) (Ici 0) (b : ℝ) := by
  classical
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : b < c := by exact_mod_cast hbc
  let S := Ici 0 ∩ Iio (c : ℝ)
  have htS : S ∈ 𝓝[Ici 0] (b : ℝ) := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (b : ℝ) < c from hbc')))
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) _ htS
  let f := fun (I : Finset Edge) t => ∫ v, g (Cl (v ∩ I) 0) ∂prodBernoulli (profile L t)
  let df := fun (I : Finset Edge) t => ∫ v, ∑ e ∈ I, openDelta L g (v ∩ I) e ∂prodBernoulli (profile L t)
  apply derivative_limit (l := atTop) S ((convex_Ici 0).inter (convex_Iio _)) _ ⟨b.coe_nonneg,hbc'⟩ f df
  · intro I t ht
    have h := cutoff_generator L I (fun v => g (Cl v 0)) t.toNNReal
    dsimp only at h
    rw [Real.coe_toNNReal _ ht.1] at h
    exact h.mono inter_subset_left
  · intro t ht
    have ht0 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
    have htc : t.toNNReal < c := by change (t.toNNReal : ℝ) < c; rw [ht0]; exact ht.2
    have hp := value_limit htc hc hm hC hg
    have hlaw := root_integral_clock L t hm.stronglyMeasurable
    rw [ht0, ← hlaw] at hp
    convert hp using 1
    funext I
    exact sample_integral L t ((hm.comp (measurable_Cl 0)).comp (measurable_id.inter measurable_const))
  · have hh := (generator_limit hL hbc' hc hm hC hg).mono_left
        (Filter.prod_mono le_rfl (show 𝓝[S] (b : ℝ) ≤ 𝓝 (b : ℝ) from nhdsWithin_le_nhds))
    convert hh using 2
    · rename_i p
      exact sample_integral L p.2 (Finset.measurable_fun_sum p.1 (fun e _ =>
        (openDelta_meas hm e).comp (measurable_id.inter measurable_const)))
    · simpa only [profile, Real.toNNReal_coe, openDelta, Cl] using
        sample_integral L b (Measurable.tsum (fun e => openDelta_meas hm e))

open PercLib.Percolation.Bond in
/-- The boundary expression for the derivative of an anchored cluster observable. -/
theorem boundary_opening (v : Set (Sym2 Site)) (L : ℕ) (g : Set Site → ℝ) (K : Finset Site)
    (hK : PercLib.Percolation.Bond.cluster v 0 = K) (hs : Summable (openDelta L g v)) :
    let term := fun p : K × ↥((K : Set Site)ᶜ) => interaction L ((p.2 : Site) - p.1) *
      (g ((K : Set Site) ∪ PercLib.Percolation.Bond.cluster v p.2) - g K)
    (∑' e, openDelta L g v e) = (∑' p, term p) ∧ Summable term := by
  intro term
  classical
  let edge := fun p : K × ↥((K : Set Site)ᶜ) => s((p.1 : Site),(p.2 : Site))
  have hinj : Function.Injective edge := Auxiliary57.boundary_pair_injective K _ disjoint_compl_left
  let d := fun e => (Bridge.boxKernel L e : ℝ) * (g (PercLib.Percolation.Bond.cluster (insert e v) 0) - g (PercLib.Percolation.Bond.cluster v 0))
  have hmem (x : Site) : x ∈ PercLib.Percolation.Bond.cluster v 0 ↔ x ∈ K := by rw [hK]; rfl
  have hz (e) (he : e ∉ Set.range edge) : d e = 0 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have heq (z : Site) (hz : z ∈ K) : PercLib.Percolation.Bond.cluster v z = PercLib.Percolation.Bond.cluster v 0 := (connected_cluster_eq v 0 z ((hmem z).2 hz)).symm
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · have h0 : (0 : Site) ∈ PercLib.Percolation.Bond.cluster v x := (PercLib.Percolation.Bond.mem_cluster_comm v 0 x).1 ((hmem x).2 hx)
        change _ * (g (PercLib.Percolation.Bond.cluster (insert s(x,y) v) 0) - g (PercLib.Percolation.Bond.cluster v 0)) = 0

        rw [cluster_insert_of_mem v x y 0 (Or.inl h0), heq x hx, heq y hy, union_self, sub_self, mul_zero]
      · exact (he ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩).elim
      · exact (he ⟨(⟨y,hy⟩,⟨x,hx⟩),Sym2.eq_swap⟩).elim
      · have h0 : (0 : Site) ∉ PercLib.Percolation.Bond.cluster v x ∪ PercLib.Percolation.Bond.cluster v y := by
          rintro (h|h)
          · exact hx ((hmem x).1 ((PercLib.Percolation.Bond.mem_cluster_comm v x 0).1 h))
          · exact hy ((hmem y).1 ((PercLib.Percolation.Bond.mem_cluster_comm v y 0).1 h))
        simp only [d, cluster_insert_of_not_mem v x y 0 h0, sub_self, mul_zero]
  have ht (p : K × ↥((K : Set Site)ᶜ)) : d (edge p) = term p := by
    rcases p with ⟨a, b⟩
    have ha : (a : Site) ∈ PercLib.Percolation.Bond.cluster v 0 := (hmem a).2 a.2
    have heq : PercLib.Percolation.Bond.cluster v a = K := (connected_cluster_eq v 0 a ha).symm.trans hK
    have h0 := (PercLib.Percolation.Bond.mem_cluster_comm v 0 a).1 ha
    simp only [term, d, edge, cluster_insert_of_mem v a b 0 (Or.inl h0), Bridge.coe_boxKernel_mk, heq, hK]
  refine ⟨?_, (hs.comp_injective hinj).congr ht⟩
  change (∑' e, d e) = _
  rw [← Function.Injective.tsum_eq hinj (f := d) (fun e h => by_contra fun nh => h (hz e nh))]
  exact tsum_congr ht

theorem opening_integrable {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * (A.encard : ℝ≥0∞)) :
    let μ := prodBernoulli (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b)
    Integrable (fun v => ∑' e, openDelta L g v e) μ ∧
      ∀ᵐ v ∂μ, (∀ x, (PercLib.Percolation.Bond.cluster v x).Finite) ∧
        Summable (openDelta L g v) := by
  intro μ
  let M := fun v => ∑' e, edgeBound L C (Bridge.toBondConfig v) e
  have hmp : MeasurePreserving Bridge.toBondConfig μ (percolationMeasure L b) :=
    ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  have hmM : Measurable M := (edgeBound_measurable L C).comp hmp.measurable
  have hi : (∫⁻ v, M v ∂μ) < ⊤ := by
    rw [show (∫⁻ v, M v ∂μ) = _ from hmp.lintegral_comp (edgeBound_measurable L C)]
    exact edgeBound_int hL hb hC
  have hf : ∀ᵐ v ∂μ, ∀ x, (Cl v x).Finite := by
    simpa only [Cl, Bridge.cluster_toBondConfig] using
      hmp.quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hb)
  have hbound : ∀ᵐ v ∂μ, (∑' e, ‖openDelta L g v e‖ₑ) ≤ M v :=
    hf.mono fun v hv => tsum_le_tsum (openDelta_bound g C hg Subset.rfl hv)
  refine ⟨⟨(Measurable.tsum (openDelta_meas hm)).aestronglyMeasurable,
    (lintegral_mono_ae (hbound.mono fun _ hv => eNorm_tsum_le_tsum_eNorm.trans hv)).trans_lt hi⟩,
    ?_⟩
  filter_upwards [hf, hbound, ae_lt_top hmM hi.ne] with v hv hle htop
  exact ⟨hv, (tsum_eNorm_ne_top_iff_summable_norm.mp (hle.trans_lt htop).ne).of_norm⟩

private theorem attachment_shift (L : ℕ) (s : ℝ≥0) (A : Finset Site) (z : Site) :
    attachRate L s 1 (A.image (· + z)) = attachRate L s 1 A := by
  classical
  have hmem (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by
    simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z))
    (fun x : Site => (not_congr (hmem x)).symm)
  have hm : attachMoment L s (A.image (· + z)) 1 = attachMoment L s A 1 := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) *
      offMoment L s (A.image (· + z)) 1 ((x : Site) + z) = _
    rw [Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
  simp only [attachRate, hm, Finset.card_image_of_injective _ (add_left_injective z)]

theorem excess_shift (L : ℕ) (s : ℝ≥0) (z : Site) (A : Set Site) :
    finLift (fun B => max (attachRate L s 1 B - 3 / 2) 0) ((· + z) '' A) =
      finLift (fun B => max (attachRate L s 1 B - 3 / 2) 0) A := by
  classical
  by_cases ha : A.Finite
  · obtain ⟨K, rfl⟩ := ha.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe, attachment_shift]
  · have hi : ¬ ((· + z) '' A).Finite :=
      fun h => ha ((finite_image_iff (add_left_injective z).injOn).mp h)
    simp only [finLift, dite_eq_right ha, dite_eq_right hi]

end Z6.Auxiliary836
