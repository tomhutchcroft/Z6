module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Common.PairBracket
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.External.BK
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Path vertices in the middle alternating block -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2983
namespace AlternatingMiddlePathVertexEstimates

open TreeWitnesses

abbrev Config := Bond → Bool

variable {L : ℕ} {β : ℝ≥0}

abbrev pathAt (η : Config) (b c u : Site) :=
  ∃ p : (openGraph η).Walk b c, p.IsPath ∧ u ∈ p.support

noncomputable abbrev pathCount : ContactMultiplier := fun η E b c =>
  (((∑' u : E, if pathAt η b c u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)

noncomputable abbrev markCount : ContactMultiplier := fun η E b _ =>
  (((∑' v : E, ∑' u : E, if pathAt η b v u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)

abbrev connect (A : Finset Site) (x y : Site) :=
  {ω : Config | y ∈ clusterOff A ω x}

private theorem split_path {U : Finset Site} {ω : Config} {b c u : Site}
    (hb : b ∉ U) (hc : c ∉ U) (hp : pathAt (closeAt U ω) b c u) :
    ω ∈ DisjointOccurrence (connect U b u) (connect U c u) := by
  obtain ⟨p, h, hu⟩ := hp
  obtain ⟨r, s, he⟩ := List.append_of_mem hu
  have hh : p.support.head? = some b := by rw [← p.cons_tail_support]; rfl
  have hl : p.support.getLast? = some c := by
    rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]
  have hp' : p.support.IsChain (adj (closeAt U ω)) := p.isChain_adj_support
  have hU (x) (hx : x ∈ p.support) := Auxiliary257.notMem_of_mem_cluster_closeAt hb
    (Auxiliary227.mem_cluster_of_chain _ hp' hh x hx)
  obtain ⟨hr, hr', -, hr'', hs, hs', -, hs'', hd, -⟩ :=
    split_facts (fun _ _ h => adj_ne h) he hh hp' h.support_nodup
  rw [he] at hU
  have hrU (x) (hx : x ∈ r ++ [u]) : x ∉ U :=
    hU x (by simp only [List.mem_append, List.mem_singleton] at hx; simp; grind)
  have hsU (x) (hx : x ∈ u :: s) : x ∉ U := hU x (List.mem_append_right _ hx)
  obtain ⟨ho, hf⟩ := Auxiliary227.chain_witness hr' hrU hr hr''
  obtain ⟨ho', hf'⟩ := Auxiliary227.chain_witness hs' hsU hs (hs''.trans hl)
  exact ⟨_, _, Auxiliary227.disjoint_toBonds hd,
    fun e h => Bool.le_iff_imp.mp (Auxiliary227.closeAt_le U ω e) (ho e h),
    fun e h => Bool.le_iff_imp.mp (Auxiliary227.closeAt_le U ω e) (ho' e h),
    fun η h => ⟨hb, hf η h⟩, fun η h => ⟨hc, (mem_cluster_comm ..).mp (hf' η h)⟩⟩

noncomputable abbrev W (L : ℕ) (A : Finset Site) (b : Site) :=
  ENNReal.ofReal (attachWeight L A b)

private theorem cast_le (x : ℝ≥0∞) : ‖(x.toReal : ℂ)‖ₑ ≤ x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem kernel_le {ι : Type} [Countable ι] (L : ℕ) (β : ℝ≥0)
    (A H : Finset Site) (f : ContactMultiplier) (E : Site → Site → ι → Set Config)
    (hf : ∀ (ω : Config) (b c : Site), b ∉ A ∪ H → c ∈ cluster (closeAt (A ∪ H) ω) b →
      ‖f (closeAt (A ∪ H) ω) (cluster (closeAt (A ∪ H) ω) b) b c‖ₑ ≤
        ∑' i, (E b c i).indicator (fun _ => (1 : ℝ≥0∞)) ω) :
    ‖markedContactKernel L β f A H‖ₑ ≤ ∑' b, ∑' c,
      W L A b * W L H c * ∑' i, percolationMeasure L β (E b c i) := by
  let U := A ∪ H
  let μ := percolationMeasure L β
  let q (b c : Site) (i : ι) := (toMeasurable μ (E b c i)).indicator (fun _ => (1 : ℝ≥0∞))
  have hq (b c i) : Measurable (q b c i) :=
    measurable_const.indicator (measurableSet_toMeasurable ..)
  unfold markedContactKernel
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans
    (b := ∫⁻ ω, ∑' b, ∑' c, W L A b * W L H c * ∑' i, q b c i ω ∂μ) ?_ ?_)
  · refine lintegral_mono fun ω => ?_
    let g (B : Set Site) (b c : Site) := W L A b * W L H c * ‖f (closeAt U ω) B b c‖ₑ
    refine le_trans (b := ∑' B : clustersOff U ω, ∑' b : B.val, ∑' c : B.val, g B b c) ?_ ?_
    · refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun B =>
        eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun b =>
          eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun c => ?_)))
      simp only [g, W, U, eNorm_mul]
      rw [← ofReal_norm (x := (attachWeight L A b : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg (Auxiliary257.attachWeight_nonneg ..),
        ← ofReal_norm (x := (attachWeight L H c : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg (Auxiliary257.attachWeight_nonneg ..)]
    rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun B b => ∑' c : B, g B b c)]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun b => b ∉ U)) _)
    refine tsum_le_tsum fun b => le_trans ?_ (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun c => c ∈ cluster (closeAt U ω) b)) _)
    refine tsum_le_tsum fun c => mul_le_mul_right ((hf ω b c b.2 c.2).trans
      (tsum_le_tsum fun i => ?_)) _
    exact Set.indicator_le_indicator_of_subset (subset_toMeasurable μ _) (fun _ => zero_le) _
  · rw [lintegral_tsum (f := fun b ω => ∑' c, W L A b * W L H c * ∑' i, q b c i ω) (fun b => (Measurable.tsum fun c =>
      measurable_const.mul (Measurable.tsum (hq b c))).aemeasurable)]
    refine le_of_eq (tsum_congr fun b => ?_)
    rw [lintegral_tsum (f := fun c ω => W L A b * W L H c * ∑' i, q b c i ω) (fun c =>
      (measurable_const.mul (Measurable.tsum (hq b c))).aemeasurable)]
    refine tsum_congr fun c => ?_
    rw [lintegral_const_mul _ (Measurable.tsum (hq b c)),
      lintegral_tsum (fun i => (hq b c i).aemeasurable)]
    simp only [q, lintegral_indicator_const (measurableSet_toMeasurable ..),
      measure_toMeasurable, one_mul, μ]

private theorem plain_le (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    ‖markedContactKernel L β pathCount A H‖ₑ ≤
      ∑' b, ∑' c, W L A b * W L H c *
      ∑' u, twoPointOff L β A b u * twoPointOff L β H c u := by
  refine (kernel_le L β A H pathCount (fun b c u =>
    DisjointOccurrence (connect (A ∪ H) b u) (connect (A ∪ H) c u)) ?_).trans ?_
  · intro ω b c hb hc
    refine (cast_le _).trans (le_trans ?_
      (tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun u => u ∈ cluster (closeAt (A ∪ H) ω) b)) _))
    refine tsum_le_tsum fun u => ?_
    split
    next h => exact le_of_eq (Set.indicator_of_mem
      (split_path hb (Auxiliary257.notMem_of_mem_cluster_closeAt hb hc) h) (fun _ => (1 : ℝ≥0∞))).symm
    next => exact zero_le
  · refine tsum_le_tsum fun b => tsum_le_tsum fun c => mul_le_mul_right
      (tsum_le_tsum fun u => ?_) _
    exact (percolationMeasure_bk L β (Auxiliary227.isUpperSet_mem_clusterOff _ _ _)
      (Auxiliary227.isUpperSet_mem_clusterOff _ _ _)).trans (mul_le_mul'
        (measure_mono fun ω h => Auxiliary227.clusterOff_mono Finset.subset_union_left ω b h)
        (measure_mono fun ω h => Auxiliary227.clusterOff_mono Finset.subset_union_right ω c h))

private theorem convolution (L : ℕ) (A H : Finset Site) (p q : Site → Site → ℝ≥0∞) :
    (∑' z : Site, ∑' b, ∑' c, W L A b * W L (z +ᵥ H) c *
      ∑' u : Site, p b u * q (c-z) (u-z)) =
      (∑' b, W L A b * ∑' u, p b u) * (∑' c, W L H c * ∑' u, q c u) := by
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hz (z : Site) :
      (∑' c, W L A b * W L (z +ᵥ H) c * ∑' u : Site, p b u * q (c-z) (u-z)) =
      ∑' c, W L A b * W L H c * ∑' u : Site, p b u * q c (u-z) := by
    rw [← (Equiv.addRight z).tsum_eq]
    simp only [Equiv.coe_addRight, W, Auxiliary257.finset_vadd_eq_image,
      Auxiliary227.attachWeight_image, add_sub_cancel_right]
  simp_rw [hz]
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  have hu (u : Site) : (∑' z : Site, q c (u-z)) = ∑' v, q c v :=
    (Equiv.subLeft u).tsum_eq _
  simp_rw [ENNReal.tsum_mul_left, hu, ENNReal.tsum_mul_right]
  ring

private theorem full_sum (L : ℕ) (β : ℝ≥0) (A : Finset Site) (k : ℕ) (hk : k ≠ 0) :
    (∑' b, W L A b * offMoment L β A k b) = attachMoment L β A k := by
  symm
  apply tsum_subtype_eq_of_support_subset (s := {b | b ∉ A})
    (f := fun b => W L A b * offMoment L β A k b)
  intro b hb
  exact fun h => hb (by simp [offMoment_of_mem L β h hk])

private theorem unmarked (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    (∑' z : Site, ‖markedContactKernel L β pathCount A (z +ᵥ H)‖ₑ) ≤
      attachMoment L β A 1 * attachMoment L β H 1 := by
  rw [← full_sum L β A 1 one_ne_zero, ← full_sum L β H 1 one_ne_zero]
  simp_rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
  rw [← convolution]
  refine tsum_le_tsum fun z => (plain_le L β A _).trans_eq ?_
  refine tsum_congr fun b => tsum_congr fun c => congrArg (_ * ·) (tsum_congr fun u => ?_)
  have h := Auxiliary77.off_shift L β H (c-z) (u-z) z
  rw [sub_add_cancel, sub_add_cancel, Finset.map_eq_image] at h
  rw [Auxiliary257.finset_vadd_eq_image, ← h]
  rfl

abbrev triple (U : Finset Site) (x y z : Site) :=
  connect U x y ∩ connect U x z

private theorem forces_chain {U : Finset Site} {ω : Config} {l : List Site} {x : Site}
    (hx : x ∉ U) (hc : l.IsChain (adj (closeAt U ω))) (hh : l.head? = some x) :
    (∀ e ∈ toBonds (bonds l), ω e = true) ∧
    ∀ η : Config, (∀ e ∈ toBonds (bonds l), η e = true) →
      ∀ y ∈ l, y ∈ clusterOff U η x := by
  have hn (y) (hy : y ∈ l) := Auxiliary257.notMem_of_mem_cluster_closeAt hx
    (Auxiliary227.mem_cluster_of_chain _ hc hh y hy)
  have hc' := hc.imp (fun _ _ h => Auxiliary227.adj_mono (Auxiliary227.closeAt_le U ω) h)
  have last : ∃ y, l.getLast? = some y := by
    have hne : l ≠ [] := by rintro rfl; simp at hh
    exact ⟨_, List.getLast?_eq_getLast_of_ne_nil hne⟩
  obtain ⟨_, hl⟩ := last
  refine ⟨(Auxiliary227.chain_witness hc' hn hh hl).1, ?_⟩
  intro η hη y hy
  obtain ⟨r,s,he⟩ := List.append_of_mem hy
  subst l
  have hh' : (r ++ [y]).head? = some x := by cases r <;> simpa using hh
  have hn' (t) (ht : t ∈ r ++ [y]) : t ∉ U := hn t (by simp at ht ⊢; grind)
  refine ⟨hx, (Auxiliary227.chain_witness (List.isChain_split.mp hc').1 hn' hh'
    (show (r ++ [y]).getLast? = some y by simp)).2 _ ?_⟩
  intro e he
  exact hη e (by rw [mem_toBonds, bonds_append]; exact Finset.mem_union_left _ (mem_toBonds.mp he))

private theorem split_mark {U : Finset Site} {ω : Config} {b c u v : Site}
    (hb : b ∉ U) (hc : c ∈ cluster (closeAt U ω) b)
    (hp : pathAt (closeAt U ω) b v u) :
    ω ∈ DisjointOccurrence (connect U b u) (triple U c u v) ∪
        DisjointOccurrence (triple U b u c) (connect U u v) := by
  obtain ⟨p,h,hu⟩ := hp
  obtain ⟨r,s,he⟩ := List.append_of_mem hu
  have hh : p.support.head? = some b := by rw [← p.cons_tail_support]; rfl
  have hl : p.support.getLast? = some v := by
    rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]
  have hp' : p.support.IsChain (adj (closeAt U ω)) := p.isChain_adj_support
  obtain ⟨hr,hr',-,hr'',hs,hs',-,hs'',hd,he'⟩ :=
    split_facts (fun _ _ h => adj_ne h) he hh hp' h.support_nodup
  obtain ⟨l,hlc,hln,hlh,hll⟩ := exists_chain_rev hc
  obtain ⟨a,y,t,het,hy,ha⟩ := exists_first_hit (U := p.support.toFinset) l
    ⟨b, List.mem_of_mem_getLast? hll, List.mem_toFinset.mpr (List.mem_of_mem_head? hh)⟩
  obtain ⟨hah,hac,-,hay,-⟩ := split_facts (fun _ _ h => adj_ne h) het hlh hlc hln
  have hdis : Disjoint (bonds (a ++ [y])) (bonds p.support) := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    obtain ⟨i,j,rfl,hij⟩ := bonds_chain hac h₁
    have hm := mem_of_mem_bonds h₁
    have hn := mem_of_mem_bonds h₂
    have hy' (x) (hx : x ∈ a ++ [y]) (ht : x ∈ p.support) : x = y :=
      List.mem_singleton.mp ((List.mem_append.mp hx).resolve_left
        (fun h => ha x h (List.mem_toFinset.mpr ht)))
    exact adj_ne hij ((hy' _ hm.1 hn.1).trans (hy' _ hm.2 hn.2).symm)
  rw [he', Finset.disjoint_union_right] at hdis
  have nd := Auxiliary257.notMem_of_mem_cluster_closeAt hb hc
  have nu := Auxiliary257.notMem_of_mem_cluster_closeAt hb
    (Auxiliary227.mem_cluster_of_chain _ hp' hh _ hu)
  obtain ⟨or',fr⟩ := forces_chain hb hr' hr
  obtain ⟨os,fs⟩ := forces_chain nu hs' hs
  obtain ⟨oa,fa⟩ := forces_chain nd hac hah
  have h1 := Auxiliary227.disjoint_toBonds hd
  have h2 := Auxiliary227.disjoint_toBonds hdis.1
  have h3 := Auxiliary227.disjoint_toBonds hdis.2
  have hv' := List.mem_of_mem_getLast? (hs''.trans hl)
  have hu' := List.mem_of_mem_getLast? hr''
  have hy' := List.mem_of_mem_getLast? hay
  have hm := List.mem_toFinset.mp hy
  rw [he] at hm
  rcases List.mem_append.mp hm with hyr | hys
  · right
    refine ⟨_ ∪ _, _, Finset.disjoint_union_left.mpr ⟨h1,h3⟩,
      fun e he => (Finset.mem_union.mp he).elim (or' e) (oa e), os, ?_,
      fun η hη => fs η hη _ hv'⟩
    intro η hη
    have hrη := fr η (fun e he => hη e (Finset.mem_union_left _ he))
    have haη := fa η (fun e he => hη e (Finset.mem_union_right _ he)) y hy'
    refine ⟨hrη _ hu', hb, ?_⟩
    rw [← cluster_eq_of_mem (hrη y (List.mem_append_left _ hyr)).2, cluster_eq_of_mem haη.2]
    exact mem_cluster_self _ _
  · left
    refine ⟨_, _ ∪ _, Finset.disjoint_union_right.mpr ⟨h1,h2.symm⟩, or',
      fun e he => (Finset.mem_union.mp he).elim (os e) (oa e),
      fun η hη => fr η hη _ hu', ?_⟩
    intro η hη
    have hsη := fs η (fun e he => hη e (Finset.mem_union_left _ he))
    have haη := fa η (fun e he => hη e (Finset.mem_union_right _ he)) y hy'
    have hcu : cluster (closeAt U η) c = cluster (closeAt U η) u :=
      (cluster_eq_of_mem haη.2).symm.trans (cluster_eq_of_mem (hsη _ hys).2)
    exact ⟨⟨nd, hcu.symm ▸ mem_cluster_self _ _⟩, nd, by rw [hcu]; exact (hsη _ hv').2⟩

noncomputable abbrev tri (L : ℕ) (β : ℝ≥0) (U : Finset Site) (b u c : Site) :=
  percolationMeasure L β (triple U b u c)

private theorem shift_tri (L : ℕ) (β : ℝ≥0) (H : Finset Site) (c u v z : Site) :
    tri L β (z +ᵥ H) c u v = tri L β H (c-z) (u-z) (v-z) := by
  unfold tri
  rw [← (measurePreserving_shiftConfig L β z).measure_preimage_emb
    (shiftConfig z).measurableEmbedding, Auxiliary257.finset_vadd_eq_image]
  congr 1
  ext ω
  have hs := Auxiliary227.clusterOff_shiftConfig H z ω (c-z)
  rw [sub_add_cancel] at hs
  simp only [triple, connect, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hs,
    Set.mem_image, ← eq_sub_iff_add_eq, exists_eq_right]

private theorem tri_sum (L : ℕ) (β : ℝ≥0) (A : Finset Site) (b : Site) :
    (∑' u, ∑' c, tri L β A b u c) = offMoment L β A 2 b := by
  let f (u c : Site) := (triple A b u c).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (u c) : MeasurableSet (triple A b u c) :=
    (Auxiliary257.measurableSet_mem_clusterOff ..).inter (Auxiliary257.measurableSet_mem_clusterOff ..)
  have hf (u c) : Measurable (f u c) := measurable_const.indicator (hm u c)
  have he (u c) : tri L β A b u c = ∫⁻ ω, f u c ω ∂percolationMeasure L β := by
    rw [lintegral_indicator_const (hm u c), one_mul]
  simp_rw [he, ← lintegral_tsum (fun c => (hf _ c).aemeasurable)]
  rw [← lintegral_tsum (f := fun u ω => ∑' c, f u c ω)
    (fun u => (Measurable.tsum (hf u)).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  rw [sq, PercLib.Probability.encard_eq_tsum_indicator, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  simp only [f, triple, connect, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

private theorem up_tri (U : Finset Site) (b u c : Site) : IsUpperSet (triple U b u c) :=
  (Auxiliary227.isUpperSet_mem_clusterOff U b u).inter (Auxiliary227.isUpperSet_mem_clusterOff U b c)

private theorem tri_mono (L : ℕ) (β : ℝ≥0) {A U : Finset Site} (ha : A ⊆ U) (b u c : Site) :
    tri L β U b u c ≤ tri L β A b u c :=
  measure_mono fun ω h => ⟨Auxiliary227.clusterOff_mono ha ω b h.1, Auxiliary227.clusterOff_mono ha ω b h.2⟩

@[expose] noncomputable def branch (L : ℕ) (β : ℝ≥0) (U : Finset Site) (b c : Site) :=
  ∑' u, tri L β U b u c * offMoment L β U 1 u

private theorem marked_le (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    ‖markedContactKernel L β markCount A H‖ₑ ≤
      ∑' b, ∑' c, W L A b * W L H c *
      ((∑' u, twoPointOff L β A b u * ∑' v, tri L β H c u v) + branch L β (A ∪ H) b c) := by
  let U := A ∪ H
  let E (b c : Site) (p : Site × Site) :=
    DisjointOccurrence (connect U b p.1) (triple U c p.1 p.2) ∪
    DisjointOccurrence (triple U b p.1 c) (connect U p.1 p.2)
  refine (kernel_le L β A H markCount E ?_).trans ?_
  · intro ω b c hb hc
    rw [tsum_prod', tsum_comm]
    refine (cast_le _).trans (le_trans ?_ (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun v => v ∈ cluster (closeAt U ω) b)) _))
    refine tsum_le_tsum fun v => le_trans ?_ (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun u => u ∈ cluster (closeAt U ω) b)) _)
    refine tsum_le_tsum fun u => ?_
    split
    next h => exact le_of_eq (Set.indicator_of_mem (split_mark hb hc h) (fun _ => (1 : ℝ≥0∞))).symm
    next => exact zero_le
  · refine tsum_le_tsum fun b => tsum_le_tsum fun c => mul_le_mul_right ?_ _
    rw [tsum_prod', branch, ← tsum_add]
    refine tsum_le_tsum fun u => ?_
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun v => (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (percolationMeasure_bk L β (Auxiliary227.isUpperSet_mem_clusterOff U b u)
        (up_tri U c u v)).trans (mul_le_mul'
          (measure_mono fun ω h => Auxiliary227.clusterOff_mono Finset.subset_union_left ω b h)
          (tri_mono L β Finset.subset_union_right c u v))
    · exact percolationMeasure_bk L β (up_tri U b u c) (Auxiliary227.isUpperSet_mem_clusterOff U u v)

@[expose] noncomputable def remainderMass (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :=
  ∑' z : Site, ∑' b, ∑' c, W L A b * W L (z +ᵥ H) c * branch L β (A ∪ (z +ᵥ H)) b c

private theorem first_mark_mass (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    (∑' z : Site, ∑' b, ∑' c, W L A b * W L (z +ᵥ H) c *
      ∑' u, twoPointOff L β A b u * ∑' v, tri L β (z +ᵥ H) c u v) =
      attachMoment L β A 1 * attachMoment L β H 2 := by
  rw [← full_sum L β A 1 one_ne_zero, ← full_sum L β H 2 (by decide)]
  simp_rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ← tri_sum]
  rw [← convolution L A H (twoPointOff L β A) (fun c u => ∑' v, tri L β H c u v)]
  refine tsum_congr fun z => tsum_congr fun b => tsum_congr fun c =>
    congrArg (W L A b * W L (z +ᵥ H) c * ·) (tsum_congr fun u =>
      congrArg (twoPointOff L β A b u * ·) ?_)
  simp_rw [shift_tri]
  exact (Equiv.subRight z).tsum_eq _

private theorem marked_total (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    (∑' z : Site, ‖markedContactKernel L β markCount A (z +ᵥ H)‖ₑ) ≤
      attachMoment L β A 1 * attachMoment L β H 2 + remainderMass L β A H := by
  refine (tsum_le_tsum fun z => marked_le L β A (z +ᵥ H)).trans_eq ?_
  simp only [mul_add, tsum_add, first_mark_mass, remainderMass]

theorem residual_le (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    remainderMass L β A H ≤
      (attachMoment L β A 2 * susceptibility L β) * ∑' c, W L H c := by
  have hi (z : Site) (b c : Site) :
      branch L β (A ∪ (z +ᵥ H)) b c ≤ (∑' u, tri L β A b u c) * susceptibility L β := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun u => mul_le_mul' (tri_mono L β Finset.subset_union_left b u c) ?_
    by_cases hu : u ∈ A ∪ (z +ᵥ H)
    · rw [offMoment_of_mem L β hu one_ne_zero]; exact zero_le
    · rw [← volumeMoment_one]
      exact Auxiliary49.offMoment_le_volumeMoment _ _ _ _ _ hu
  unfold remainderMass
  refine (tsum_le_tsum fun z => tsum_le_tsum fun b => tsum_le_tsum fun c =>
    mul_le_mul_right (hi z b c) (W L A b * W L (z +ᵥ H) c)).trans_eq ?_
  rw [tsum_comm, ← full_sum L β A 2 (by decide), ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  rw [tsum_comm, ← tri_sum, tsum_comm (f := fun u c => tri L β A b u c)]
  have hw (c : Site) : (∑' z : Site, W L (z +ᵥ H) c) = ∑' c, W L H c := by
    rw [← (Equiv.subLeft c).tsum_eq (W L H)]
    refine tsum_congr fun z => ?_
    simpa only [W, Equiv.subLeft_apply, Auxiliary257.finset_vadd_eq_image, sub_add_cancel] using
      congrArg ENNReal.ofReal (Auxiliary227.attachWeight_image L H z (c-z))
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hw]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  ring

private theorem real_sum {f : Site → ℂ} {r : ℝ≥0∞}
    (hr : r ≠ ⊤) (h : ∑' z, ‖f z‖ₑ ≤ r) :
    Summable (fun z => (f z).re) ∧ (∑' z, (f z).re) ≤ r.toReal := by
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top hr h)
  have he (z : Site) : ‖(f z).re‖ ≤ ‖f z‖ₑ.toReal := by
    rw [Real.norm_eq_abs, toReal_eNorm]
    exact Complex.abs_re_le_norm _
  have hf := Summable.of_norm_bounded hs he
  refine ⟨hf, (hf.tsum_le_tsum (fun z => (le_abs_self _).trans (he z)) hs).trans ?_⟩
  rw [← ENNReal.tsum_toReal_eq (fun z => eNorm_ne_top)]
  exact ENNReal.toReal_mono hr h

private theorem first_id (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {A : Finset Site} (hA : A.Nonempty) :
    (attachMoment L β A 1).toReal = flowG L β * chiReal L β * A.card * attachRate L β 1 A := by
  have hx := chiReal_pos (L := L) (β := β) (by simpa using hβ)
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [attachRate, volumeMoment_one, ← chiReal_coe]
  field_simp

private theorem second_id (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {A : Finset Site} (hA : A.Nonempty) :
    (attachMoment L β A 2).toReal =
      flowG L β * chiReal L β * A.card * zetaReal L β * attachRate L β 2 A := by
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hz : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal (by simpa using hβ))
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hm : (volumeMoment L β 2).toReal = zetaReal L β * chiReal L β := by
    rw [zetaReal, Real.toNNReal_coe, div_mul_cancel₀ _ hx.ne', volumeMoment_two]
  rw [attachRate, hm]
  field_simp

theorem remainder_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A H : Finset Site) :
    remainderMass L β A H ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (Auxiliary867.attachMoment_lt_top hβ A 2).ne (susceptibility_lt_top hβ).ne)
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L H) (Auxiliary257.summable_attachWeight L H)))
    (residual_le L β A H)

theorem plain_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (A H : Finset Site) (ha : A.Nonempty) (hh : H.Nonempty) :
    Summable (fun z : Site => (markedContactKernel L β pathCount A (z +ᵥ H)).re) ∧
    (∑' z : Site, (markedContactKernel L β pathCount A (z +ᵥ H)).re) ≤
      (flowG L β * chiReal L β)^2 * A.card * H.card * attachRate L β 1 A * attachRate L β 1 H := by
  obtain ⟨hs,he⟩ := real_sum (f := fun z => markedContactKernel L β pathCount A (z +ᵥ H))
    (ENNReal.mul_ne_top (Auxiliary867.attachMoment_lt_top hβ A 1).ne
      (Auxiliary867.attachMoment_lt_top hβ H 1).ne) (unmarked L β A H)
  refine ⟨hs, he.trans_eq ?_⟩
  rw [ENNReal.toReal_mul, first_id hβ hG ha, first_id hβ hG hh]
  ring

theorem marked_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A H : Finset Site) :
    Summable (fun z : Site => (markedContactKernel L β markCount A (z +ᵥ H)).re) ∧
    (∑' z : Site, (markedContactKernel L β markCount A (z +ᵥ H)).re) ≤
      (attachMoment L β A 1).toReal * (attachMoment L β H 2).toReal +
        (remainderMass L β A H).toReal := by
  have hf := ENNReal.mul_ne_top (Auxiliary867.attachMoment_lt_top hβ A 1).ne
    (Auxiliary867.attachMoment_lt_top hβ H 2).ne
  have hg := remainder_finite hβ A H
  have h := real_sum (f := fun z => markedContactKernel L β markCount A (z +ᵥ H))
    (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) (marked_total L β A H)
  rwa [ENNReal.toReal_add hf hg, ENNReal.toReal_mul] at h

/-- The volume multiplier of the target: the size of the middle cluster. -/
noncomputable abbrev volCount : ContactMultiplier := fun _ E _ _ =>
  (((E.encard : ℝ≥0∞).toReal : ℝ) : ℂ)

private theorem encard_eq_cluster (U : Finset Site) (ω : Config) {E : Set Site}
    (hE : E ∈ clustersOff U ω) {x : Site} (hx : x ∈ E) : clusterOff U ω x = E := by
  obtain ⟨x0, hx0U, rfl⟩ := hE
  have hxU : x ∉ U := Auxiliary257.notMem_of_mem_cluster_closeAt hx0U hx
  rw [Auxiliary257.clusterOff_of_notMem hxU]
  exact cluster_eq_of_mem hx

private theorem tri_sum_ind (U : Finset Site) (ω : Config) (u v : Site) :
    (∑' w : Site, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
      (if v ∈ clusterOff U ω u then ((clusterOff U ω u).encard : ℝ≥0∞) else 0) := by
  split_ifs with h
  · rw [PercLib.Probability.encard_eq_tsum_indicator]
    refine tsum_congr fun w => ?_
    simp only [triple, connect, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, h,
      and_true]
  · refine (tsum_eq_zero_iff).mpr fun w => ?_
    simp only [triple, connect, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, h,
      and_false, ite_false]

private theorem tri_sum_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site) :
    (∑' w, tri L β U u w v) ≤ susceptibility L β := by
  have h1 : (∑' w, tri L β U u w v) ≤ offMoment L β U 1 u := by
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
    exact tsum_le_tsum fun w => measure_mono fun ω h => h.1
  refine h1.trans ?_
  by_cases hu : u ∈ U
  · rw [offMoment_of_mem L β hu one_ne_zero]; exact zero_le
  · rw [← volumeMoment_one]
    exact Auxiliary49.offMoment_le_volumeMoment _ _ _ _ _ hu

/-- Exact formula for the volume-multiplier contact kernel. -/
theorem vol_kernel_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A H : Finset Site) :
    markedContactKernel L β volCount A H =
      ((∑' u, ∑' v, W L A u * W L H v * ∑' w, tri L β (A ∪ H) u w v).toReal : ℝ) := by
  classical
  set U := A ∪ H with hU
  set a : Site → ℝ≥0∞ := fun u => W L A u with ha
  set c : Site → ℝ≥0∞ := fun u => W L H u with hc
  let T : Config → ℝ≥0∞ := fun ω => ∑' u, ∑' v, a u * c v *
    ∑' w, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hm (u w v : Site) : MeasurableSet (triple U u w v) :=
    (Auxiliary257.measurableSet_mem_clusterOff ..).inter (Auxiliary257.measurableSet_mem_clusterOff ..)
  have hmT : Measurable T := Measurable.tsum fun u => Measurable.tsum fun v =>
    measurable_const.mul (Measurable.tsum fun w => measurable_const.indicator (hm u w v))
  have hlin : (∫⁻ ω, T ω ∂percolationMeasure L β) =
      ∑' u, ∑' v, a u * c v * ∑' w, tri L β U u w v := by
    have hmw (u v : Site) : Measurable fun ω : Config =>
        ∑' w, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
      Measurable.tsum fun w => measurable_const.indicator (hm u w v)
    have hmv (u : Site) : Measurable fun ω : Config => ∑' v, a u * c v *
        ∑' w, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
      Measurable.tsum fun v => (hmw u v).const_mul _
    simp only [T]
    rw [lintegral_tsum (f := fun u ω => ∑' v, a u * c v *
      ∑' w, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω) fun u => (hmv u).aemeasurable]
    refine tsum_congr fun u => ?_
    rw [lintegral_tsum (f := fun v ω => a u * c v *
      ∑' w, (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω)
      fun v => ((hmw u v).const_mul _).aemeasurable]
    refine tsum_congr fun v => ?_
    rw [lintegral_const_mul _ (hmw u v),
      lintegral_tsum (f := fun w ω => (triple U u w v).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        fun w => (measurable_const.indicator (hm u w v)).aemeasurable]
    refine congrArg (_ * ·) (tsum_congr fun w => ?_)
    rw [lintegral_indicator_const (hm u w v), one_mul]
  have hAa : ∑' u, a u ≠ ⊤ :=
    Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L A) (Auxiliary257.summable_attachWeight L A)
  have hCc : ∑' u, c u ≠ ⊤ :=
    Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L H) (Auxiliary257.summable_attachWeight L H)
  have hfin : (∫⁻ ω, T ω ∂percolationMeasure L β) ≠ ⊤ := by
    rw [hlin]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hAa hCc)
      (susceptibility_lt_top hβ).ne) ?_
    calc (∑' u, ∑' v, a u * c v * ∑' w, tri L β U u w v)
        ≤ ∑' u, ∑' v, a u * c v * susceptibility L β :=
          tsum_le_tsum fun u => tsum_le_tsum fun v => mul_le_mul_right (tri_sum_le L β U u v) _
      _ = (∑' u, a u) * (∑' v, c v) * susceptibility L β := by
          have h (u : Site) : (∑' v, a u * c v * susceptibility L β) =
              a u * ((∑' v, c v) * susceptibility L β) := by
            rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun v => by ring
          simp_rw [h]
          rw [ENNReal.tsum_mul_right]
          ring
  have hint : ∀ᵐ ω ∂percolationMeasure L β,
      (∑' E : clustersOff U ω, ∑' x : (E : Set Site), ∑' x' : (E : Set Site),
        ((attachWeight L A x : ℝ) : ℂ) * ((attachWeight L H x' : ℝ) : ℂ) *
          volCount (closeAt U ω) E x x') = (((T ω).toReal : ℝ) : ℂ) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    have hf (E : clustersOff U ω) : (E : Set Site).Finite := by
      obtain ⟨E, x, hx, rfl⟩ := E
      exact (hω x).subset (fun y hy => Auxiliary47.clusterOff_subset_cluster U ω x ⟨hx, hy⟩)
    have hT : T ω = ∑' E : clustersOff U ω, (∑' x : (E : Set Site), a x) *
        (∑' x' : (E : Set Site), c x') * ((E : Set Site).encard : ℝ≥0∞) := by
      have h1 : T ω = ∑' u, (a u * ((clusterOff U ω u).encard : ℝ≥0∞)) *
          ∑' v : clusterOff U ω u, c v := by
        simp only [T]
        refine tsum_congr fun u => ?_
        simp_rw [tri_sum_ind]
        calc (∑' v, a u * c v * if v ∈ clusterOff U ω u then
              ((clusterOff U ω u).encard : ℝ≥0∞) else 0)
            = ∑' v, a u * ((clusterOff U ω u).encard : ℝ≥0∞) *
                (clusterOff U ω u).indicator c v := by
              refine tsum_congr fun v => ?_
              by_cases h : v ∈ clusterOff U ω u
              · simp only [h, ite_true, Set.indicator_of_mem]; ring
              · simp only [h, ite_false, mul_zero, Set.indicator_of_notMem h]
          _ = _ := by rw [ENNReal.tsum_mul_left, ← tsum_subtype]
      rw [h1, ← Auxiliary257.tsum_clustersOff_eq U ω (fun u => a u * ((clusterOff U ω u).encard : ℝ≥0∞)) c]
      refine tsum_congr fun E => ?_
      have h2 : (∑' x : (E : Set Site), a x * ((clusterOff U ω x).encard : ℝ≥0∞)) =
          (∑' x : (E : Set Site), a x) * ((E : Set Site).encard : ℝ≥0∞) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun x => by rw [encard_eq_cluster U ω E.2 x.2]
      rw [h2]
      ring
    have hne (E : clustersOff U ω) : (∑' x : (E : Set Site), a x) *
        (∑' x' : (E : Set Site), c x') * ((E : Set Site).encard : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (Auxiliary257.tsum_subtype_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L A)
          (Auxiliary257.summable_attachWeight L A) _)
        (Auxiliary257.tsum_subtype_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L H)
          (Auxiliary257.summable_attachWeight L H) _)) (by
        rw [Set.Finite.encard_eq_coe_toFinset_card (hf E)]; exact ENNReal.natCast_ne_top _)
    rw [hT, ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum]
    refine tsum_congr fun E => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      Auxiliary257.toReal_tsum_ofReal (f := fun x : (E : Set Site) => attachWeight L A x)
        (fun x => Auxiliary257.attachWeight_nonneg L A x),
      Auxiliary257.toReal_tsum_ofReal (f := fun x : (E : Set Site) => attachWeight L H x)
        (fun x => Auxiliary257.attachWeight_nonneg L H x),
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum,
      ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← tsum_mul_left, ← tsum_mul_right]
  unfold markedContactKernel
  rw [integral_congr_ae hint, integral_complex_ofReal,
    integral_toReal hmT.aemeasurable (ae_lt_top hmT hfin), hlin]

/-- The total volume-multiplier contact mass over translations of the second contact. -/
noncomputable abbrev volMass (L : ℕ) (β : ℝ≥0) (A H : Finset Site) : ℝ≥0∞ :=
  ∑' z : Site, ∑' u, ∑' v, W L A u * W L (z +ᵥ H) v * ∑' w, tri L β (A ∪ (z +ᵥ H)) u w v

private theorem off_le_susc (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site) :
    offMoment L β U 1 u ≤ susceptibility L β := by
  by_cases hu : u ∈ U
  · rw [offMoment_of_mem L β hu one_ne_zero]; exact zero_le
  · rw [← volumeMoment_one]
    exact Auxiliary49.offMoment_le_volumeMoment _ _ _ _ _ hu

theorem remainder_le_vol (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    remainderMass L β A H ≤ susceptibility L β * volMass L β A H := by
  unfold remainderMass volMass
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun c => ?_
  have hi : branch L β (A ∪ (z +ᵥ H)) b c ≤
      (∑' w, tri L β (A ∪ (z +ᵥ H)) b w c) * susceptibility L β := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun u => mul_le_mul_right (off_le_susc L β _ u) _
  calc W L A b * W L (z +ᵥ H) c * branch L β (A ∪ (z +ᵥ H)) b c
      ≤ W L A b * W L (z +ᵥ H) c * ((∑' w, tri L β (A ∪ (z +ᵥ H)) b w c) *
          susceptibility L β) := mul_le_mul_right hi _
    _ = _ := by ring

theorem vol_mass_le (L : ℕ) (β : ℝ≥0) (A H : Finset Site) :
    volMass L β A H ≤ attachMoment L β A 2 * ∑' c, W L H c := by
  have hi (z : Site) (b c : Site) :
      (∑' w, tri L β (A ∪ (z +ᵥ H)) b w c) ≤ ∑' u, tri L β A b u c :=
    tsum_le_tsum fun u => tri_mono L β Finset.subset_union_left b u c
  unfold volMass
  refine (tsum_le_tsum fun z => tsum_le_tsum fun b => tsum_le_tsum fun c =>
    mul_le_mul_right (hi z b c) (W L A b * W L (z +ᵥ H) c)).trans_eq ?_
  rw [tsum_comm, ← full_sum L β A 2 (by decide), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  rw [tsum_comm, ← tri_sum, tsum_comm (f := fun u c => tri L β A b u c)]
  have hw (c : Site) : (∑' z : Site, W L (z +ᵥ H) c) = ∑' c, W L H c := by
    rw [← (Equiv.subLeft c).tsum_eq (W L H)]
    refine tsum_congr fun z => ?_
    simpa only [W, Equiv.subLeft_apply, Auxiliary257.finset_vadd_eq_image, sub_add_cancel] using
      congrArg ENNReal.ofReal (Auxiliary227.attachWeight_image L H z (c-z))
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hw]
  rw [ENNReal.tsum_mul_left]
  ring

theorem vol_gamma_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A H : Finset Site) :
    (∑' z : Site, (markedContactKernel L β volCount A (z +ᵥ H)).re) =
      (volMass L β A H).toReal := by
  have hne : volMass L β A H ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (Auxiliary867.attachMoment_lt_top hβ A 2).ne
      (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L H) (Auxiliary257.summable_attachWeight L H)))
      (vol_mass_le L β A H)
  have hz (z : Site) : (markedContactKernel L β volCount A (z +ᵥ H)).re =
      ((∑' u, ∑' v, W L A u * W L (z +ᵥ H) v *
        ∑' w, tri L β (A ∪ (z +ᵥ H)) u w v)).toReal := by
    rw [vol_kernel_eq hβ, Complex.ofReal_re]
  simp_rw [hz]
  unfold volMass at hne ⊢
  rw [ENNReal.tsum_toReal_eq]
  exact fun z => ne_top_of_le_ne_top hne (le_tsum (fun z : Site => ∑' u, ∑' v, W L A u * W L (z +ᵥ H) v *
    ∑' w, tri L β (A ∪ (z +ᵥ H)) u w v) z)

/-- The pointwise conjunct: both summabilities and both bounds, with the volume term. -/
theorem pointwise_estimates (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A H : Finset Site) (ha : A.Nonempty) (hh : H.Nonempty) :
    Summable (fun z : Site => (markedContactKernel L β pathCount A (z +ᵥ H)).re) ∧
    Summable (fun z : Site => (markedContactKernel L β markCount A (z +ᵥ H)).re) ∧
    (∑' z : Site, (markedContactKernel L β pathCount A (z +ᵥ H)).re) ≤
      (flowG L β * chiReal L β)^2 * A.card * H.card * attachRate L β 1 A * attachRate L β 1 H ∧
    (∑' z : Site, (markedContactKernel L β markCount A (z +ᵥ H)).re) ≤
      (flowG L β * chiReal L β)^2 * A.card * H.card * zetaReal L β * attachRate L β 1 A *
        attachRate L β 2 H +
      chiReal L β * ∑' z : Site, (markedContactKernel L β volCount A (z +ᵥ H)).re := by
  obtain ⟨hp, hp'⟩ := plain_sum hβ hG A H ha hh
  obtain ⟨hm, hm'⟩ := marked_sum hβ A H
  refine ⟨hp, hm, hp', hm'.trans ?_⟩
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (Auxiliary867.attachMoment_lt_top hβ A 2).ne
      (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L H) (Auxiliary257.summable_attachWeight L H)))
      (vol_mass_le L β A H))) (remainder_le_vol L β A H)
  rw [ENNReal.toReal_mul, ← chiReal_coe] at hR
  rw [vol_gamma_eq hβ]
  have h1 : (attachMoment L β A 1).toReal * (attachMoment L β H 2).toReal =
      (flowG L β * chiReal L β)^2 * A.card * H.card * zetaReal L β * attachRate L β 1 A *
        attachRate L β 2 H := by
    rw [first_id hβ hG ha, second_id hβ hG hh]
    ring
  rw [h1]
  exact add_le_add le_rfl hR

end AlternatingMiddlePathVertexEstimates
end Auxiliary2983
end Z6
