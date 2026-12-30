module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux2
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Assembly.BoxTruncation

/-! # Free window limits for the outer path generator -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary878
noncomputable section
open Auxiliary877
open Auxiliary839 (cut cut_le cube cluster_cut)
open Auxiliary155 (tupleEvent shiftTuple measurable_tupleEvent)
variable {L n : ℕ} {β : ℝ≥0} [NeZero n]

private abbrev Block := Finset Site
private abbrev Score (n : ℕ) := Set Site → Config → Path n → ℂ
private abbrev Test := Finset Block → ℝ

private def part (D : Block) (ω : Config) := windowPartition (D := D) (Equiv.refl _) ω

private theorem part_iff (D : Block) (ω : Config) (B : Block) :
    B ∈ part D ω ↔ (B : Set Site) ∈ clusters (cut D ω) ∧ B ⊆ D := by
  rw [part, windowPartition_mem]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨⟨x,he⟩,fun y hy => ?_⟩
    have hy' : y ∈ cluster (cut D ω) x := he.symm ▸ (show y ∈ (B : Set Site) from hy)
    rw [show cluster (cut D ω) x = _ from window_cluster (D := D) (Equiv.refl _) ω ⟨x,hx⟩] at hy'
    obtain ⟨z,_,rfl⟩ := hy'
    exact z.2
  · rintro ⟨⟨x,hx⟩,hs⟩
    exact ⟨x,hs (Finset.mem_coe.mp (hx ▸ mem_cluster_self _ _)),hx⟩

omit [NeZero n] in
private theorem tuples_iff (D : Block) (ω : Config) (A : Path n) :
    A ∈ finiteTuples n (part D ω) ↔
      cut D ω ∈ tupleEvent A ∧ ∀ j, A j ⊆ D := by
  simp only [mem_finiteTuples,part_iff,tupleEvent,mem_ofPred_eq,forall_and]
  have h : Function.Injective (fun j => (A j : Set Site)) ↔ Function.Injective A :=
    Finset.coe_injective.of_comp_iff A
  rw [h]
  tauto

private theorem occ_iff (η : Config) (A : Path n) :
    pathOccurs η A ↔ η ∈ tupleEvent A ∧ 0 ∈ A 0 :=
  ⟨fun h => ⟨⟨h.1,h.2.1⟩,by rw [← Finset.mem_coe, show (A 0 : Set Site) = _ from h.2.2]; exact mem_cluster_self _ _⟩,
    fun h => ⟨h.1.1,h.1.2,(Auxiliary545.occ (h.1.1 0) h.2).symm⟩⟩

private def entry (L : ℕ) (f : Path n → ℂ) (A : Path n) :=
  (pathWeight L A).toReal • f A / (A 0).card

private def row (L : ℕ) (f : Path n → ℂ) (η : Config) :=
  ∑' A, if pathOccurs η A then entry L f A else 0

private theorem row_eq (L : ℕ) (f : Path n → ℂ) (η : Config) :
    row L f η = F16.pathSum L n f η (cluster η 0) /
      (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ) := by
  rw [path_row_eq, ← tsum_div_const]
  refine tsum_congr fun A => ?_
  by_cases h : pathOccurs η A
  · rw [ite_eq_left h, ite_eq_left h, ← (show (A 0 : Set Site) = _ from h.2.2)]
    simp [entry]
  simp [h]

private theorem measurable_occ (A : Path n) : MeasurableSet {η | pathOccurs η A} := by
  simp_rw [occ_iff]
  exact (measurable_tupleEvent A).inter (MeasurableSet.const _)

private theorem row_meas (L : ℕ) {f : Config → Path n → ℂ}
    (hf : ∀ A, Measurable fun η => f η A) :
    Measurable fun η => row L (f η) η := by
  apply Measurable.tsum
  intro A
  exact (((hf A).const_smul (pathWeight L A).toReal).div_const _).indicator (measurable_occ A)

private def restrictScore (g : Score n) (D : Set Site) (η : Config) (A : Path n) :=
  if ∀ j, (A j : Set Site) ⊆ D then g D η A else 0

private def localRow (L : ℕ) (g : Score n) (D : Block) (ω : Config) :=
  row L (restrictScore g D (cut D ω)) (cut D ω)

private theorem cut_meas (D : Block) : Measurable (cut D) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : ∀ x ∈ e.1, x ∈ (D : Set Site)
  · have he : (fun ω : Config => cut D ω e) = (fun ω => ω e) := funext fun _ => ite_eq_left h
    rw [he]; exact measurable_pi_apply _
  · simp only [cut,h,ite_false]; exact measurable_const

private theorem local_meas (L : ℕ) {g : Score n} (hg : ∀ D A, Measurable fun η => g D η A)
    (D : Block) : Measurable (localRow L g D) :=
  (row_meas L (f := restrictScore g D) (fun A =>
    Measurable.ite (MeasurableSet.const _) (hg D A) measurable_const)).comp (cut_meas D)

private theorem row_local {r : ℕ} {σ η : Config} (hg : good L n r σ) (hη : η ≤ σ)
    {D : Block} (hD : window L n r ⊆ D) (g : Score n)
    (hl : ∀ A : Path n, (∀ j, A j ⊆ cube (n * (r+L+1))) →
      g D (cut D η) A = g univ η A) :
    localRow L g D η = row L (g univ η) η := by
  have he (x : Site) (hx : x ∈ cube (n * (r+L+1))) : cluster (cut D η) x = cluster η x := by
    apply cluster_cut
    have hs : n * (r+L+1) + r ≤ (n+1) * (r+L+1) := by rw [Nat.add_mul n 1]; omega
    exact (cluster_within hg hη hx (Nat.mul_le_mul_right _ (by omega))).trans
      (show (cube _ : Set Site) ⊆ D from (cube_le hs).trans hD)
  have hz : cluster (cut D η) 0 = cluster η 0 := he 0 (mem_cube.mpr (by simp; positivity))
  refine tsum_congr fun A => ?_
  by_cases hw : pathWeight L A = 0
  · simp [entry,hw]
  have hEq : pathOccurs (cut D η) A ↔ pathOccurs η A := by
    constructor
    · intro h
      refine ⟨fun j => ?_, h.2.1, h.2.2.trans hz⟩
      obtain ⟨x, hx⟩ := h.1 j
      have hx' : x ∈ (A j : Set Site) := (show _ = (A j : Set Site) from hx) ▸ mem_cluster_self _ _
      exact ⟨x,(he x (path_in_core hg ((cut_le _ _).trans hη) h hw j hx')).symm.trans hx⟩
    · intro h
      refine ⟨fun j => ?_, h.2.1, h.2.2.trans hz.symm⟩
      obtain ⟨x, hx⟩ := h.1 j
      have hx' : x ∈ (A j : Set Site) := (show _ = (A j : Set Site) from hx) ▸ mem_cluster_self _ _
      exact ⟨x, (he x (path_in_core hg hη h hw j hx')).trans hx⟩
  rw [hEq]
  split
  · rename_i h
    have hs : ∀ j, (A j : Set Site) ⊆ D := fun j => (path_within hg hη h hw j).trans hD
    rw [entry,restrictScore,ite_eq_left hs,hl A (path_in_core hg hη h hw)]
    rfl
  rfl

private def weighted (L : ℕ) (g : Score n) (D : Block) (ω : Config) (x : Site) :=
  ∑ A ∈ finiteTuples n (part D ω), if x ∈ A 0 then entry L (g D (cut D ω)) A else 0

private theorem weighted_zero (L : ℕ) (g : Score n) (D : Block) (ω : Config) :
    weighted L g D ω 0 = localRow L g D ω := by
  unfold localRow row
  rw [tsum_eq_sum (s := finiteTuples n (part D ω))]
  · apply Finset.sum_congr rfl
    intro A hA
    obtain ⟨h,h'⟩ := (tuples_iff ..).mp hA
    have hs : ∀ j, (A j : Set Site) ⊆ D := h'
    simp only [occ_iff,h,true_and,entry,restrictScore,ite_eq_left hs]
  · intro A hA
    rw [tuples_iff] at hA
    split
    · rename_i h
      have hs : ¬ ∀ j, (A j : Set Site) ⊆ D := fun hs => hA ⟨((occ_iff ..).mp h).1,hs⟩
      simp only [entry,restrictScore,ite_eq_right hs,smul_zero,zero_div]
    rfl

private def Covariant (g : Score n) :=
  ∀ (D : Block) (ω : Config) (z : Site) (A : Path n),
    g (D.image (· + z)) (shiftConfig z ω) (shiftTuple z A) = g D ω A

private theorem weighted_shift (L : ℕ) {g : Score n} (hg : Covariant g) (D : Block)
    (ω : Config) (z : Site) :
    weighted L g (D.image (· + z)) (shiftConfig z ω) z = localRow L g D ω := by
  rw [← weighted_zero]
  have hc : cut (↑(D.image (· + z))) (shiftConfig z ω) = shiftConfig z (cut D ω) := by
    rw [Finset.coe_image]
    exact Auxiliary839.cut_shift _ _ _
  have hm (A : Path n) : shiftTuple z A ∈ finiteTuples n (part (D.image (· + z)) (shiftConfig z ω)) ↔
      A ∈ finiteTuples n (part D ω) := by
    simp only [tuples_iff,hc,Auxiliary155.mem_tupleEvent_shift,Auxiliary155.shiftTuple_apply,
      Finset.image_subset_image_iff (add_left_injective z)]
  symm
  refine Finset.sum_bij (fun A _ => shiftTuple z A) (fun A h => (hm A).mpr h)
    (fun _ _ _ _ he => (shiftTuple z).injective he) ?_ ?_
  · intro B hB
    obtain ⟨A,rfl⟩ := (shiftTuple z).surjective B
    exact ⟨A,(hm A).mp hB,rfl⟩
  · intro A _
    have he : z ∈ shiftTuple z A 0 ↔ 0 ∈ A 0 := by simp [Auxiliary155.shiftTuple_apply]
    simp only [he]
    simp only [entry,hc,hg D (cut D ω) z A,Auxiliary545.wr,Auxiliary155.shiftTuple_apply,
      Finset.card_image_of_injective _ (add_left_injective z)]

private theorem distribute (L : ℕ) (g : Score n) (D : Block) (ω : Config) :
    ∑ x ∈ D, weighted L g D ω x =
      ∑ A ∈ finiteTuples n (part D ω), (pathWeight L A).toReal • g D (cut D ω) A := by
  unfold weighted
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have ha := ((tuples_iff ..).mp hA).2 0
  have hn := (windowPartition_ok (D := D) (Equiv.refl _) ω).1 _ ((mem_finiteTuples.mp hA).1 0)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ha,
    Finset.sum_const,nsmul_eq_mul,entry,mul_div_cancel₀ _ (by exact_mod_cast hn.card_ne_zero)]

private def Poly (C : ℝ) (p : ℕ) (f : Path n → ℂ) :=
  ∀ (Q : Block) (A : Path n), (∀ j, A j ⊆ Q) → ‖f A‖ ≤ C * (Q.card : ℝ)^p

omit [NeZero n] in
private theorem poly_mask {C : ℝ} {p : ℕ} {f : Path n → ℂ} (hC : 0 ≤ C) (hf : Poly C p f)
    (P : Path n → Prop) [DecidablePred P] : Poly C p (fun A => if P A then f A else 0) := by
  intro Q A hA
  dsimp only
  split
  · exact hf Q A hA
  simp [mul_nonneg hC]

private theorem bound_row {C : ℝ} {p : ℕ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    {r : ℕ} {σ η : Config} (hg : good L n r σ) (hη : η ≤ σ)
    {f : Path n → ℂ} (hf : Poly C p f) :
    ‖row L f η‖ ≤ C * ((window L n r).card : ℝ)^(n+n+p) := by
  rw [row_eq]
  exact path_row_bound hL hg hη f hC p hf

private theorem envelope (hL : 1 ≤ L) (hc : (β : ℝ≥0∞) < criticalIntensity L)
    (n p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : Config → ℝ, Integrable M (percolationMeasure L β) ∧
      ∀ᵐ σ ∂percolationMeasure L β, ∃ r, good L n r σ ∧
        C * ((window L n r).card : ℝ)^p ≤ M σ := by
  obtain ⟨hg,hfin⟩ := card_bound_integral hL hc n p
  have hm := radiusBound_measurable L n p
  refine ⟨_,(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne).const_mul C,?_⟩
  filter_upwards [hg,ae_lt_top hm hfin.ne] with σ hσ ht
  obtain ⟨r,hr,hb⟩ := good_with_bound hσ p
  refine ⟨r,hr,mul_le_mul_of_nonneg_left ?_ hC⟩
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_natCast] using ENNReal.toReal_mono ht.ne hb

private theorem bound_means (hL : 1 ≤ L) {c : ℝ≥0} (hc0 : 0 < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (n p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ (f : Config → ℂ), Measurable f →
      (∀ {r σ η}, good L n r σ → η ≤ σ → ‖f η‖ ≤ C * ((window L n r).card : ℝ)^p) →
      ∀ t ∈ Icc 0 (c : ℝ), Integrable f (percolationMeasure L t.toNNReal) ∧
        ‖∫ ω, f ω ∂percolationMeasure L t.toNNReal‖ ≤ K := by
  obtain ⟨M,hM,hB⟩ := envelope hL hc n p hC
  obtain ⟨q,_,_,_,hq⟩ := Auxiliary839.parameter_curve hL 0 c (by exact_mod_cast hc0)
  let μ := percolationMeasure L c
  refine ⟨∫ σ, M σ ∂μ,fun f hm hf t ht => ?_⟩
  obtain ⟨hi,he⟩ := hq t (by simpa using ht)
  let s : unitInterval := ⟨q t,hi⟩
  let ν := PercLib.Probability.prodBernoulli (fun _ : Bond => s)
  have hp := Auxiliary839.thin_law L c t.toNNReal s (by simpa [s] using he)
  have hfst := measurePreserving_fst (μ := μ) (ν := ν)
  have hb : ∀ᵐ a ∂μ.prod ν, ‖f (Auxiliary839.thin a.1 a.2)‖ ≤ M a.1 := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hB] with a ⟨r,hr,hle⟩
    exact (hf hr (Auxiliary839.thin_le _ _)).trans hle
  have hint := hfst.integrable_comp_of_integrable hM
  refine ⟨(hp.integrable_comp hm.aestronglyMeasurable).mp
    (hint.mono' (hm.comp hp.measurable).aestronglyMeasurable hb), ?_⟩
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  have heq := integral_map hfst.measurable.aemeasurable (f := M) (by rw [hfst.map_eq]; exact hM.1)
  rw [hfst.map_eq] at heq
  rw [heq]
  exact norm_integral_le_of_norm_le hint hb

private theorem box_uniform {S : Set ℝ} (hne : S.Nonempty) (L : ℕ)
    (f : Block → ℝ → ℝ) (v : ℝ → ℝ) (hf : TendstoUniformlyOn f v atTop S)
    {M : ℝ} (hM : ∀ D t, t ∈ S → dist (v t) (f D t) ≤ M) :
    TendstoUniformlyOn (fun m t =>
      (∑ x ∈ cube m, f ((cube m).image (· - x)) t) / (cube m).card) v atTop S := by
  let E D := ⨆ t : S, dist (v t) (f D t)
  have : Nonempty S := hne.to_subtype
  have he D (t : S) : dist (v t) (f D t) ≤ E D :=
    le_ciSup (f := fun t : S => dist (v t) (f D t))
      ⟨M, by rintro _ ⟨a,rfl⟩; exact hM D a a.2⟩ t
  have hn D : 0 ≤ E D := dist_nonneg.trans (he D (Classical.arbitrary S))
  have hE : Tendsto E atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε/2) (by positivity)] with D hD
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn D)]
    exact lt_of_le_of_lt (ciSup_le fun t : S => (hD t t.2).le) (half_lt_self hε)
  have ha := Auxiliary839.box_mean_transfer L E 0 M hE (fun D => by
    rw [sub_zero,abs_of_nonneg (hn D)]; exact ciSup_le fun t => hM D t t.2)
    (box_truncation L).2.1
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ha.eventually_lt_const hε] with m hm t ht
  have hp : 0 < ((cube m).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (cube m).Nonempty from ⟨0,mem_cube.mpr (by simp)⟩)
  refine lt_of_le_of_lt ?_ hm
  rw [Real.dist_eq,← mul_div_cancel_left₀ (v t) hp.ne',← sub_div,
    ← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun x _ => (Real.dist_eq ..).symm.le.trans (he _ ⟨t,ht⟩))) hp.le

private abbrev Projection := ℂ →L[ℝ] ℝ
private def avg (L : ℕ) (T : Test) (m : ℕ) (t : ℝ) :=
  (∫ ω, T (part (cube m) ω) ∂percolationMeasure L t.toNNReal) / (cube m).card

private def Represents (L : ℕ) (q : Projection) (g : Score n) (T : Test) :=
  ∀ (D : Block) (ω : Config), T (part D ω) =
    ∑ A ∈ finiteTuples n (part D ω), (pathWeight L A).toReal * q (g D (cut D ω) A)

private theorem recenter (L : ℕ) (b : ℝ≥0) (q : Projection) {g : Score n}
    (hg : Covariant g) {T : Test} (hT : Represents L q g T)
    (hi : ∀ D, Integrable (localRow L g D) (percolationMeasure L b)) (D : Block) :
    ∑ x ∈ D, (∫ ω, q (localRow L g (D.image (· - x)) ω) ∂percolationMeasure L b) =
      ∫ ω, T (part D ω) ∂percolationMeasure L b := by
  let μ := percolationMeasure L b
  let F (x : Site) (ω : Config) := q (weighted L g D ω x)
  have he x : F x ∘ shiftConfig x = fun ω => q (localRow L g (D.image (· - x)) ω) := by
    funext ω
    have h := weighted_shift L hg (D.image (· - x)) ω x
    rw [Finset.image_image,show ((· + x) ∘ (· - x) : Site → Site) = id from funext fun a =>
      sub_add_cancel a x,Finset.image_id] at h
    exact congrArg q h
  have hint (x) : Integrable (F x) μ := by
    rw [← (measurePreserving_shiftConfig L b x).integrable_comp_emb
      (shiftConfig x).measurableEmbedding, he]
    exact q.integrable_comp (hi _)
  have hin (x) : (∫ ω, q (localRow L g (D.image (· - x)) ω) ∂μ) = ∫ ω, F x ω ∂μ := by
    rw [← (measurePreserving_shiftConfig L b x).integral_comp' (F x)]
    exact integral_congr_ae (ae_of_all _ fun ω => congrFun (he x).symm ω)
  change ∑ x ∈ D, (∫ ω, q (localRow L g (D.image (· - x)) ω) ∂μ) = _
  simp_rw [hin]
  rw [← integral_finsetSum D (fun x _ => hint x)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [F,← map_sum,distribute,hT D ω]
  simp only [map_sum,map_smul,smul_eq_mul]

private def Local (L : ℕ) (g : Score n) :=
  ∀ {D : Block} {r : ℕ} {σ η : Config}, good L n r σ → η ≤ σ →
    window L n r ⊆ D → ∀ A : Path n, (∀ j, A j ⊆ cube (n * (r+L+1))) →
    g D (cut D η) A = g univ η A

private def full (L : ℕ) (g : Score n) (ω : Config) := row L (g univ ω) ω

private theorem score_limit (hL : 1 ≤ L) {c : ℝ≥0} (hc0 : 0 < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (q : Projection) (g : Score n)
    (hm : ∀ D A, Measurable fun η => g D η A) (hs : Covariant g) (hl : Local L g)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : ∀ D η, Poly C p (g D η))
    (T : Test) (hT : Represents L q g T) :
    TendstoUniformlyOn (avg L T)
      (fun t : ℝ => q (∫ ω, full L g ω ∂percolationMeasure L t.toNNReal)) atTop (Icc 0 (c : ℝ)) := by
  let m := n+n+p
  have hmF : Measurable (full L g) := row_meas L (hm univ)
  have hmD := local_meas L hm
  have bF {r σ η} (hr : good L n r σ) (hη : η ≤ σ) :
      ‖full L g η‖ ≤ C * ((window L n r).card : ℝ)^m :=
    bound_row hL hC hr hη (hb _ _)
  have bD (D : Block) {r σ η} (hr : good L n r σ) (hη : η ≤ σ) :
      ‖localRow L g D η‖ ≤ C * ((window L n r).card : ℝ)^m :=
    bound_row hL hC hr ((cut_le _ _).trans hη)
      (poly_mask hC (hb _ _) (fun A => ∀ j, (A j : Set Site) ⊆ D))
  obtain ⟨K,hK⟩ := bound_means hL hc0 hc n m hC
  have hiF := hK _ hmF @bF
  have hiD D := hK _ (hmD D) (@bD D)
  have bq (x : ℂ) (r : ℕ) (h : ‖x‖ ≤ C * ((window L n r).card : ℝ)^m) :
      ‖q x‖ ≤ ‖q‖ * C * ((window L n r).card : ℝ)^m := by
    rw [mul_assoc]
    exact (q.le_opNorm x).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hlim := cutoff_means_uniform hL hc0 hc n m (mul_nonneg (norm_nonneg q) hC)
    (fun ω => q (full L g ω)) (fun D ω => q (localRow L g D ω))
    (q.continuous.measurable.comp hmF) (fun D => q.continuous.measurable.comp (hmD D))
    (fun hr hη => bq _ _ (bF hr hη)) (fun D {_ _ _} hr hη => bq _ _ (bD D hr hη))
    (fun hr hη hd => congrArg q (row_local hr hη hd g (hl hr hη hd)))
  have hdist (D : Block) (t : ℝ) (ht : t ∈ Icc 0 (c : ℝ)) :
      dist (∫ ω, q (full L g ω) ∂percolationMeasure L t.toNNReal)
        (∫ ω, q (localRow L g D ω) ∂percolationMeasure L t.toNNReal) ≤ ‖q‖ * (K+K) := by
    rw [q.integral_comp_comm (hiF t ht).1,q.integral_comp_comm (hiD D t ht).1]
    exact (q.lipschitzWith.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_le_norm_add_norm ..).trans (add_le_add (hiF t ht).2 (hiD D t ht).2)) (norm_nonneg q))
  have h := box_uniform (nonempty_Icc.mpr c.coe_nonneg) L _ _ hlim hdist
  refine (h.congr_right (fun t ht => q.integral_comp_comm (hiF t ht).1)).congr
    (.of_forall fun m t ht => ?_)
  exact congrArg (· / ((cube m).card : ℝ)) (recenter L _ q hs hT (fun D => (hiD D t ht).1) _)

private def summand (L : ℕ) (f : Config → Path n → ℂ) (A : Path n) (ω : Config) :=
  if pathOccurs ω A then entry L (f ω) A else 0

private theorem sum_integral (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Config → Path n → ℂ) (hm : ∀ A, Measurable fun ω => f ω A)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : ∀ ω, Poly C p (f ω)) :
    HasSum (fun A => ∫ ω, summand L f A ω ∂percolationMeasure L β)
      (∫ ω, row L (f ω) ω ∂percolationMeasure L β) := by
  let μ := percolationMeasure L β
  obtain ⟨M,hM,hB⟩ := envelope hL hβ n (n+n+p) hC
  have he (S : Finset (Path n)) (ω : Config) :
      ∑ A ∈ S, summand L f A ω = row L (fun A => if A ∈ S then f ω A else 0) ω := by
    unfold row
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun A hA => by simp [summand,entry,hA]
    intro A hA
    simp [entry,hA]
  have hi A : Integrable (summand L f A) μ := by
    have hm' : Measurable (summand L f A) :=
      (((hm A).const_smul (pathWeight L A).toReal).div_const _).indicator (measurable_occ A)
    refine hM.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [hB] with ω ⟨r,hr,hle⟩
    rw [← Finset.sum_singleton (f := fun A => summand L f A ω) A, he]
    exact (bound_row hL hC hr le_rfl (poly_mask hC (hb ω) _)).trans hle
  change Tendsto (fun S : Finset (Path n) => ∑ A ∈ S, ∫ ω, summand L f A ω ∂μ) atTop _
  simp_rw [← integral_finsetSum _ (fun A _ => hi A)]
  apply tendsto_integral_filter_of_dominated_convergence M
    (.of_forall fun S => (integrable_finsetSum S (fun A _ => hi A)).1) _ hM
  · filter_upwards [hB] with ω ⟨r,hr,_⟩
    let S := Fintype.piFinset fun _ : Fin n => (window L n r).powerset
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop S] with T hT
    refine tsum_eq_sum (s := T) fun A ha => ?_
    by_cases h : pathOccurs ω A
    · have hz : pathWeight L A = 0 := by
        by_contra hn
        exact ha (hT (Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_powerset.mpr (path_within hr le_rfl h hn j)))
      simp [entry,hz]
    simp [h]
  · refine .of_forall fun S => ?_
    filter_upwards [hB] with ω ⟨r,hr,hle⟩
    rw [he]
    exact (bound_row hL hC hr le_rfl (poly_mask hC (hb ω) _)).trans hle

private theorem condition_entry (L : ℕ) (β : ℝ≥0) (f : Config → Path n → ℂ)
    (hm : ∀ A, Measurable fun ω => f ω A)
    (hclose : ∀ ω A, f (closeAt (pathUnion A) ω) A = f ω A) (A : Path n) :
    let μ := percolationMeasure L β
    (∫ ω, summand L f A ω ∂μ) =
      ∫ ω, summand L (fun _ A => ∫ η, f η A ∂μ) A ω ∂μ := by
  intro μ
  by_cases h : ∃ ω, pathOccurs ω A
  · obtain ⟨σ,hσ⟩ := h
    obtain ⟨ht,h0⟩ := (occ_iff ..).mp hσ
    choose x hx using (show ∀ i, ∃ x, x ∈ A i from Auxiliary545.ne ht)
    let E := {ω | pathOccurs ω A}
    have he : E = ⋂ j, {ω | cluster ω (x j) = (A j : Set Site)} := by
      ext ω
      simp only [E,mem_ofPred_eq,occ_iff,mem_iInter]
      exact ⟨fun h j => Auxiliary545.occ (h.1.1 j) (hx j),fun h => ⟨⟨fun j => ⟨x j,h j⟩,ht.2⟩,h0⟩⟩
    have hc : (∫ ω in E, f ω A ∂μ) = (μ E).toReal • (∫ ω, f ω A ∂μ) := by
      rw [he]
      simpa only [hclose] using tuple_exterior_conditioning L β A x hx (fun ω => f ω A) (hm A)
    change (∫ ω, E.indicator (fun ω => entry L (f ω) A) ω ∂μ) =
      ∫ ω, E.indicator (fun _ => entry L (fun B => ∫ η, f η B ∂μ) A) ω ∂μ
    have hE : MeasurableSet E := measurable_occ A
    rw [integral_indicator hE,integral_indicator hE,setIntegral_const]
    simp only [entry,integral_div,integral_smul,hc]
    simp only [Complex.real_smul,measureReal_def]
    ring
  push Not at h
  simp [summand,h]

private theorem condition_row (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Config → Path n → ℂ) (hm : ∀ A, Measurable fun ω => f ω A)
    (hclose : ∀ ω A, f (closeAt (pathUnion A) ω) A = f ω A)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : ∀ ω, Poly C p (f ω)) :
    (∫ ω, row L (f ω) ω ∂percolationMeasure L β) =
      rootBracketComplex L β (F16.pathSum L n fun A => ∫ ω, f ω A ∂percolationMeasure L β) := by
  let F (A : Path n) := ∫ ω, f ω A ∂percolationMeasure L β
  have hbF : Poly C p F := by
    intro Q A ha
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := percolationMeasure L β) (ae_of_all _ fun ω => hb ω Q A ha)
  have h := sum_integral hL hβ (fun _ => F) (fun _ => measurable_const) hC p (fun _ => hbF)
  simp_rw [row_eq] at h
  exact ((sum_integral hL hβ f hm hC p hb).congr_fun fun A =>
    (condition_entry L β f hm hclose A).symm).unique h

private def off (L : ℕ) (U : Block) (ω : Config) (g : Block → ℂ) :=
  ∑' B : clustersOff U ω, ((mergeRate L U B).toReal : ℂ) * finLift g B

private theorem off_eq (L : ℕ) (U : Block) (ω : Config) (g : Block → ℂ) :
    off L U ω g = ∑' B : Block, if (B : Set Site) ∈ clustersOff U ω then
      ((mergeRate L U B).toReal : ℂ) * g B else 0 := by
  let H := fun B : Set Site => ((mergeRate L U B).toReal : ℂ) * finLift g B
  let S := clustersOff U ω
  refine (tsum_subtype S H).trans ?_
  have eq : S.indicator H = {B : Set Site | B.Finite}.indicator (S.indicator H) := by
    funext B
    by_cases h : B.Finite <;> simp [h,indicator_apply,H,finLift]
  rw [eq, ← tsum_subtype]
  refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun B => S.indicator H B.val)).symm.trans ?_
  refine tsum_congr fun B => ?_
  change S.indicator H (B : Set Site) = _
  simp [indicator_apply,S,H,finLift_coe]

private def trunc (D : Set Site) (g : Block → ℂ) (B : Block) :=
  if (B : Set Site) ⊆ D then g B else 0

omit [NeZero n] in
private theorem off_local {r : ℕ} {D U : Block} {σ η : Config}
    (hg : good L n r σ) (hη : η ≤ σ) (hD : window L n r ⊆ D)
    (hU : U ⊆ cube (n * (r+L+1))) (g : Block → ℂ) :
    off L U (cut D η) (trunc D g) = off L U η g := by
  rw [off_eq,off_eq]
  refine tsum_congr fun B => ?_
  by_cases hz : mergeRate L U B = 0
  · simp [hz]
  obtain ⟨x,hx,hne⟩ := rate_contact hz
  have ha := near_within (V := (U : Set Site)) hU hne
  have hs : n * (r+L+1) + L + r ≤ (n+1) * (r+L+1) := by rw [Nat.add_mul n 1]; omega
  have hsub : cluster (closeAt U η) x ⊆ D :=
    (cluster_within hg ((Auxiliary13.closeAt_le U η).trans hη) ha
      ((Nat.le_add_right _ _).trans hs)).trans
        (show (cube _ : Set Site) ⊆ D from (cube_le hs).trans hD)
  have hc : closeAt U (cut D η) = cut D (closeAt U η) := by
    funext e; simp only [cut,closeAt]; split_ifs <;> rfl
  have he : clusterOff U (cut D η) x = clusterOff U η x := by
    unfold clusterOff
    rw [hc,cluster_cut _ _ _ hsub]
  rw [Auxiliary93.mem_shape_event (Finset.mem_coe.mp hx),Auxiliary93.mem_shape_event (Finset.mem_coe.mp hx),he]
  split
  · rename_i h
    have hB : (B : Set Site) ⊆ D := fun _ hy => hsub (show _ ∈ clusterOff U η x from h.symm ▸ hy).2
    rw [trunc,ite_eq_left hB]
  rfl

private theorem off_shift (L : ℕ) (U D : Block) (ω : Config) (z : Site)
    (g g' : Block → ℂ) (h : ∀ B, g' (B.image (· + z)) = g B) :
    off L (U.image (· + z)) (shiftConfig z ω) (trunc (D.image (· + z)) g') =
      off L U ω (trunc D g) := by
  rw [off_eq,off_eq,← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun B => ?_
  rw [Auxiliary93.translate_apply]
  obtain rfl | ⟨x,hx⟩ := B.eq_empty_or_nonempty
  · simp [mergeRate]
  have he : ((B.image (· + z) : Block) : Set Site) ∈
      clustersOff (U.image (· + z)) (shiftConfig z ω) ↔ (B : Set Site) ∈ clustersOff U ω := by
    rw [Auxiliary93.mem_shape_event (Finset.mem_image_of_mem (· + z) hx),Auxiliary93.mem_shape_event hx,
      Auxiliary276.clusterOff_shiftConfig,Finset.coe_image,(add_left_injective z).image_injective.eq_iff]
  simp only [he]
  simp only [trunc,Finset.coe_image,Auxiliary45.mergeRate_shift,
    Set.image_subset_image_iff (add_left_injective z),h]

private theorem off_part (L : ℕ) (D : Block) (ω : Config) (A : Path n)
    (hA : A ∈ finiteTuples n (part D ω)) (g : Block → ℂ) :
    off L (pathUnion A) (cut D ω) (trunc D g) =
      ∑ B ∈ (part D ω).filter (fun B => ∀ j, A j ≠ B),
        ((mergeRate L (pathUnion A) B).toReal : ℂ) * g B := by
  have hev := ((tuples_iff ..).mp hA).1
  have he (B : Block) (hn : B.Nonempty) :
      (B : Set Site) ∈ clustersOff (pathUnion A) (cut D ω) ↔
        (B : Set Site) ∈ clusters (cut D ω) ∧ ∀ j, A j ≠ B := by
    have hh := Set.ext_iff.mp (Auxiliary545.snoc_ev A ⟨B,hn⟩) (cut D ω)
    rw [mem_inter_iff, and_iff_right hev] at hh
    have hsn := Fin.comp_snoc (fun X : Block => (X : Set Site)) A B
    change (fun j => ((Fin.snoc A B : Path (n+1)) j : Set Site)) = _ at hsn
    rw [← show cut D ω ∈ tupleEvent (Fin.snoc A B : Path (n+1)) ↔
      (B : Set Site) ∈ clustersOff (pathUnion A) (cut D ω) from hh]
    simp only [tupleEvent,mem_ofPred_eq,hsn,Fin.snoc_injective_iff,Fin.forall_fin_succ',
      Fin.snoc_last,Fin.snoc_castSucc,Function.comp_def,forall_const,hev.1,hev.2,true_and,mem_range,not_exists,Finset.coe_inj]
  rw [off_eq,tsum_eq_sum (s := (part D ω).filter (fun B => ∀ j, A j ≠ B))]
  · refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hB
    have hn := (windowPartition_ok (D := D) (Equiv.refl _) ω).1 B hb
    obtain ⟨hc,hs⟩ := (part_iff ..).mp hb
    rw [ite_eq_left ((he B hn).mpr ⟨hc,ha⟩),trunc,ite_eq_left (show (B : Set Site) ⊆ D from hs)]
  · intro B hB
    split
    · rename_i h
      obtain rfl|hn := B.eq_empty_or_nonempty
      · simp [mergeRate]
      have hh := (he B hn).mp h
      have hs : ¬ (B : Set Site) ⊆ D := fun hs => hB
        (Finset.mem_filter.mpr ⟨(part_iff ..).mpr ⟨hh.1,hs⟩,hh.2⟩)
      rw [trunc,ite_eq_right hs,mul_zero]
    rfl

private theorem vertex_shift (L : ℕ) (β : ℝ≥0) (U : Block) (a b c d z : Site) :
    vertexDeficit L β (U.image (· + z)) (a+z) (b+z) (c+z) (d+z) =
      vertexDeficit L β U a b c d := by
  let μ := percolationMeasure L β
  have h (s : Set Config) : μ s = μ (shiftConfig z ⁻¹' s) :=
    ((measurePreserving_shiftConfig L β z).measure_preimage_emb
      (shiftConfig z).measurableEmbedding s).symm
  have he (u v : Site) :
      twoPointOff L β (U.image (· + z)) (u+z) (v+z) = twoPointOff L β U u v := by
    unfold twoPointOff
    rw [h]
    congr 1
    ext ω
    simp only [mem_preimage,mem_ofPred_eq,Auxiliary276.clusterOff_shiftConfig,
      (add_left_injective z).mem_set_image]
  rw [vertexDeficit,vertexDeficit,he,he]
  congr 2
  rw [h]
  congr 1
  ext ω
  simp only [mem_preimage,mem_ofPred_eq,Auxiliary276.clusterOff_shiftConfig,
    (add_left_injective z).mem_set_image]

private def endpoint (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) (U : Block) :=
  phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k

private theorem endpoint_shift (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) (U : Block) (z : Site) :
    endpoint L β k (shiftTuple z A) (U.image (· + z)) = endpoint L β k A U := by
  unfold endpoint phasedPathEndDeficit
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Auxiliary155.shiftTuple_apply,Equiv.coe_addRight,Auxiliary276.attachWeight_image]
  congr 1
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun w => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  exact tsum_congr fun y => by
    simp only [Equiv.coe_addRight,add_sub_add_right_eq_sub,vertex_shift]

omit [NeZero n] in
private theorem union_shift (A : Path n) (z : Site) :
    pathUnion (shiftTuple z A) = (pathUnion A).image (· + z) := by
  ext x
  simp only [pathUnion,Auxiliary155.shiftTuple_apply,Finset.mem_biUnion,Finset.mem_image]
  grind

private def value (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) :=
  endpoint L β k A (pathUnion A)
private def chords (L : ℕ) (A : Path n) :=
  ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
private def chord (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) :=
  value L β k A * (chords L A : ℂ)
private def changeEnd (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) (B : Block) :=
  endpoint L β k A (pathUnion A ∪ B) - value L β k A
private def growth (L : ℕ) (β : ℝ≥0) (k : Wave) : Score n :=
  fun D ω A => off L (pathUnion A) ω (trunc D (changeEnd L β k A))

private theorem value_cov (L : ℕ) (β : ℝ≥0) (k : Wave) (z : Site) (A : Path n) :
    value L β k (shiftTuple z A) = value L β k A := by
  rw [value,union_shift,endpoint_shift,value]

private theorem chord_cov (L : ℕ) (β : ℝ≥0) (k : Wave) (z : Site) (A : Path n) :
    chord L β k (shiftTuple z A) = chord L β k A := by
  simp only [chord,value_cov,chords,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift]

private theorem growth_cov (L : ℕ) (β : ℝ≥0) (k : Wave) :
    Covariant (growth (n := n) L β k) := by
  intro D ω z A
  rw [growth,growth,union_shift]
  refine off_shift L _ _ _ _ _ _ fun B => ?_
  rw [changeEnd,union_shift,← Finset.image_union,endpoint_shift,value_cov,changeEnd]

private theorem endpoint_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Wave) {Q : Block} {A : Path n} (hA : ∀ j, A j ⊆ Q) (U : Block) :
    ‖endpoint L β k A U‖ ≤ (chiReal L β)^2 * (Q.card : ℝ)^2 := by
  refine (phased_end_norm_le hL hβ _ _ _ _).trans ?_
  rw [mul_comm ((chiReal L β)^2),pow_two (Q.card : ℝ)]
  gcongr <;> exact hA _

private theorem chord_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Wave) :
    Poly ((n : ℝ)^2 * chiReal L β ^ 2) 3 (chord (n := n) L β k) := by
  intro Q A hA
  have hc : 0 ≤ chords L A := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [chord,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  exact (mul_le_mul (endpoint_bound hL hβ k hA _) (chord_rate_le hL hA) hc
    (by positivity)).trans_eq (by ring)

private theorem growth_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Wave) (D : Set Site) (η : Config) :
    Poly (2 * chiReal L β ^ 2) 3 (growth (n := n) L β k D η) := by
  intro Q A hA
  have hu : pathUnion A ⊆ Q := Finset.biUnion_subset.mpr (fun i _ => hA i)
  have hb (B : Block) :
      ‖trunc D (changeEnd L β k A) B‖ ≤ 2 * (chiReal L β ^ 2 * (Q.card : ℝ)^2) := by
    unfold trunc
    split
    · rw [two_mul]
      exact (norm_sub_le ..).trans (add_le_add (endpoint_bound hL hβ k hA _)
        (endpoint_bound hL hβ k hA _))
    rw [norm_zero]; positivity
  refine (sum_off_norm_le hL (pathUnion A) η _ (by positivity) hb).trans ?_
  exact (mul_le_mul_of_nonneg_right (show ((pathUnion A).card : ℝ) ≤ Q.card by
    exact_mod_cast Finset.card_le_card hu) (by positivity)).trans_eq (by ring)

private theorem growth_meas (L : ℕ) (β : ℝ≥0) (k : Wave) (D : Set Site) (A : Path n) :
    Measurable fun η => growth L β k D η A :=
  Auxiliary45.measurable_tsum_clustersOff_complex (pathUnion A)
    (fun Y => ((mergeRate L (pathUnion A) Y).toReal : ℂ) *
      finLift (trunc D (changeEnd L β k A)) Y)
    (fun Y h => by simp [finLift,h])

private theorem trunc_univ (g : Block → ℂ) : trunc univ g = g := by
  funext B
  simp [trunc]

private theorem growth_local (L : ℕ) (β : ℝ≥0) (k : Wave) :
    Local L (growth (n := n) L β k) := by
  intro D r σ η hg hη hD A ha
  have hu : pathUnion A ⊆ cube (n * (r+L+1)) := Finset.biUnion_subset.mpr fun i _ => ha i
  rw [growth,growth,trunc_univ,off_local hg hη hD hu]

private def domainTerm (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Path n) :=
  ∫ ω, off L (pathUnion A) ω (changeEnd L β k A) ∂percolationMeasure L β

private theorem growth_mean (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Wave) :
    (∫ ω, full L (growth (n := n) L β k) ω ∂percolationMeasure L β) =
      rootBracketComplex L β (F16.pathSum L n (domainTerm L β k)) := by
  have he (ω : Config) (A : Path n) :
      growth L β k univ (closeAt (pathUnion A) ω) A = growth L β k univ ω A := by
    simp only [growth,off_eq,Auxiliary49.clustersOff_closeAt]
  have h := condition_row hL hβ (growth (n := n) L β k univ) (growth_meas L β k univ)
    he (by positivity : 0 ≤ 2 * chiReal L β ^ 2) 3 (growth_bound hL hβ k univ)
  simp only [growth,trunc_univ] at h
  exact h

end
end Z6.Auxiliary878
