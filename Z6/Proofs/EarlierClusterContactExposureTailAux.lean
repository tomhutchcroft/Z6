module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Conditional exposure of the earlier cluster

Exposing the earlier cluster leaves a wired seed with independent residual boundary bonds. A
specified exterior cluster stays separate when none of its boundary bonds open.
-/

public section

open Classical MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary244

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Sample := Config × Config
private noncomputable abbrev card (A : Set Site) : ℝ≥0∞ := A.encard
private abbrev late (q : Sample) : Config := fun e => q.1 e || q.2 e
private noncomputable abbrev μ := percolationMeasure

private theorem wired_volume (C : Finset Site) (ω r : Config) (v : Site) (hv : v ∈ C) :
    card (cluster (seedConfig C ω r) v) = (C.card : ℝ≥0∞) +
      ∑' D : clustersOff C ω, if Auxiliary57.boundaryHit C r D then card D else 0 := by
  classical
  let K := cluster (seedConfig C ω r) v
  have hsplit := sum_add_tsum_compl C (Set.indicator K (fun _ => (1 : ℝ≥0∞)))
  change (K.encard : ℝ≥0∞) = _
  rw [← ENNReal.tsum_set_one, tsum_subtype K (fun _ => (1 : ℝ≥0∞)), ← hsplit]
  have hin : (∑ x ∈ C, K.indicator (fun _ => (1 : ℝ≥0∞)) x) = C.card := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro a ha
    exact Set.indicator_of_mem (Auxiliary57.seed_subset_cluster C ω r hv ha) _
  rw [hin]
  congr 1
  calc
    _ = ∑' x : {x : Site // x ∉ C},
        if Auxiliary57.boundaryHit C r (cluster (closeAt C ω) x) then (1 : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro x
      have hmem : x.val ∈ K ↔ Auxiliary57.boundaryHit C r (cluster (closeAt C ω) x) := by
        change x.val ∈ cluster (seedConfig C ω r) v ↔ _
        rw [← Auxiliary57.later_eq_cluster C ω r hv, Auxiliary57.mem_later_iff_seed_or_boundaryHit]
        change (x.val ∈ C ∨ (x.val ∉ C ∧ _)) ↔ _
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact (x.property h).elim
          · exact h
        · exact fun h => Or.inr ⟨x.property, h⟩
      simp [Set.indicator, hmem]
    _ = _ := by
      rw [← Auxiliary49.tsum_clustersOff_vertices C ω
        (fun D _ => if Auxiliary57.boundaryHit C r D then (1 : ℝ≥0∞) else 0)]
      apply tsum_congr
      intro D
      split_ifs
      · change (∑' _ : (D : Set Site), (1 : ℝ≥0∞)) = (D.val.encard : ℝ≥0∞)
        exact ENNReal.tsum_set_one _
      · simp

private theorem wired_other_cluster (C : Finset Site) (ω r : Config) (h0 : (0 : Site) ∈ C)
    (v : Site) (hv : v ∉ C) :
    let B := cluster (closeAt C ω) v
    (v ∈ cluster (seedConfig C ω r) 0 ↔ Auxiliary57.boundaryHit C r B) ∧
    (¬ Auxiliary57.boundaryHit C r B → cluster (seedConfig C ω r) v = B) := by
  intro B
  have hh : v ∈ cluster (seedConfig C ω r) 0 ↔ Auxiliary57.boundaryHit C r B := by
    rw [← Auxiliary57.later_eq_cluster C ω r h0, Auxiliary57.mem_later_iff_seed_or_boundaryHit]
    simp [hv, B]
  refine ⟨hh, fun hsurv => ?_⟩
  have hdis (a : Site) (ha : a ∈ cluster (seedConfig C ω r) v) : a ∉ C := by
    intro hac
    have h := (Auxiliary57.seed_subset_cluster C ω r h0) hac
    have he := (cluster_eq_of_mem h).symm.trans (cluster_eq_of_mem ha)
    exact hsurv (hh.mp (he.symm ▸ mem_cluster_self _ v))
  have he : closeAt C (seedConfig C ω r) = closeAt C ω := by
    classical
    funext e
    simp only [closeAt, seedConfig]
    split_ifs <;> rfl
  simpa only [he] using (Auxiliary270.closeAt_preserves_cluster C (seedConfig C ω r) v hdis).symm

private theorem reached_of_agree_boundary (C : Finset Site) (ω r r' : Config)
    (h0 : (0 : Site) ∈ C) (v : Site) (hv : v ∉ C)
    (hagree : ∀ a ∈ C, ∀ b ∈ cluster (closeAt C ω) v, ∀ h : a ≠ b,
      r ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = r' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩)
    (hreach : v ∈ cluster (seedConfig C ω r) 0) :
    v ∈ cluster (seedConfig C ω r') 0 := by
  let B := cluster (closeAt C ω) v
  have hinv (x : Site) (hx : x ∈ cluster (seedConfig C ω r) 0) :
      x ∈ C ∨ (cluster (closeAt C ω) x = B → x ∈ cluster (seedConfig C ω r') 0) := by
    change Relation.ReflTransGen _ 0 x at hx
    induction hx with
    | refl => exact Or.inl h0
    | @tail a b _ hstep ih =>
      obtain ⟨hne, hopen⟩ := hstep
      by_cases hb : b ∈ C
      · exact Or.inl hb
      right
      intro he
      by_cases ha : a ∈ C
      · have hbB : b ∈ B := he ▸ mem_cluster_self _ b
        have hop := (Auxiliary57.seedConfig_boundary C ω r ha hb hne).symm.trans hopen
        exact Relation.ReflTransGen.tail (Auxiliary57.seed_subset_cluster C ω r' h0 ha) ⟨hne,
          (Auxiliary57.seedConfig_boundary C ω r' ha hb hne).trans ((hagree a ha b hbB hne).symm.trans hop)⟩
      · have hop := (Auxiliary57.seedConfig_exterior C ω r ha hb hne).symm.trans hopen
        have hab : b ∈ cluster (closeAt C ω) a := Relation.ReflTransGen.single ⟨hne,
          (Auxiliary57.closeAt_exterior C ω ha hb hne).trans hop⟩
        have haB := (cluster_eq_of_mem hab).symm.trans he
        exact Relation.ReflTransGen.tail ((ih.resolve_left ha) haB) ⟨hne,
          (Auxiliary57.seedConfig_exterior C ω r' ha hb hne).trans hop⟩
  exact (hinv v hreach).resolve_left hv rfl

/-- Hit and survival events for disjoint exterior clusters use disjoint boundary bonds. -/
private theorem measure_survive_hit (L : ℕ) (s : ℝ≥0) (C : Finset Site)
    (ω : Config) (h0 : (0 : Site) ∈ C) (v : Site) (hv : v ∉ C)
    (D : clustersOff C ω) (hBD : Disjoint (cluster (closeAt C ω) v) D.val) :
    μ L s ({r | ¬ Auxiliary57.boundaryHit C r (cluster (closeAt C ω) v)} ∩ {r | Auxiliary57.boundaryHit C r D}) =
      μ L s {r | ¬ Auxiliary57.boundaryHit C r (cluster (closeAt C ω) v)} *
        μ L s {r | Auxiliary57.boundaryHit C r D} := by
  let B := cluster (closeAt C ω) v
  let S (A : Set Site) : Set Bond := Set.range (fun p : C × A =>
    (s((p.1 : Site), (p.2 : Site)) : Sym2 Site)) |>.preimage Subtype.val
  have hBC : Disjoint B (C : Set Site) := Auxiliary57.cluster_closeAt_disjoint_seed C ω hv
  have hDC := Auxiliary57.clustersOff_disjoint_seed C ω D.property
  have hST : Disjoint (S B) (S D) := by
    rw [Set.disjoint_left]
    rintro e ⟨⟨c, b⟩, hb⟩ ⟨⟨c', d⟩, hd⟩
    rcases Sym2.eq_iff.mp (hb.trans hd.symm) with ⟨_, h⟩ | ⟨h, _⟩
    · exact Set.disjoint_left.mp hBD b.property (h ▸ d.property)
    · exact Set.disjoint_left.mp hDC (h ▸ d.property) c.property
  have hdet (x : Site) (hx : x ∉ C) (r r' : Config)
      (hag : ∀ e ∈ S (cluster (closeAt C ω) x), r e = r' e) :
      Auxiliary57.boundaryHit C r (cluster (closeAt C ω) x) ↔
        Auxiliary57.boundaryHit C r' (cluster (closeAt C ω) x) := by
    have ha (a : Site) (ha : a ∈ C) (b : Site) (hb : b ∈ cluster (closeAt C ω) x) (h : a ≠ b) :
        r ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = r' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
      hag _ ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    rw [← (wired_other_cluster C ω r h0 x hx).1, ← (wired_other_cluster C ω r' h0 x hx).1]
    exact ⟨reached_of_agree_boundary C ω r r' h0 x hx ha,
      reached_of_agree_boundary C ω r' r h0 x hx (fun a h₁ b h₂ h => (ha a h₁ b h₂ h).symm)⟩
  apply Auxiliary218.indep_percolation L s hST (Auxiliary57.measurableSet_no_boundaryHit C B hBC)
    (by simpa only [Set.compl_ofPred, not_not] using
      (Auxiliary57.measurableSet_no_boundaryHit C D hDC).compl)
  · exact fun r r' hag => not_congr (hdet v hv r r' hag)
  · obtain ⟨x, hx, hDx⟩ := D.property
    intro r r' hag
    change Auxiliary57.boundaryHit C r D ↔ Auxiliary57.boundaryHit C r' D
    rw [hDx] at hag ⊢
    exact hdet x hx r r' hag

private noncomputable def score (L : ℕ) (R : ℝ) (C : Set Site) (ω : Config) (v : Site) :
    ℝ≥0∞ :=
  open Classical in
  if v ∉ cluster ω 0 ∧ ENNReal.ofReal R < mergeRate L C (cluster ω v) then
    card (cluster ω 0) * card (cluster ω v) else 0

private theorem measurable_score (L : ℕ) (R : ℝ) (C : Set Site) (v : Site) :
    Measurable (fun ω => score L R C ω v) := by
  classical
  unfold score
  apply ((Auxiliary2965.measurable_size 0).mul (Auxiliary2965.measurable_size v)).ite _ measurable_const
  have h := measurableSet_lt (measurable_const (a := ENNReal.ofReal R))
    ((Auxiliary282.measurable_mergeRate L).comp (measurable_const.prodMk (Bridge.measurable_cluster v)) :
      Measurable fun ω => mergeRate L C (cluster ω v))
  exact (Auxiliary2965.measurable_mem 0 v).compl.inter h

private theorem lintegral_cluster_size (L : ℕ) (b : ℝ≥0) (v : Site) :
    ∫⁻ ω, card (cluster ω v) ∂μ L b = susceptibility L b := by
  rw [← volumeMoment_one L b]
  change _ = ∫⁻ ω, (card (cluster ω 0)) ^ (1 : ℕ) ∂μ L b
  simp only [pow_one]
  rw [← (measurePreserving_shiftConfig L b v).lintegral_comp (Auxiliary2965.measurable_size v)]
  exact lintegral_congr fun ω => by simpa only [zero_add] using Auxiliary2965.size_shift ω 0 v

private theorem offMoment_one_le (L : ℕ) (b : ℝ≥0) (C : Finset Site) (v : Site) :
    offMoment L b C 1 v ≤ susceptibility L b := by
  rw [← lintegral_cluster_size L b v]
  apply lintegral_mono
  intro ω
  simp only [pow_one]
  by_cases hv : v ∈ C
  · simp [clusterOff_of_mem hv]
  · rw [clusterOff_of_notMem hv]
    exact_mod_cast Set.encard_le_encard (cluster_mono (Auxiliary13.closeAt_le C ω) v)

/-- Each exterior cluster distinct from the surviving one contributes its ordinary hit
probability. The surviving cluster contributes zero to growth of the seed. -/
private theorem wired_score_slice (L : ℕ) (s : ℝ≥0) (R : ℝ) (hRpos : 0 < R) (C : Finset Site)
    (h0 : (0 : Site) ∈ C) (v : Site) (hv : v ∉ C) (ω : Config) :
    let B := cluster (closeAt C ω) v
    (∫⁻ r, score L R C (seedConfig C ω r) v ∂μ L s) ≤
      ENNReal.ofReal (Real.exp (-((s : ℝ) * R))) * card B *
        ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) *
          ∑' t : {x : Site // x ∉ C},
            ENNReal.ofReal (attachWeight L C t) *
              if t.val ∈ B then 0 else card (clusterOff C ω t)) := by
  classical
  intro B
  have : Countable (clustersOff C ω) :=
    ((Set.countable_range (cluster (closeAt C ω))).mono
      (show clustersOff C ω ⊆ _ by rintro D ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)).to_subtype
  by_cases hR : ENNReal.ofReal R < mergeRate L (C : Set Site) B
  · let E : Set Config := {r | ¬ Auxiliary57.boundaryHit C r B}
    have hBC : Disjoint B (C : Set Site) := Auxiliary57.cluster_closeAt_disjoint_seed C ω hv
    have hE : MeasurableSet E := Auxiliary57.measurableSet_no_boundaryHit C B hBC
    have hp : μ L s E ≤ ENNReal.ofReal (Real.exp (-((s : ℝ) * R))) := by
      rw [Auxiliary57.measure_no_boundaryHit L s C B hBC]
      have hR' : R < (mergeRate L (C : Set Site) B).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hRpos.le (Auxiliary57.mergeRate_lt_top L C B).ne).mp hR
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hR'.le s.coe_nonneg)))
    let addend (D : clustersOff C ω) (r : Config) : ℝ≥0∞ :=
      if Auxiliary57.boundaryHit C r D then card D else 0
    have hpoint (r : Config) :
        score L R C (seedConfig C ω r) v =
          card B * (E.indicator (fun _ => (C.card : ℝ≥0∞)) r +
            ∑' D, E.indicator (addend D) r) := by
      obtain ⟨hh, he⟩ : (v ∈ cluster (seedConfig C ω r) 0 ↔ Auxiliary57.boundaryHit C r B) ∧
          (¬ Auxiliary57.boundaryHit C r B → cluster (seedConfig C ω r) v = B) :=
        wired_other_cluster C ω r h0 v hv
      by_cases hr : r ∈ E
      · have hn : ¬ Auxiliary57.boundaryHit C r B := hr
        simp only [score, Set.indicator_of_mem hr, hh, hn, not_false_eq_true, true_and,
          he hn, hR, ite_true, wired_volume C ω r 0 h0, addend, mul_comm]
      · have hy : Auxiliary57.boundaryHit C r B := not_not.mp hr
        simp only [score, Set.indicator_of_notMem hr, hh, hy, not_true_eq_false, false_and,
          ite_false, tsum_zero, add_zero, mul_zero]
    have hm (D : clustersOff C ω) : Measurable (E.indicator (addend D)) := by
      apply Measurable.indicator _ hE
      apply measurable_const.ite _ measurable_const
      simpa only [Set.compl_ofPred, not_not] using
        (Auxiliary57.measurableSet_no_boundaryHit C D (Auxiliary57.clustersOff_disjoint_seed C ω D.property)).compl
    have hb (D : clustersOff C ω) :
        (∫⁻ r, E.indicator (addend D) r ∂μ L s) ≤
          μ L s E * ((s : ℝ≥0∞) * (mergeRate L C D * if D.val = B then 0 else card D)) := by
      by_cases h : D.val = B
      · have hz : E.indicator (addend D) = 0 := by
          funext r
          by_cases hr : r ∈ E
          · have hn : ¬ Auxiliary57.boundaryHit C r B := hr
            simp [addend, Set.indicator_of_mem hr, h, hn]
          · exact Set.indicator_of_notMem hr _
        simp [hz, h]
      · obtain ⟨x, hx, hD⟩ := D.property
        have hBD : Disjoint B D.val := by
          rw [Set.disjoint_left]
          intro t htB htD
          have he := (cluster_eq_of_mem (show t ∈ cluster (closeAt C ω) v from htB)).symm.trans
            (cluster_eq_of_mem (show t ∈ cluster (closeAt C ω) x from hD ▸ htD))
          exact h (hD.trans he.symm)
        let H : Set Config := {r | Auxiliary57.boundaryHit C r D}
        have hDC := Auxiliary57.clustersOff_disjoint_seed C ω D.property
        have hH : MeasurableSet H := by
          simpa only [H, Set.compl_ofPred, not_not] using
            (Auxiliary57.measurableSet_no_boundaryHit C D hDC).compl
        have heq : E.indicator (addend D) = (E ∩ H).indicator (fun _ => card D) := by
          funext r
          by_cases hr : r ∈ E <;> by_cases hh : r ∈ H <;>
            simp [addend, H, Set.indicator, hr, show Auxiliary57.boundaryHit C r D ↔ r ∈ H from Iff.rfl,
              hh]
        rw [heq, lintegral_indicator_const (hE.inter hH), measure_survive_hit L s C ω h0 v hv D hBD,
          ite_eq_right h]
        calc
          _ ≤ card D * (μ L s E * ((s : ℝ≥0∞) * mergeRate L C D)) := by
            gcongr
            rw [Auxiliary57.measure_boundaryHit L s C D hDC]
            exact Auxiliary57.hit_le_rate L s C D
          _ = _ := by ac_rfl
    have hs :
        (∑' D : clustersOff C ω, mergeRate L C D * if D.val = B then 0 else card D) =
          ∑' t : {x : Site // x ∉ C}, ENNReal.ofReal (attachWeight L C t) *
            if t.val ∈ B then 0 else card (clusterOff C ω t) := by
      rw [Auxiliary270.cluster_weight_eq_site L C ω (fun D => if D = B then 0 else card D)]
      apply tsum_congr
      intro t
      have he : cluster (closeAt C ω) t = B ↔ t.val ∈ B := by
        constructor
        · intro ht
          rw [← ht]
          exact mem_cluster_self _ _
        · exact cluster_eq_of_mem
      simp only [he, clusterOff_of_notMem t.property]
    simp_rw [hpoint]
    have hmeas : Measurable (fun r => E.indicator (fun _ => (C.card : ℝ≥0∞)) r +
        ∑' D, E.indicator (addend D) r) :=
      (measurable_const.indicator hE).add (Measurable.tsum hm)
    rw [lintegral_const_mul _ hmeas, lintegral_add_left (measurable_const.indicator hE),
      lintegral_indicator_const hE, lintegral_tsum fun D => (hm D).aemeasurable]
    calc
      _ ≤ card B * ((C.card : ℝ≥0∞) * μ L s E +
          ∑' D : clustersOff C ω, μ L s E *
            ((s : ℝ≥0∞) * (mergeRate L C D * if D.val = B then 0 else card D))) :=
        mul_le_mul_right (add_le_add_right (tsum_le_tsum hb) _) _
      _ = μ L s E * card B * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) *
          ∑' t : {x : Site // x ∉ C},
            ENNReal.ofReal (attachWeight L C t) *
              if t.val ∈ B then 0 else card (clusterOff C ω t)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hs]
        ring
      _ ≤ _ := by gcongr
  · have hzero (r : Config) : score L R C (seedConfig C ω r) v = 0 := by
      obtain ⟨hh, he⟩ : (v ∈ cluster (seedConfig C ω r) 0 ↔ Auxiliary57.boundaryHit C r B) ∧
          (¬ Auxiliary57.boundaryHit C r B → cluster (seedConfig C ω r) v = B) :=
        wired_other_cluster C ω r h0 v hv
      by_cases hr : Auxiliary57.boundaryHit C r B
      · simp [score, hh, hr]
      · simp [score, he hr, hR]
    simp only [hzero, lintegral_zero, zero_le]

/-- Conditional on an exterior cluster, the mean mass available to attach to the
seed is bounded by the unconditioned susceptibility times the total boundary rate. -/
private theorem wired_score_bound {L : ℕ} (hL : 1 ≤ L) (b s : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (R : ℝ) (hR : 0 < R)
    (C : Finset Site) (h0 : (0 : Site) ∈ C) (v : Site) :
    (∫⁻ q, score L R C (seedConfig C q.1 q.2) v ∂(μ L b).prod (μ L s)) ≤
      ENNReal.ofReal (Real.exp (-((s : ℝ) * R))) *
        (C.card : ℝ≥0∞) * (1 + (s : ℝ≥0∞) * susceptibility L b) * susceptibility L b := by
  by_cases hv : v ∈ C
  · have hz (q : Sample) : score L R C (seedConfig C q.1 q.2) v = 0 := by
      rw [score, ite_eq_right]
      exact fun h => h.1 (Auxiliary57.seed_subset_cluster C q.1 q.2 h0 hv)
    simp only [hz, lintegral_zero, zero_le]
  have hmScore : Measurable (fun q : Sample => score L R C (seedConfig C q.1 q.2) v) :=
    (measurable_score L R C v).comp (Auxiliary57.measurable_seedConfig C)
  rw [lintegral_prod _ hmScore.aemeasurable]
  let B (ω : Config) := cluster (closeAt C ω) v
  let e := ENNReal.ofReal (Real.exp (-((s : ℝ) * R)))
  let χ := susceptibility L b
  let w (t : {x : Site // x ∉ C}) := ENNReal.ofReal (attachWeight L C t)
  let U (D : Set Site) (ω : Config) := ∑' t : {x : Site // x ∉ C},
    w t * if t.val ∈ D then 0 else card (clusterOff C ω t)
  let f (ω : Config) := e * card (B ω) * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) * U (B ω) ω)
  refine (lintegral_mono (wired_score_slice L s R hR C h0 v hv)).trans ?_
  change ∫⁻ ω, f ω ∂μ L b ≤ _
  have hterm (D : Auxiliary270.ExteriorSet C) :
      let E := Auxiliary270.clusterEvent C v D.val
      (∫⁻ ω in E, f ω ∂μ L b) ≤
        μ L b E * (e * card D.val * ((C.card : ℝ≥0∞) +
          (s : ℝ≥0∞) * ((C.card : ℝ≥0∞) * χ))) := by
    intro E
    have hE : MeasurableSet E := Auxiliary270.measurable_clusterEvent C v D.val
    have hpoint (ω : Config) (hω : ω ∈ E) :
        f ω = e * card D.val * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) * U D.val ω) := by
      have hB : B ω = (D.val : Set Site) := hω
      dsimp only [f]
      rw [hB]
    let g (t : {x : Site // x ∉ C}) (ω : Config) :=
      w t * if t.val ∈ (D.val : Set Site) then 0 else card (clusterOff C ω t)
    have hm (t : {x : Site // x ∉ C}) : Measurable (g t) := by
      dsimp only [g]
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Auxiliary270.measurable_off_site C t)
    have hgU : U D.val = (fun ω => ∑' t, g t ω) := by
      funext ω
      apply tsum_congr
      intro t
      dsimp only [g]
      by_cases ht : t.val ∈ D.val <;> simp [ht]
    have hmU : Measurable (U D.val) := hgU ▸ Measurable.tsum hm
    have hu : (∫⁻ ω in E, U D.val ω ∂μ L b) ≤ μ L b E * ((C.card : ℝ≥0∞) * χ) := by
      rw [hgU]
      rw [lintegral_tsum fun t => (hm t).aemeasurable]
      have hbound (t : {x : Site // x ∉ C}) :
          (∫⁻ ω in E, g t ω ∂μ L b) ≤ w t * (μ L b E * χ) := by
        dsimp only [g]
        by_cases ht : t.val ∈ D.val
        · simp [ht]
        simp only [Finset.mem_coe, ht, ite_false]
        rw [lintegral_const_mul _ (Auxiliary270.measurable_off_site C t)]
        have h := Auxiliary270.lintegral_exterior_restoration L b C v D 1 one_ne_zero t
          (fun _ hm => cluster_conditioning_indep L b D.val v hm)
        simp only [pow_one, Auxiliary270.restoredVolume, ht, ite_false, zero_add] at h
        rw [show E = Auxiliary270.clusterEvent C v D.val from rfl, h]
        gcongr
        exact offMoment_one_le L b (C ∪ D.val) t
      calc
        _ ≤ ∑' t : {x : Site // x ∉ C}, w t * (μ L b E * χ) :=
          tsum_le_tsum hbound
        _ = (∑' t, w t) * (μ L b E * χ) := ENNReal.tsum_mul_right
        _ ≤ (C.card : ℝ≥0∞) * (μ L b E * χ) :=
          mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL C) _
        _ = _ := by ac_rfl
    have hsum : Measurable (fun ω => (C.card : ℝ≥0∞) + (s : ℝ≥0∞) * U D.val ω) :=
      measurable_const.add (measurable_const.mul hmU)
    rw [setLIntegral_congr_fun hE hpoint, lintegral_const_mul _ hsum,
      lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hmU]
    calc
      _ ≤ e * card D.val *
          ((C.card : ℝ≥0∞) * μ L b E + (s : ℝ≥0∞) * (μ L b E * ((C.card : ℝ≥0∞) * χ))) := by
        gcongr
      _ = _ := by ring
  have hmass :
      (∑' D : Auxiliary270.ExteriorSet C, μ L b (Auxiliary270.clusterEvent C v D.val) * card D.val) ≤ χ := by
    calc
      _ = ∫⁻ ω, card (B ω) ∂μ L b := by
        rw [Auxiliary270.lintegral_exterior_partition hb C ⟨v, hv⟩]
        apply tsum_congr
        intro D
        rw [setLIntegral_congr_fun (Auxiliary270.measurable_clusterEvent C v D.val)
          (g := fun _ => card D.val) (fun ω hω => by rw [show B ω = (D.val : Set Site) from hω]),
          setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω, card (cluster ω v) ∂μ L b := by
        apply lintegral_mono
        intro ω
        change ((B ω).encard : ℝ≥0∞) ≤ ((cluster ω v).encard : ℝ≥0∞)
        exact_mod_cast Set.encard_le_encard (cluster_mono (Auxiliary13.closeAt_le C ω) v)
      _ = χ := lintegral_cluster_size L b v
  rw [Auxiliary270.lintegral_exterior_partition hb C ⟨v, hv⟩]
  calc
    _ ≤ ∑' D : Auxiliary270.ExteriorSet C, μ L b (Auxiliary270.clusterEvent C v D.val) *
        (e * card D.val * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) * ((C.card : ℝ≥0∞) * χ))) :=
      tsum_le_tsum hterm
    _ = (e * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) * ((C.card : ℝ≥0∞) * χ))) *
          ∑' D : Auxiliary270.ExteriorSet C, μ L b (Auxiliary270.clusterEvent C v D.val) * card D.val := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun D => by ac_rfl
    _ ≤ (e * ((C.card : ℝ≥0∞) + (s : ℝ≥0∞) * ((C.card : ℝ≥0∞) * χ))) * χ :=
      mul_le_mul_right hmass _
    _ = _ := by ring

private theorem innerSeedEdges_single (C : Finset Site) :
    Auxiliary59.innerSeedEdges C C = Auxiliary59.innerSeedEdges C ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have hn : ¬ ∀ z ∈ (s(a,b) : Sym2 Site), z ∈ (∅ : Finset Site) :=
      fun h => Finset.notMem_empty a (h a (Sym2.mem_mk_left a b))
    simp only [Auxiliary59.innerSeedEdges, Set.mem_ofPred_eq, or_self, hn, or_false]

private theorem seedConfig_empty (ω r : Config) : seedConfig ∅ ω r = ω := by
  funext e
  simp [seedConfig]

private theorem conditioned_seed_law (L : ℕ) {b₀ b : ℝ≥0} (hb₀b : b₀ ≤ b)
    (C : Finset Site) :
    let E : Set Config := {ω | cluster ω 0 = (C : Set Site)}
    let U := fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges C ∅) (closeAt C q.1) q.2
    (((μ L b₀).prod (μ L (b - b₀))).restrict (E ×ˢ Set.univ)).map U =
      μ L b₀ E • ((μ L b).prod (μ L (b - b₀))).map (fun q : Sample => seedConfig C q.1 q.2) := by
  intro E U
  let cut := Prod.map (closeAt C) (id : Config → Config)
  let wire := fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges C ∅) q.1 q.2
  have hcut : Measurable cut := (measurable_closeAt C).prodMap measurable_id
  have hwire : Measurable wire := Auxiliary59.measurable_forcedUnion _
  have hmap : ((μ L b₀).restrict E).map (closeAt C) =
      μ L b₀ E • (μ L b₀).map (closeAt C) :=
    Auxiliary59.map_restrict_of_indep _ _ _ (measurable_closeAt C)
      (fun _ h => cluster_conditioning_indep L b₀ C 0 h)
  rw [show U = wire ∘ cut from rfl, ← Measure.map_map hwire hcut,
    ← Measure.restrict_prod_eq_prod_univ]
  change ((((μ L b₀).restrict E).prod (μ L (b - b₀))).map
    (Prod.map (closeAt C) id)).map wire = _
  rw [← Measure.map_prod_map _ _ (measurable_closeAt C) measurable_id, Measure.map_id,
    hmap, Measure.prod_smul_left, Measure.map_smul _ hwire.aemeasurable]
  congr 1
  have hw := Auxiliary59.masked_seed_law L b₀ b hb₀b C ∅
  have hd := Auxiliary59.double_seed_law L b (b - b₀) C ∅ (Finset.disjoint_empty_right C)
  simp only [Finset.union_empty] at hw hd
  simpa only [wire, seedConfig_empty] using hw.trans hd.symm

private theorem ae_finite_earlier_cluster {L : ℕ} {b₀ s : ℝ≥0}
    (hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L) (v : Site) :
    ∀ᵐ q : Sample ∂(μ L b₀).prod (μ L s), (cluster q.1 v).Finite :=
  (measurePreserving_fst (μ := μ L b₀) (ν := μ L s)).quasiMeasurePreserving.ae
    ((Auxiliary2965.ae_finite_clusters hb₀).mono fun _ h => h v)

private theorem lintegral_earlier_partition {L : ℕ} {b₀ s : ℝ≥0}
    (hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L) (f : Sample → ℝ≥0∞) :
    (∫⁻ q, f q ∂(μ L b₀).prod (μ L s)) =
      ∑' C : Finset Site, ∫⁻ q in {ω | cluster ω 0 = (C : Set Site)} ×ˢ Set.univ,
        f q ∂(μ L b₀).prod (μ L s) := by
  let E (C : Finset Site) := {ω : Config | cluster ω 0 = (C : Set Site)} ×ˢ
    (Set.univ : Set Config)
  have hcover : ∀ᵐ q : Sample ∂(μ L b₀).prod (μ L s), q ∈ ⋃ C, E C := by
    filter_upwards [ae_finite_earlier_cluster (s := s) hb₀ 0] with q hq
    exact Set.mem_iUnion.mpr ⟨hq.toFinset, hq.coe_toFinset.symm, Set.mem_univ _⟩
  have hd : Pairwise (fun C D => Disjoint (E C) (E D)) := by
    intro C D hCD
    apply Set.disjoint_left.mpr
    intro q hC hD
    exact hCD (Finset.coe_inj.mp
      ((show cluster q.1 0 = (C : Set Site) from hC.1).symm.trans
        (show cluster q.1 0 = (D : Set Site) from hD.1)))
  calc
    _ = ∫⁻ q in ⋃ C, E C, f q ∂(μ L b₀).prod (μ L s) := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = _ := lintegral_iUnion (s := E)
      (fun C => (measurableSet_cluster_eq 0 C).prod MeasurableSet.univ) hd f

theorem rooted_contact_bound {L : ℕ} (hL : 1 ≤ L) {b₀ b : ℝ≥0} (hb₀b : b₀ ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (R : ℝ) (hR : 0 < R)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) (v : Fin 6 → ℤ) :
    let η (q : (Bond → Bool) × (Bond → Bool)) := fun e => q.1 e || q.2 e
    (∫⁻ q, if v ∉ cluster (η q) 0 ∧
        ENNReal.ofReal R < mergeRate L (cluster q.1 0) (cluster (η q) v) then
        ((cluster (η q) 0).encard : ℝ≥0∞) *
          ((cluster (η q) v).encard : ℝ≥0∞) * F (cluster q.1 0) else 0
      ∂(percolationMeasure L b₀).prod (percolationMeasure L (b - b₀))) ≤
        ENNReal.ofReal (Real.exp (-(((b - b₀ : ℝ≥0) : ℝ) * R))) *
          (1 + ((b - b₀ : ℝ≥0) : ℝ≥0∞) * susceptibility L b) * susceptibility L b *
            ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L b₀ := by
  intro η
  let s := b - b₀
  let qlaw := (μ L b₀).prod (μ L s)
  let e := ENNReal.ofReal (Real.exp (-((s : ℝ) * R)))
  let χ := susceptibility L b
  let H (q : Sample) := score L R (cluster q.1 0) (late q) v * F (cluster q.1 0)
  have hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb₀b).trans_lt hb
  have hH (q : Sample) :
      (if v ∉ cluster (η q) 0 ∧ ENNReal.ofReal R < mergeRate L (cluster q.1 0) (cluster (η q) v)
        then card (cluster (η q) 0) * card (cluster (η q) v) * F (cluster q.1 0) else 0) = H q := by
    simp only [H, score, η]
    split_ifs <;> simp only [zero_mul]
  simp_rw [hH]
  change (∫⁻ q, H q ∂qlaw) ≤ e * (1 + (s : ℝ≥0∞) * χ) * χ *
    ∫⁻ ω, card (cluster ω 0) * F (cluster ω 0) ∂μ L b₀
  rw [lintegral_earlier_partition hb₀,
    lintegral_comp_cluster_eq_tsum hb₀ (fun A => card A * F A), ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro C
  dsimp only
  let E : Set Config := {ω | cluster ω 0 = (C : Set Site)}
  let U (q : Sample) := Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges C ∅) (closeAt C q.1) q.2
  let g (ω : Config) := score L R (C : Set Site) ω v * F (C : Set Site)
  have hg : Measurable g := (measurable_score L R C v).mul_const _
  have hU : Measurable U := (Auxiliary59.measurable_forcedUnion _).comp
    ((measurable_closeAt C).comp measurable_fst |>.prodMk measurable_snd)
  have hEU : MeasurableSet (E ×ˢ (Set.univ : Set Config)) :=
    (measurableSet_cluster_eq 0 C).prod MeasurableSet.univ
  change (∫⁻ q in E ×ˢ (Set.univ : Set Config), H q ∂qlaw) ≤
    e * (1 + (s : ℝ≥0∞) * χ) * χ * (μ L b₀ E * (card (C : Set Site) * F (C : Set Site)))
  by_cases h0 : (0 : Site) ∈ C
  · have hEq (q : Sample) (hq : q ∈ E ×ˢ (Set.univ : Set Config)) : H q = g (U q) := by
      have hC : cluster q.1 0 = (C : Set Site) := hq.1
      have he (x : Site) : cluster (late q) x = cluster (U q) x := by
        simpa only [U, late, Finset.union_self, innerSeedEdges_single] using
          Auxiliary59.full_cluster_eq_wired q.1 q.2 C C 0 0 x hC hC
      simp only [H, g, score, hC, he 0, he v]
    rw [setLIntegral_congr_fun hEU hEq, ← lintegral_map hg hU,
      conditioned_seed_law L hb₀b C, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hg (Auxiliary57.measurable_seedConfig C)]
    change μ L b₀ E * (∫⁻ q : Sample, score L R C (seedConfig C q.1 q.2) v * F (C : Set Site)
      ∂(μ L b).prod (μ L s)) ≤ _
    have hh : Measurable (fun q : Sample => score L R C (seedConfig C q.1 q.2) v) :=
      (measurable_score L R C v).comp (Auxiliary57.measurable_seedConfig C)
    rw [lintegral_mul_const _ hh]
    have hc : card (C : Set Site) = (C.card : ℝ≥0∞) := by
      change (((C : Set Site).encard : ℕ∞) : ℝ≥0∞) = _
      simp
    calc
      _ ≤ μ L b₀ E * ((e * (C.card : ℝ≥0∞) * (1 + (s : ℝ≥0∞) * χ) * χ) *
          F (C : Set Site)) := by
        gcongr
        exact wired_score_bound hL b s hb R hR C h0 v
      _ = _ := by rw [hc]; ac_rfl
  · have he : E = ∅ := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hm := mem_cluster_self ω (0 : Site)
      rw [h] at hm
      exact h0 hm
    simp [he]

end Z6.Auxiliary244

end
