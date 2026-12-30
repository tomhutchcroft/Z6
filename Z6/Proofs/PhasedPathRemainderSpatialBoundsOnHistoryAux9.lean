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
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TreeGraphBounds
import all Z6.Proofs.AdditiveWeightedExteriorDomainChange

/-!
# Domain change at an exposed vertex
Conditional on the cluster conditioning statement. Exposing the cluster of `w` off `F` and
conditioning on it (Markov property for the exterior law) turns the changes of the means, the
product and the distinct-cluster term into the exposure integrals of the statement.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Exposure
open Auxiliary270

private noncomputable abbrev mOf (L : ℕ) (β : ℝ≥0) :=
  Auxiliary560.m (percolationMeasure L β)
private noncomputable abbrev Dof (L : ℕ) (β : ℝ≥0) :=
  Auxiliary560.D (percolationMeasure L β)

/-- Exposure with an integrand that also depends on the configuration. -/
private noncomputable def ex (F : Finset Site) (w : Site) (q : Finset Site → Config → ℝ) (ω : Config) : ℝ :=
  if h : (clusterOff F ω w).Finite then q h.toFinset ω else 0

/-! ### Elementary facts -/
private theorem finLift_nonneg {f : Finset Site → ℝ} (hf : Monotone f) (h0 : f ∅ = 0) (K : Set Site) :
    0 ≤ finLift f K := by
  simp only [finLift]
  split_ifs with h
  · rw [← h0]; exact hf (Finset.empty_subset _)
  · exact le_rfl
private theorem finLift_empty (f : Finset Site → ℝ) (h0 : f ∅ = 0) : finLift f (∅ : Set Site) = 0 := by
  have := finLift_coe f ∅
  simpa [h0] using this

private theorem ob_nonneg {f : Finset Site → ℝ} (hf : Monotone f) (h0 : f ∅ = 0) (G : Finset Site)
    (x : Site) (ω : Config) : 0 ≤ Auxiliary560.obs G x f ω := finLift_nonneg hf h0 _

private theorem ob_of_mem {G : Finset Site} {x : Site} (hx : x ∈ G) (f : Finset Site → ℝ) (h0 : f ∅ = 0)
    (ω : Config) : Auxiliary560.obs G x f ω = 0 := by
  unfold Auxiliary560.obs; rw [clusterOff_of_mem hx]; exact finLift_empty f h0
private theorem dis_nonneg {u v : Site} {φ ψ : Finset Site → ℝ} (hφ : Monotone φ) (hψ : Monotone ψ)
    (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) (G : Finset Site) (ω : Config) : 0 ≤ Auxiliary560.distObs u v φ ψ G ω := by
  unfold Auxiliary560.distObs
  split_ifs
  · exact mul_nonneg (ob_nonneg hφ hφ0 _ _ _) (ob_nonneg hψ hψ0 _ _ _)
  · exact le_rfl
private theorem hitf_nonneg {x : Site} {f : Finset Site → ℝ} (hf : Monotone f) (h0 : f ∅ = 0)
    (C : Finset Site) : 0 ≤ Auxiliary560.hit x f C := by
  unfold Auxiliary560.hit
  split_ifs
  · rw [← h0]; exact hf (Finset.empty_subset _)
  · exact le_rfl

private theorem clusterOff_union_subset (F C : Finset Site) (ω : Config) (x : Site) :
    clusterOff (F ∪ C) ω x ⊆ clusterOff F ω x := by
  intro y hy
  have hx : x ∉ F ∪ C := hy.1
  have hxF : x ∉ F := fun h => hx (Finset.mem_union_left C h)
  rw [clusterOff_of_notMem hxF]
  rw [clusterOff_of_notMem hx, ← closeAt_comp F C ω] at hy
  exact cluster_mono (Auxiliary13.closeAt_le C (closeAt F ω)) x hy

private theorem ob_le {f : Finset Site → ℝ} (hf : Monotone f) {F : Finset Site} (C : Finset Site)
    {x : Site} (ω : Config) (hfin : (clusterOff F ω x).Finite) :
    Auxiliary560.obs (F ∪ C) x f ω ≤ Auxiliary560.obs F x f ω := by
  have hsub := clusterOff_union_subset F C ω x
  have hfin' := hfin.subset hsub
  simp only [Auxiliary560.obs, finLift, hfin, hfin', ↓reduceDIte]
  exact hf (Set.Finite.toFinset_subset_toFinset.mpr hsub)
private theorem measurable_finLift (f : Finset Site → ℝ) : Measurable (finLift f) := by
  apply (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne
  refine Set.Countable.ofPred_finite.mono fun s hs => ?_
  by_contra hn
  exact hs (by simp [finLift, show ¬ s.Finite from hn])
private theorem measurable_ob (G : Finset Site) (x : Site) (f : Finset Site → ℝ) :
    Measurable (Auxiliary560.obs G x f) :=
  (measurable_finLift f).comp (Auxiliary47.measurable_clusterOff' G x)

private theorem closeAt_empty' (η : Config) : closeAt (∅ : Finset Site) η = η := by
  funext e
  simp [closeAt]
private theorem clusterOff_cut (U : Finset Site) (x : Site) (hx : x ∉ U) (ω : Config) :
    clusterOff U ω x = clusterOff (∅ : Finset Site) (closeAt U ω) x := by
  rw [clusterOff_of_notMem hx, clusterOff_of_notMem (Finset.notMem_empty x), closeAt_empty']
private theorem ob_cut (G : Finset Site) (x : Site) (f : Finset Site → ℝ) (h0 : f ∅ = 0) (ω : Config) :
    Auxiliary560.obs G x f ω = (if x ∈ G then (fun _ => (0 : ℝ)) else Auxiliary560.obs ∅ x f) (closeAt G ω) := by
  by_cases hx : x ∈ G
  · simp only [hx, ↓reduceIte]; exact ob_of_mem hx f h0 ω
  · simp only [hx, ↓reduceIte]; unfold Auxiliary560.obs; rw [clusterOff_cut G x hx ω]
private theorem measurable_ob_cut (G : Finset Site) (x : Site) (f : Finset Site → ℝ) :
    Measurable (if x ∈ G then (fun _ => (0 : ℝ)) else Auxiliary560.obs ∅ x f) := by
  by_cases hx : x ∈ G
  · simp only [hx, ↓reduceIte]; exact measurable_const
  · simp only [hx, ↓reduceIte]; exact measurable_ob _ _ _
private theorem dis_cut (u v : Site) (φ ψ : Finset Site → ℝ) (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0)
    (G : Finset Site) (ω : Config) :
    Auxiliary560.distObs u v φ ψ G ω = (if u ∈ G ∨ v ∈ G then (fun _ => (0 : ℝ)) else Auxiliary560.distObs u v φ ψ ∅) (closeAt G ω) := by
  by_cases hu : u ∈ G
  · simp only [hu, true_or, ↓reduceIte]
    unfold Auxiliary560.distObs
    rw [ob_of_mem hu φ hφ0]
    simp
  by_cases hv : v ∈ G
  · simp only [hv, or_true, ↓reduceIte]
    unfold Auxiliary560.distObs
    rw [ob_of_mem hv ψ hψ0]
    simp
  simp only [hu, hv, or_self, ↓reduceIte]
  unfold Auxiliary560.distObs Auxiliary560.obs
  rw [clusterOff_cut G u hu ω, clusterOff_cut G v hv ω]
private theorem measurable_dis_cut (u v : Site) (φ ψ : Finset Site → ℝ) (G : Finset Site) :
    Measurable (if u ∈ G ∨ v ∈ G then (fun _ => (0 : ℝ)) else Auxiliary560.distObs u v φ ψ ∅) := by
  by_cases h : u ∈ G ∨ v ∈ G
  · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [h, ↓reduceIte]
    exact Measurable.ite (Auxiliary47.measurable_off_distinct ∅ u v)
      ((measurable_ob _ _ _).mul (measurable_ob _ _ _)) measurable_const

/-! ### The exposed cluster -/
private theorem ex_of_event {F : Finset Site} {w : Site} (hw : w ∉ F) (q : Finset Site → Config → ℝ)
    {C : Finset Site} {ω : Config} (hω : ω ∈ clusterEvent F w C) : ex F w q ω = q C ω := by
  have hK : clusterOff F ω w = (C : Set Site) := by
    rw [clusterOff_of_notMem hw]; exact hω
  have hfin : (clusterOff F ω w).Finite := by rw [hK]; exact C.finite_toSet
  have : hfin.toFinset = C := Finset.coe_injective (by rw [Set.Finite.coe_toFinset, hK])
  unfold ex
  simp only [hfin, ↓reduceDIte, this]
private theorem expo_of_event {F : Finset Site} {w : Site} (hw : w ∉ F) (g : Finset Site → ℝ)
    {C : Finset Site} {ω : Config} (hω : ω ∈ clusterEvent F w C) : Auxiliary560.obs F w g ω = g C :=
  ex_of_event hw (fun C _ => g C) hω

private theorem off_of_mem {F : Finset Site} {w : Site} {C : Finset Site} (hd : Disjoint F C)
    {ω : Config} (hω : ω ∈ clusterEvent F w C) {x : Site} (hx : x ∈ C) :
    clusterOff F ω x = (C : Set Site) := by
  have hxF : x ∉ F := fun h => Finset.disjoint_left.mp hd h hx
  have hω' : cluster (closeAt F ω) w = (C : Set Site) := hω
  have hxw : x ∈ cluster (closeAt F ω) w := by rw [hω']; exact hx
  rw [clusterOff_of_notMem hxF, cluster_eq_of_mem hxw]; exact hω'
private theorem off_union_of_notMem {F : Finset Site} {w : Site} {C : Finset Site} {ω : Config}
    (hω : ω ∈ clusterEvent F w C) {x : Site} (hx : x ∉ C) :
    clusterOff (F ∪ C) ω x = clusterOff F ω x := by
  have hω' : cluster (closeAt F ω) w = (C : Set Site) := hω
  by_cases hxF : x ∈ F
  · rw [clusterOff_of_mem (Finset.mem_union_left C hxF), clusterOff_of_mem hxF]
  · have hxU : x ∉ F ∪ C := by simp [hxF, hx]
    rw [clusterOff_of_notMem hxU, clusterOff_of_notMem hxF, ← closeAt_comp F C ω]
    apply closeAt_preserves_cluster
    intro v hv hvC
    have hvx : v ∈ cluster (closeAt F ω) w := by rw [hω']; exact hvC
    have hxy := (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hvx)
    have : x ∈ (C : Set Site) := by
      rw [← hω', ← hxy]; exact mem_cluster_self _ x
    exact hx this

private theorem mem_off_iff {F : Finset Site} {w : Site} (_hw : w ∉ F) {C : Finset Site}
    (hd : Disjoint F C) {ω : Config} (hω : ω ∈ clusterEvent F w C) (x : Site) :
    w ∈ clusterOff F ω x ↔ x ∈ C := by
  have hω' : cluster (closeAt F ω) w = (C : Set Site) := hω
  constructor
  · intro h
    by_cases hxF : x ∈ F
    · rw [clusterOff_of_mem hxF] at h; exact absurd h (Set.notMem_empty _)
    rw [clusterOff_of_notMem hxF] at h
    have h2 := cluster_eq_of_mem h
    have : x ∈ cluster (closeAt F ω) w := by rw [h2]; exact mem_cluster_self _ _
    rw [hω'] at this
    exact_mod_cast this
  · intro hx
    rw [off_of_mem hd hω hx]
    have : w ∈ cluster (closeAt F ω) w := mem_cluster_self _ _
    rw [hω'] at this
    exact this
private theorem ob_event_mem {F : Finset Site} {w : Site} {C : Finset Site} (hd : Disjoint F C)
    {ω : Config} (hω : ω ∈ clusterEvent F w C) {x : Site} (hx : x ∈ C) (f : Finset Site → ℝ) :
    Auxiliary560.obs F x f ω = f C := by
  unfold Auxiliary560.obs; rw [off_of_mem hd hω hx]; exact finLift_coe f C

private theorem ob_union_of_notMem {F : Finset Site} {w : Site} {C : Finset Site} {ω : Config}
    (hω : ω ∈ clusterEvent F w C) {x : Site} (hx : x ∉ C) (f : Finset Site → ℝ) :
    Auxiliary560.obs (F ∪ C) x f ω = Auxiliary560.obs F x f ω := by
  unfold Auxiliary560.obs; rw [off_union_of_notMem hω hx]
private theorem dis_diff {F : Finset Site} {w : Site} (hw : w ∉ F) {C : Finset Site}
    (hd : Disjoint F C) {ω : Config} (hω : ω ∈ clusterEvent F w C) (u v : Site)
    (φ ψ : Finset Site → ℝ) (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) :
    Auxiliary560.distObs u v φ ψ F ω - Auxiliary560.distObs u v φ ψ (F ∪ C) ω = Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω := by
  have hwC : w ∈ C := (mem_off_iff hw hd hω w).1 (by
    rw [clusterOff_of_notMem hw]; exact mem_cluster_self _ _)
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · have e1 := off_of_mem hd hω hu
    have e2 := off_of_mem hd hω hv
    have hF : Auxiliary560.distObs u v φ ψ F ω = 0 := by
      unfold Auxiliary560.distObs; rw [e1, e2]; simp
    have hU : Auxiliary560.distObs u v φ ψ (F ∪ C) ω = 0 := by
      unfold Auxiliary560.distObs; rw [ob_of_mem (Finset.mem_union_right F hu) φ hφ0]; simp
    rw [hF, hU, ob_of_mem (Finset.mem_union_right F hu) φ hφ0, ob_of_mem (Finset.mem_union_right F hv) ψ hψ0]
    simp
  · have hne : clusterOff F ω u ≠ clusterOff F ω v := by
      intro h
      have : w ∈ clusterOff F ω v := by
        rw [← h, off_of_mem hd hω hu]; exact hwC
      exact hv ((mem_off_iff hw hd hω v).1 this)
    have hF : Auxiliary560.distObs u v φ ψ F ω = Auxiliary560.obs F u φ ω * Auxiliary560.obs F v ψ ω := by
      unfold Auxiliary560.distObs; simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
    have hU : Auxiliary560.distObs u v φ ψ (F ∪ C) ω = 0 := by
      unfold Auxiliary560.distObs; rw [ob_of_mem (Finset.mem_union_right F hu) φ hφ0]; simp
    rw [hF, hU, ob_of_mem (Finset.mem_union_right F hu) φ hφ0, ob_event_mem hd hω hu, ob_union_of_notMem hω hv]
    simp [Auxiliary560.hit, hu, hv]
  · have hne : clusterOff F ω u ≠ clusterOff F ω v := by
      intro h
      have : w ∈ clusterOff F ω u := by
        rw [h, off_of_mem hd hω hv]; exact hwC
      exact hu ((mem_off_iff hw hd hω u).1 this)
    have hF : Auxiliary560.distObs u v φ ψ F ω = Auxiliary560.obs F u φ ω * Auxiliary560.obs F v ψ ω := by
      unfold Auxiliary560.distObs; simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
    have hU : Auxiliary560.distObs u v φ ψ (F ∪ C) ω = 0 := by
      unfold Auxiliary560.distObs; rw [ob_of_mem (Finset.mem_union_right F hv) ψ hψ0]; simp
    rw [hF, hU, ob_of_mem (Finset.mem_union_right F hv) ψ hψ0, ob_event_mem hd hω hv, ob_union_of_notMem hω hu]
    simp [Auxiliary560.hit, hu, hv]
    ring
  · have hU : Auxiliary560.distObs u v φ ψ (F ∪ C) ω = Auxiliary560.distObs u v φ ψ F ω := by
      unfold Auxiliary560.distObs Auxiliary560.obs
      rw [off_union_of_notMem hω hu, off_union_of_notMem hω hv]
    rw [hU]
    simp [Auxiliary560.hit, hu, hv]

/-! ### Partition by the exposed cluster -/

private theorem ae_cover {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Finset Site}
    {w : Site} (hw : w ∉ F) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ C : ExteriorSet F, ω ∈ clusterEvent F w C.val := by
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ F] with ω hω
  have hf : (cluster (closeAt F ω) w).Finite := hω ⟨_, ⟨w, hw, rfl⟩⟩
  let C := hf.toFinset
  have hC : (C : Set Site) = cluster (closeAt F ω) w := hf.coe_toFinset
  have hd : Disjoint F C := Finset.disjoint_left.mpr fun y hyF hyC =>
    Auxiliary49.not_mem_of_mem_cluster_closeAt hw (hC ▸ (show y ∈ (C : Set Site) from hyC)) hyF
  exact ⟨⟨C, hd⟩, hC.symm⟩
private theorem ae_of_pieces {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Finset Site}
    {w : Site} (hw : w ∉ F) {P : Config → Prop}
    (h : ∀ C : Finset Site, Disjoint F C → ∀ ω ∈ clusterEvent F w C, P ω) :
    ∀ᵐ ω ∂percolationMeasure L β, P ω := by
  filter_upwards [ae_cover hβ hw] with ω ⟨C, hC⟩
  exact h C.val C.property ω hC

private theorem restrict_union {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Finset Site} {w : Site} (hw : w ∉ F) :
    (percolationMeasure L β).restrict (⋃ C : ExteriorSet F, clusterEvent F w C.val) = percolationMeasure L β := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_cover hβ hw] with ω h
  obtain ⟨C, hC⟩ := h
  exact Set.mem_iUnion.mpr ⟨C, hC⟩
private theorem pairwise_disj (F : Finset Site) (w : Site) :
    Pairwise (Function.onFun Disjoint fun C : ExteriorSet F => clusterEvent F w C.val) := by
  intro C D hCD
  apply Set.disjoint_left.mpr
  intro ω hC hD
  apply hCD
  apply Subtype.ext
  exact Finset.coe_inj.mp ((show cluster (closeAt F ω) w = (C.val : Set Site) from hC).symm.trans
    (show cluster (closeAt F ω) w = (D.val : Set Site) from hD))

private theorem hasSum_event {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Finset Site}
    {w : Site} (hw : w ∉ F) {Θ : Config → ℝ} (hΘ : Integrable Θ (percolationMeasure L β)) :
    HasSum (fun C : ExteriorSet F => ∫ ω in clusterEvent F w C.val, Θ ω ∂percolationMeasure L β)
      (∫ ω, Θ ω ∂percolationMeasure L β) := by
  have hu := restrict_union hβ hw (F := F)
  have h := hasSum_integral_iUnion (μ := percolationMeasure L β)
    (s := fun C : ExteriorSet F => clusterEvent F w C.val) (f := Θ)
    (fun C => measurable_clusterEvent F w C.val) (pairwise_disj F w)
    (by rw [IntegrableOn, hu]; exact hΘ)
  rwa [hu] at h
private theorem piece_const {μ : Measure Config} [IsFiniteMeasure μ] {E : Set Config}
    (hE : MeasurableSet E) {Y : Config → ℝ} {c : ℝ} (hY : ∀ ω ∈ E, Y ω = c) :
    IntegrableOn Y E μ ∧ ∫ ω in E, Y ω ∂μ = (μ E).toReal * c := by
  refine ⟨(integrable_const c).integrableOn.congr_fun (fun ω hω => (hY ω hω).symm) hE, ?_⟩
  rw [setIntegral_congr_fun hE hY, setIntegral_const]
  simp [Measure.real]

private theorem hasSum_ones {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Finset Site}
    {w : Site} (hw : w ∉ F) :
    HasSum (fun C : ExteriorSet F =>
      (percolationMeasure L β (clusterEvent F w C.val)).toReal) 1 := by
  have h := hasSum_event hβ hw (Θ := fun _ => (1 : ℝ)) (integrable_const 1)
  have e : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, (1 : ℝ) ∂percolationMeasure L β =
      (percolationMeasure L β (clusterEvent F w C.val)).toReal := fun C => by
    rw [setIntegral_const]; simp [Measure.real]
  have h2 : ∫ ω, (1 : ℝ) ∂percolationMeasure L β = 1 := by simp
  rw [h2] at h
  simpa only [e] using h

private theorem integrable_of_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Finset Site} {w : Site} (hw : w ∉ F) {Z : Config → ℝ}
    (hZ0 : ∀ C : ExteriorSet F, ∀ ω ∈ clusterEvent F w C.val, 0 ≤ Z ω)
    (hZi : ∀ C : ExteriorSet F, IntegrableOn Z (clusterEvent F w C.val) (percolationMeasure L β))
    (hs : Summable fun C : ExteriorSet F =>
      ∫ ω in clusterEvent F w C.val, Z ω ∂percolationMeasure L β) :
    Integrable Z (percolationMeasure L β) := by
  have hn : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, ‖Z ω‖ ∂percolationMeasure L β =
      ∫ ω in clusterEvent F w C.val, Z ω ∂percolationMeasure L β := fun C =>
    setIntegral_congr_fun (measurable_clusterEvent F w C.val) (fun ω hω => Real.norm_of_nonneg (hZ0 C ω hω))
  have h := integrableOn_iUnion_of_summable_integral_norm (μ := percolationMeasure L β) (f := Z)
    (s := fun C : ExteriorSet F => clusterEvent F w C.val) hZi (by simpa only [hn] using hs)
  rw [IntegrableOn, restrict_union hβ hw] at h
  exact h

private theorem transfer_dir {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Finset Site}
    {w : Site} (hw : w ∉ F) {Θ Y : Config → ℝ}
    (hY0 : ∀ C : ExteriorSet F, ∀ ω ∈ clusterEvent F w C.val, 0 ≤ Y ω)
    (hYi : ∀ C : ExteriorSet F, IntegrableOn Y (clusterEvent F w C.val) (percolationMeasure L β))
    (hterm : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, Θ ω ∂percolationMeasure L β =
        ∫ ω in clusterEvent F w C.val, Y ω ∂percolationMeasure L β)
    (h : Integrable Θ (percolationMeasure L β)) :
    Integrable Y (percolationMeasure L β) ∧ ∫ ω, Θ ω ∂percolationMeasure L β = ∫ ω, Y ω ∂percolationMeasure L β := by
  have hsum := hasSum_event hβ hw h
  have hsum' : HasSum (fun C : ExteriorSet F =>
      ∫ ω in clusterEvent F w C.val, Y ω ∂percolationMeasure L β)
      (∫ ω, Θ ω ∂percolationMeasure L β) := by simpa only [hterm] using hsum
  have hY : Integrable Y (percolationMeasure L β) := integrable_of_summable hβ hw hY0 hYi hsum'.summable
  exact ⟨hY, hsum'.unique (hasSum_event hβ hw hY)⟩

private theorem integrable_expo_of_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Finset Site} {w : Site} (hw : w ∉ F) (g : Finset Site → ℝ) (B : ℝ)
    (hg0 : ∀ C : Finset Site, 0 ≤ g C) (hgB : ∀ C : Finset Site, g C ≤ B) :
    Integrable (Auxiliary560.obs F w g) (percolationMeasure L β) := by
  refine integrable_of_summable hβ hw (fun C ω hω => by rw [expo_of_event hw g hω]; exact hg0 _)
    (fun C => (piece_const (measurable_clusterEvent F w C.val) (fun ω hω => expo_of_event hw g hω)).1) ?_
  have hs : Summable fun C : ExteriorSet F =>
      (percolationMeasure L β (clusterEvent F w C.val)).toReal * B :=
    (hasSum_ones hβ hw).summable.mul_right B
  refine Summable.of_nonneg_of_le (fun C => ?_) (fun C => ?_) hs
  · rw [(piece_const (measurable_clusterEvent F w C.val) (fun ω hω => expo_of_event hw g hω)).2]
    exact mul_nonneg ENNReal.toReal_nonneg (hg0 _)
  · rw [(piece_const (measurable_clusterEvent F w C.val) (fun ω hω => expo_of_event hw g hω)).2]
    exact mul_le_mul_of_nonneg_left (hgB _) ENNReal.toReal_nonneg

/-! ### Markov property -/
private theorem setIntegral_cut {L : ℕ} {β : ℝ≥0} (hci : CondInd L β) (F : Finset Site) (w : Site)
    (C : ExteriorSet F) (h : Config → ℝ) (hh : Measurable h) :
    ∫ ω in clusterEvent F w C.val, h (closeAt (F ∪ C.val) ω) ∂percolationMeasure L β =
      (percolationMeasure L β (clusterEvent F w C.val)).toReal *
        ∫ ω, h (closeAt (F ∪ C.val) ω) ∂percolationMeasure L β := by
  have hcut : Measurable (closeAt (F ∪ C.val)) := measurable_closeAt _
  have hmap : ((percolationMeasure L β).restrict (clusterEvent F w C.val)).map
      (closeAt (F ∪ C.val)) = percolationMeasure L β (clusterEvent F w C.val) •
        (percolationMeasure L β).map (closeAt (F ∪ C.val)) :=
    Auxiliary59.map_restrict_of_indep _ _ _ hcut
      (exterior_conditioning L β F C.val w C.property (fun E hE => hci C.val w E hE))
  calc ∫ ω in clusterEvent F w C.val, h (closeAt (F ∪ C.val) ω) ∂percolationMeasure L β
      = ∫ y, h y ∂((percolationMeasure L β).restrict (clusterEvent F w C.val)).map (closeAt (F ∪ C.val)) :=
        (integral_map hcut.aemeasurable hh.aestronglyMeasurable).symm
    _ = ∫ y, h y ∂(percolationMeasure L β (clusterEvent F w C.val) •
          (percolationMeasure L β).map (closeAt (F ∪ C.val))) := by rw [hmap]
    _ = (percolationMeasure L β (clusterEvent F w C.val)).toReal •
          ∫ y, h y ∂(percolationMeasure L β).map (closeAt (F ∪ C.val)) :=
        integral_smul_measure _ _
    _ = _ := by rw [integral_map hcut.aemeasurable hh.aestronglyMeasurable, smul_eq_mul]
private theorem setIntegral_ob {L : ℕ} {β : ℝ≥0} (hci : CondInd L β) (F : Finset Site) (w : Site)
    (C : ExteriorSet F) (x : Site) (f : Finset Site → ℝ) (h0 : f ∅ = 0) :
    ∫ ω in clusterEvent F w C.val, Auxiliary560.obs (F ∪ C.val) x f ω ∂percolationMeasure L β =
      (percolationMeasure L β (clusterEvent F w C.val)).toReal * mOf L β (F ∪ C.val) x f := by
  have key := setIntegral_cut hci F w C
    (if x ∈ F ∪ C.val then (fun _ => (0 : ℝ)) else Auxiliary560.obs ∅ x f) (measurable_ob_cut _ _ _)
  have e : ∀ ω, (if x ∈ F ∪ C.val then (fun _ => (0 : ℝ)) else Auxiliary560.obs ∅ x f)
      (closeAt (F ∪ C.val) ω) = Auxiliary560.obs (F ∪ C.val) x f ω := fun ω => (ob_cut _ x f h0 ω).symm
  simp only [e] at key
  exact key
private theorem setIntegral_dis {L : ℕ} {β : ℝ≥0} (hci : CondInd L β) (F : Finset Site) (w : Site)
    (C : ExteriorSet F) (u v : Site) (φ ψ : Finset Site → ℝ) (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) :
    ∫ ω in clusterEvent F w C.val, Auxiliary560.distObs u v φ ψ (F ∪ C.val) ω ∂percolationMeasure L β =
      (percolationMeasure L β (clusterEvent F w C.val)).toReal * Dof L β u v φ ψ (F ∪ C.val) := by
  have key := setIntegral_cut hci F w C (if u ∈ F ∪ C.val ∨ v ∈ F ∪ C.val then (fun _ => (0 : ℝ)) else Auxiliary560.distObs u v φ ψ ∅)
    (measurable_dis_cut _ _ _ _ _)
  have e : ∀ ω, (if u ∈ F ∪ C.val ∨ v ∈ F ∪ C.val then (fun _ => (0 : ℝ)) else Auxiliary560.distObs u v φ ψ ∅)
      (closeAt (F ∪ C.val) ω) = Auxiliary560.distObs u v φ ψ (F ∪ C.val) ω :=
    fun ω => (dis_cut u v φ ψ hφ0 hψ0 _ ω).symm
  simp only [e] at key
  exact key
private theorem ae_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (x : Site) : ∀ᵐ ω ∂percolationMeasure L β, (clusterOff F ω x).Finite := by
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ F] with ω hω
  by_cases hx : x ∈ F
  · rw [clusterOff_of_mem hx]; exact Set.finite_empty
  · rw [clusterOff_of_notMem hx]; exact hω ⟨_, ⟨x, hx, rfl⟩⟩

/-! ### One root -/
private theorem inc_lemma {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hci : CondInd L β)
    {F : Finset Site} {w : Site} (hw : w ∉ F) (x : Site) (f : Finset Site → ℝ)
    (hf : Monotone f) (h0 : f ∅ = 0)
    (hint : ∀ C : Finset Site, Integrable (Auxiliary560.obs (F ∪ C) x f) (percolationMeasure L β)) :
    Integrable (Auxiliary560.obs F w (fun C => mOf L β F x f - mOf L β (F ∪ C) x f)) (percolationMeasure L β) ∧
      (∫ ω, Auxiliary560.obs F w (fun C => mOf L β F x f - mOf L β (F ∪ C) x f) ω ∂percolationMeasure L β) =
        ∫ ω in {ω | w ∈ clusterOff F ω x}, Auxiliary560.obs F x f ω ∂percolationMeasure L β ∧
      Integrable (Auxiliary560.obs F w (Auxiliary560.hit x f)) (percolationMeasure L β) ∧
      (∫ ω, Auxiliary560.obs F w (Auxiliary560.hit x f) ω ∂percolationMeasure L β) =
        ∫ ω in {ω | w ∈ clusterOff F ω x}, Auxiliary560.obs F x f ω ∂percolationMeasure L β := by
  have hF : Integrable (Auxiliary560.obs F x f) (percolationMeasure L β) := by
    simpa only [Finset.union_empty] using hint ∅
  have hS : MeasurableSet {ω : Config | w ∈ clusterOff F ω x} :=
    (Auxiliary47.measurable_clusterOff' F x) (measurableSet_mem w)
  have hm0 : ∀ C, 0 ≤ mOf L β (F ∪ C) x f := fun C =>
    integral_nonneg fun ω => ob_nonneg hf h0 _ _ _
  have hmle : ∀ C, mOf L β (F ∪ C) x f ≤ mOf L β F x f := fun C => by
    apply integral_mono_ae (hint C) hF
    filter_upwards [ae_finite hβ F x] with ω hω using ob_le hf C ω hω
  have hY : Integrable (Auxiliary560.obs F w (fun C => mOf L β (F ∪ C) x f)) (percolationMeasure L β) :=
    integrable_expo_of_bound hβ hw _ _ hm0 hmle
  have hΘpieces : ∀ C : ExteriorSet F, IntegrableOn (ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω)) (clusterEvent F w C.val)
        (percolationMeasure L β) := fun C =>
    (hint C.val).integrableOn.congr_fun (fun ω hω => (ex_of_event hw (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) hω).symm)
      (measurable_clusterEvent F w C.val)
  have hterm : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) ω
          ∂percolationMeasure L β =
        ∫ ω in clusterEvent F w C.val, Auxiliary560.obs F w (fun C => mOf L β (F ∪ C) x f) ω
          ∂percolationMeasure L β := fun C => by
    have e1 : ∫ ω in clusterEvent F w C.val, ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) ω ∂percolationMeasure L β =
        ∫ ω in clusterEvent F w C.val, Auxiliary560.obs (F ∪ C.val) x f ω ∂percolationMeasure L β :=
      setIntegral_congr_fun (measurable_clusterEvent F w C.val)
        (fun ω hω => ex_of_event hw (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) hω)
    rw [e1, setIntegral_ob hci F w C x f h0, (piece_const (measurable_clusterEvent F w C.val)
        (fun ω hω => expo_of_event hw (fun C => mOf L β (F ∪ C) x f) hω)).2]
  have hΘ : Integrable (ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω)) (percolationMeasure L β) := by
    refine integrable_of_summable hβ hw
      (fun C ω hω => by simp only [ex_of_event hw _ hω]; exact ob_nonneg hf h0 _ _ _)
      hΘpieces ?_
    simp only [hterm]
    refine (hasSum_event hβ hw hY).summable
  have hΘY : ∫ ω, ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) ω ∂percolationMeasure L β =
      ∫ ω, Auxiliary560.obs F w (fun C => mOf L β (F ∪ C) x f) ω ∂percolationMeasure L β :=
    (transfer_dir hβ hw (fun C ω hω => by rw [expo_of_event hw _ hω]; exact hm0 _)
      (fun C => (piece_const (measurable_clusterEvent F w C.val)
        (fun ω hω => expo_of_event hw (fun C => mOf L β (F ∪ C) x f) hω)).1)
      hterm hΘ).2
  have hae : ∀ᵐ ω ∂percolationMeasure L β, {ω | w ∈ clusterOff F ω x}.indicator (Auxiliary560.obs F x f) ω =
        Auxiliary560.obs F x f ω - ex F w (fun C ω => Auxiliary560.obs (F ∪ C) x f ω) ω := by
    refine ae_of_pieces hβ hw (fun C hd ω hω => ?_)
    simp only [ex_of_event hw _ hω]
    by_cases hx : x ∈ C
    · have hmem : ω ∈ {ω | w ∈ clusterOff F ω x} := (mem_off_iff hw hd hω x).2 hx
      rw [Set.indicator_of_mem hmem, ob_of_mem (Finset.mem_union_right F hx) f h0]; ring
    · have hmem : ω ∉ {ω | w ∈ clusterOff F ω x} := fun h => hx ((mem_off_iff hw hd hω x).1 h)
      rw [Set.indicator_of_notMem hmem, ob_union_of_notMem hω hx]; ring
  have hSint : ∫ ω in {ω | w ∈ clusterOff F ω x}, Auxiliary560.obs F x f ω ∂percolationMeasure L β =
      mOf L β F x f - ∫ ω, Auxiliary560.obs F w (fun C => mOf L β (F ∪ C) x f) ω ∂percolationMeasure L β := by
    rw [← integral_indicator hS, integral_congr_ae hae, integral_sub hF hΘ, hΘY]
    rfl
  have hinc : ∀ᵐ ω ∂percolationMeasure L β, Auxiliary560.obs F w (fun C => mOf L β F x f - mOf L β (F ∪ C) x f) ω =
        mOf L β F x f - Auxiliary560.obs F w (fun C => mOf L β (F ∪ C) x f) ω := by
    refine ae_of_pieces hβ hw (fun C hd ω hω => ?_)
    simp only [expo_of_event hw _ hω]
  have hhit : ∀ᵐ ω ∂percolationMeasure L β,
      Auxiliary560.obs F w (Auxiliary560.hit x f) ω = {ω | w ∈ clusterOff F ω x}.indicator (Auxiliary560.obs F x f) ω := by
    refine ae_of_pieces hβ hw (fun C hd ω hω => ?_)
    rw [expo_of_event hw _ hω]
    by_cases hx : x ∈ C
    · have hmem : ω ∈ {ω | w ∈ clusterOff F ω x} := (mem_off_iff hw hd hω x).2 hx
      rw [Set.indicator_of_mem hmem, ob_event_mem hd hω hx]
      simp [Auxiliary560.hit, hx]
    · have hmem : ω ∉ {ω | w ∈ clusterOff F ω x} := fun h => hx ((mem_off_iff hw hd hω x).1 h)
      rw [Set.indicator_of_notMem hmem]
      simp [Auxiliary560.hit, hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (integrable_const _ |>.sub hY).congr (by filter_upwards [hinc] with ω h; exact h.symm)
  · rw [integral_congr_ae hinc, integral_sub (integrable_const _) hY, hSint]
    simp
  · exact (hF.indicator hS).congr (by filter_upwards [hhit] with ω h; exact h.symm)
  · rw [integral_congr_ae hhit, integral_indicator hS]

/-! ### The distinct-cluster term -/
private theorem pair_lemma {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) {F : Finset Site} {w : Site} (hw : w ∉ F) (u v : Site)
    (φ ψ : Finset Site → ℝ) (hφ : Monotone φ) (hψ : Monotone ψ) (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0)
    (hu : ∀ C : Finset Site, Integrable (Auxiliary560.obs (F ∪ C) u φ) (percolationMeasure L β))
    (hv : ∀ C : Finset Site, Integrable (Auxiliary560.obs (F ∪ C) v ψ) (percolationMeasure L β))
    (hd : ∀ C : Finset Site, Integrable (Auxiliary560.distObs u v φ ψ (F ∪ C)) (percolationMeasure L β))
    (h5 : Integrable (Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C))) (percolationMeasure L β)) :
    Integrable (Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
        Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ)) (percolationMeasure L β) ∧
      Dof L β u v φ ψ F - ∫ ω, Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C)) ω ∂percolationMeasure L β =
        ∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
          Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) ω ∂percolationMeasure L β := by
  have hm0 : ∀ (x : Site) (f : Finset Site → ℝ), Monotone f → f ∅ = 0 →
      ∀ C, 0 ≤ mOf L β (F ∪ C) x f := fun x f hf h0 C =>
    integral_nonneg fun ω => ob_nonneg hf h0 _ _ _
  have hdF : Integrable (Auxiliary560.distObs u v φ ψ F) (percolationMeasure L β) := by
    simpa only [Finset.union_empty] using hd ∅
  -- the distinct term
  have hΘ3 : Integrable (ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω)) (percolationMeasure L β) ∧
      ∫ ω, ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) ω ∂percolationMeasure L β =
        ∫ ω, Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C)) ω ∂percolationMeasure L β := by
    have hpieces : ∀ C : ExteriorSet F,
        IntegrableOn (ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω)) (clusterEvent F w C.val)
          (percolationMeasure L β) := fun C =>
      (hd C.val).integrableOn.congr_fun (fun ω hω => (ex_of_event hw (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) hω).symm)
        (measurable_clusterEvent F w C.val)
    have hYpieces : ∀ C : ExteriorSet F,
        IntegrableOn (Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C))) (clusterEvent F w C.val)
          (percolationMeasure L β) := fun C =>
      (piece_const (measurable_clusterEvent F w C.val)
        (fun ω hω => expo_of_event hw (fun C => Dof L β u v φ ψ (F ∪ C)) hω)).1
    have hterm : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) ω
            ∂percolationMeasure L β =
          ∫ ω in clusterEvent F w C.val, Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C)) ω
            ∂percolationMeasure L β := fun C => by
      have e1 : ∫ ω in clusterEvent F w C.val, ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) ω ∂percolationMeasure L β =
          ∫ ω in clusterEvent F w C.val, Auxiliary560.distObs u v φ ψ (F ∪ C.val) ω ∂percolationMeasure L β :=
        setIntegral_congr_fun (measurable_clusterEvent F w C.val)
          (fun ω hω => ex_of_event hw (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) hω)
      rw [e1, setIntegral_dis hci F w C u v φ ψ hφ0 hψ0, (piece_const (measurable_clusterEvent F w C.val)
          (fun ω hω => expo_of_event hw (fun C => Dof L β u v φ ψ (F ∪ C)) hω)).2]
    have hΘ : Integrable (ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω)) (percolationMeasure L β) := by
      refine integrable_of_summable hβ hw (fun C ω hω => by
          simp only [ex_of_event hw _ hω]; exact dis_nonneg hφ hψ hφ0 hψ0 _ _)
        hpieces ?_
      simp only [hterm]
      exact (hasSum_event hβ hw h5).summable
    refine ⟨hΘ, (transfer_dir hβ hw (Θ := ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω)) (fun C ω hω => by
        rw [expo_of_event hw _ hω]
        exact integral_nonneg fun ω => dis_nonneg hφ hψ hφ0 hψ0 _ _)
      hYpieces hterm hΘ).2⟩
  -- the identity on the exposure events
  have hpt : ∀ᵐ ω ∂percolationMeasure L β,
      ex F w (fun C ω => Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) ω =
        Auxiliary560.distObs u v φ ψ F ω - ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) ω := by
    refine ae_of_pieces hβ hw (fun C hdj ω hω => ?_)
    simp only [ex_of_event hw _ hω]
    exact (dis_diff hw hdj hω u v φ ψ hφ0 hψ0).symm
  have hΘ4 : Integrable (ex F w (fun C ω =>
      Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω)) (percolationMeasure L β) :=
    (hdF.sub hΘ3.1).congr (by filter_upwards [hpt] with ω h; exact h.symm)
  have hΘ4e : ∫ ω, ex F w (fun C ω =>
      Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) ω ∂percolationMeasure L β =
      Dof L β u v φ ψ F - ∫ ω, ex F w (fun C ω => Auxiliary560.distObs u v φ ψ (F ∪ C) ω) ω ∂percolationMeasure L β := by
    rw [integral_congr_ae hpt, integral_sub hdF hΘ3.1]
    rfl
  have hYpieces : ∀ C : ExteriorSet F, IntegrableOn (Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
        Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ)) (clusterEvent F w C.val) (percolationMeasure L β) :=
    fun C => (piece_const (measurable_clusterEvent F w C.val)
      (fun ω hω => expo_of_event hw (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
        Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) hω)).1
  have hpieces : ∀ C : ExteriorSet F, IntegrableOn (ex F w (fun C ω =>
        Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω))
        (clusterEvent F w C.val) (percolationMeasure L β) := fun C =>
    (((hv C.val).const_mul (Auxiliary560.hit u φ C.val)).add ((hu C.val).const_mul (Auxiliary560.hit v ψ C.val))).integrableOn.congr_fun
      (fun ω hω => (ex_of_event hw (fun C ω =>
        Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) hω).symm)
      (measurable_clusterEvent F w C.val)
  have hterm : ∀ C : ExteriorSet F, ∫ ω in clusterEvent F w C.val, ex F w (fun C ω =>
        Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) ω ∂percolationMeasure L β =
        ∫ ω in clusterEvent F w C.val, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
          Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) ω ∂percolationMeasure L β := fun C => by
    have e1 : ∫ ω in clusterEvent F w C.val, ex F w (fun C ω =>
        Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) ω ∂percolationMeasure L β =
        ∫ ω in clusterEvent F w C.val, (Auxiliary560.hit u φ C.val * Auxiliary560.obs (F ∪ C.val) v ψ ω +
          Auxiliary560.hit v ψ C.val * Auxiliary560.obs (F ∪ C.val) u φ ω) ∂percolationMeasure L β :=
      setIntegral_congr_fun (measurable_clusterEvent F w C.val) (fun ω hω => ex_of_event hw (fun C ω =>
          Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω) hω)
    rw [e1, integral_add ((hv C.val).const_mul _).integrableOn ((hu C.val).const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, setIntegral_ob hci F w C v ψ hψ0,
      setIntegral_ob hci F w C u φ hφ0,
      (piece_const (measurable_clusterEvent F w C.val)
        (fun ω hω => expo_of_event hw (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
          Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) hω)).2]
    ring
  have hY := transfer_dir hβ hw (Θ := ex F w (fun C ω =>
      Auxiliary560.hit u φ C * Auxiliary560.obs (F ∪ C) v ψ ω + Auxiliary560.hit v ψ C * Auxiliary560.obs (F ∪ C) u φ ω))
    (Y := Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ + Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ))
    (fun C ω hω => by
      rw [expo_of_event hw _ hω]
      exact add_nonneg (mul_nonneg (hitf_nonneg hφ hφ0 _) (hm0 v ψ hψ hψ0 _))
        (mul_nonneg (hitf_nonneg hψ hψ0 _) (hm0 u φ hφ hφ0 _)))
    hYpieces hterm hΘ4
  refine ⟨hY.1, ?_⟩
  rw [← hY.2, hΘ4e, hΘ3.2]
/-- The case of a deleted exposed vertex: the exposure is the constant `g ∅`. -/
private theorem expo_of_mem {F : Finset Site} {w : Site} (hw : w ∈ F) (g : Finset Site → ℝ)
    (ω : Config) : Auxiliary560.obs F w g ω = g ∅ := by
  unfold Auxiliary560.obs
  rw [clusterOff_of_mem hw]
  simpa using finLift_coe g ∅

private theorem set_empty_of_mem {F : Finset Site} {w : Site} (hw : w ∈ F) (x : Site) :
    {ω : Config | w ∈ clusterOff F ω x} = ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  by_cases hx : x ∈ F
  · rw [clusterOff_of_mem hx] at h; exact Set.notMem_empty _ h
  · rw [clusterOff_of_notMem hx] at h
    exact Auxiliary49.not_mem_of_mem_cluster_closeAt hx h hw

/-- The increasing observables vanish at a deleted root. Finite means and integrable exposure terms
are the domain of the real expectations. The three equalities record the mean, product, and
distinct-cluster changes for a single exposed vertex. -/
private theorem aux36_exterior_domain_change_at_exposed_vertex
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} * percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (w u v : Fin 6 → ℤ)
    (φ ψ : Finset (Fin 6 → ℤ) → ℝ) (hφ : Monotone φ) (hψ : Monotone ψ)
    (hφ₀ : φ ∅ = 0) (hψ₀ : ψ ∅ = 0) :
    let μ := percolationMeasure L β
    let obs (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) :=
      fun ω => finLift f (clusterOff G ω x)
    let m (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) := ∫ ω, obs G x f ω ∂μ
    let distinct (G : Finset (Fin 6 → ℤ)) := fun ω =>
      if clusterOff G ω u ≠ clusterOff G ω v then obs G u φ ω * obs G v ψ ω else 0
    let D (G : Finset (Fin 6 → ℤ)) := ∫ ω, distinct G ω ∂μ
    let expose := fun (f : Finset (Fin 6 → ℤ) → ℝ) ω => finLift f (clusterOff F ω w)
    let inc (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) := m F x f - m (F ∪ C) x f
    let hit (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) := if x ∈ C then f C else 0
    let pair := fun C => inc u φ C * inc v ψ C
    let first := fun C => hit u φ C * inc v ψ C
    let second := fun C => hit v ψ C * inc u φ C
    (∀ C : Finset (Fin 6 → ℤ), Integrable (obs (F ∪ C) u φ) μ ∧
      Integrable (obs (F ∪ C) v ψ) μ ∧ Integrable (distinct (F ∪ C)) μ) →
    Integrable (expose pair) μ → Integrable (expose first) μ → Integrable (expose second) μ →
    Integrable (expose (fun C => D (F ∪ C))) μ →
    Integrable (expose (inc u φ)) μ ∧ Integrable (expose (inc v ψ)) μ ∧
    (∫ ω, expose (inc u φ) ω ∂μ) = (∫ ω in {ω | w ∈ clusterOff F ω u}, obs F u φ ω ∂μ) ∧
    (∫ ω, expose (inc v ψ) ω ∂μ) = (∫ ω in {ω | w ∈ clusterOff F ω v}, obs F v ψ ω ∂μ) ∧
    (∫ ω, expose (fun C => m F u φ * m F v ψ - m (F ∪ C) u φ * m (F ∪ C) v ψ) ω ∂μ) =
      m F v ψ * (∫ ω, expose (inc u φ) ω ∂μ) + m F u φ * (∫ ω, expose (inc v ψ) ω ∂μ) - (∫ ω, expose pair ω ∂μ) ∧
    D F - (∫ ω, expose (fun C => D (F ∪ C)) ω ∂μ) = (∫ ω, expose (fun C => hit u φ C * m (F ∪ C) v ψ +
        hit v ψ C * m (F ∪ C) u φ) ω ∂μ) ∧
    (∫ ω, expose (fun C => (m F u φ * m F v ψ - D F) - (m (F ∪ C) u φ * m (F ∪ C) v ψ - D (F ∪ C))) ω ∂μ) =
      (∫ ω, expose first ω ∂μ) + (∫ ω, expose second ω ∂μ) - (∫ ω, expose pair ω ∂μ) := by
  intro μ obs m distinct D expose inc hit pair first second h1 h2 h3 h4 h5
  have hci : Auxiliary270.CondInd L β := by
    intro C x E hE
    exact h_cluster_conditioning_indep L β C x E hE
  by_cases hw : w ∈ F
  · have hex : ∀ (g : Finset (Fin 6 → ℤ) → ℝ) ω, expose g ω = g ∅ := fun g ω => expo_of_mem hw g ω
    have hS : ∀ x, {ω | w ∈ clusterOff F ω x} = (∅ : Set (Bond → Bool)) := fun x => set_empty_of_mem hw x
    have hexf : ∀ (g : Finset (Fin 6 → ℤ) → ℝ), expose g = fun _ => g ∅ := fun g => funext (hex g)
    simp only [hexf, hS, Measure.restrict_empty, integral_zero_measure, integrable_const, true_and]
    simp [hit, inc, pair, first, second]
  · have hu : ∀ C : Finset (Fin 6 → ℤ), Integrable (Auxiliary560.obs (F ∪ C) u φ) μ := fun C => (h1 C).1
    have hv : ∀ C : Finset (Fin 6 → ℤ), Integrable (Auxiliary560.obs (F ∪ C) v ψ) μ := fun C => (h1 C).2.1
    have hd : ∀ C : Finset (Fin 6 → ℤ), Integrable (Auxiliary560.distObs u v φ ψ (F ∪ C)) μ := fun C => (h1 C).2.2
    obtain ⟨Iu, Su, Hu, SHu⟩ := inc_lemma hβ hci hw u φ hφ hφ₀ hu
    obtain ⟨Iv, Sv, Hv, SHv⟩ := inc_lemma hβ hci hw v ψ hψ hψ₀ hv
    obtain ⟨G4i, G4e⟩ := pair_lemma hβ hci hw u v φ ψ hφ hψ hφ₀ hψ₀ hu hv hd h5
    have h2' : Integrable (Auxiliary560.obs F w (fun C => (mOf L β F u φ - mOf L β (F ∪ C) u φ) *
        (mOf L β F v ψ - mOf L β (F ∪ C) v ψ))) μ := h2
    have h3' : Integrable (Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C *
        (mOf L β F v ψ - mOf L β (F ∪ C) v ψ))) μ := h3
    have h4' : Integrable (Auxiliary560.obs F w (fun C => Auxiliary560.hit v ψ C *
        (mOf L β F u φ - mOf L β (F ∪ C) u φ))) μ := h4
    have h5' : Integrable (Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C))) μ := h5
    -- the product identity
    have hAe : ∀ᵐ ω ∂μ, Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ) ω =
        mOf L β F v ψ * Auxiliary560.obs F w (fun C => mOf L β F u φ - mOf L β (F ∪ C) u φ) ω +
          mOf L β F u φ * Auxiliary560.obs F w (fun C => mOf L β F v ψ - mOf L β (F ∪ C) v ψ) ω -
          Auxiliary560.obs F w (fun C => (mOf L β F u φ - mOf L β (F ∪ C) u φ) *
            (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω := by
      refine ae_of_pieces hβ hw (fun C hdj ω hω => ?_)
      simp only [expo_of_event hw _ hω]
      ring
    have hsum : Integrable (fun ω => mOf L β F v ψ * Auxiliary560.obs F w (fun C =>
        mOf L β F u φ - mOf L β (F ∪ C) u φ) ω +
        mOf L β F u φ * Auxiliary560.obs F w (fun C => mOf L β F v ψ -
          mOf L β (F ∪ C) v ψ) ω) μ := (Iu.const_mul _).add (Iv.const_mul _)
    have hAint : Integrable (Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ)) μ :=
      (hsum.sub h2').congr (by filter_upwards [hAe] with ω h; exact h.symm)
    have hAval : ∫ ω, Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ) ω ∂μ =
        mOf L β F v ψ * ∫ ω, Auxiliary560.obs F w (fun C => mOf L β F u φ - mOf L β (F ∪ C) u φ) ω ∂μ +
          mOf L β F u φ * ∫ ω, Auxiliary560.obs F w (fun C => mOf L β F v ψ - mOf L β (F ∪ C) v ψ) ω ∂μ -
          ∫ ω, Auxiliary560.obs F w (fun C => (mOf L β F u φ - mOf L β (F ∪ C) u φ) *
            (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω ∂μ := by
      rw [integral_congr_ae hAe, integral_sub hsum h2',
        integral_add (Iu.const_mul _) (Iv.const_mul _), integral_const_mul, integral_const_mul]
    -- the sum of the hit terms
    have hHae : ∀ᵐ ω ∂μ, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C *
          (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω +
        Auxiliary560.obs F w (fun C => Auxiliary560.hit v ψ C * (mOf L β F u φ - mOf L β (F ∪ C) u φ)) ω +
        Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
          Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) ω =
        mOf L β F v ψ * Auxiliary560.obs F w (Auxiliary560.hit u φ) ω +
          mOf L β F u φ * Auxiliary560.obs F w (Auxiliary560.hit v ψ) ω := by
      refine ae_of_pieces hβ hw (fun C hdj ω hω => ?_)
      simp only [expo_of_event hw _ hω]
      ring
    have hHval : (∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C *
          (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω ∂μ) +
        (∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit v ψ C * (mOf L β F u φ - mOf L β (F ∪ C) u φ)) ω ∂μ) +
        (∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C * mOf L β (F ∪ C) v ψ +
          Auxiliary560.hit v ψ C * mOf L β (F ∪ C) u φ) ω ∂μ) =
        mOf L β F v ψ * (∫ ω, Auxiliary560.obs F w (Auxiliary560.hit u φ) ω ∂μ) +
          mOf L β F u φ * (∫ ω, Auxiliary560.obs F w (Auxiliary560.hit v ψ) ω ∂μ) := by
      have h34 : Integrable (fun ω => Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C *
          (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω +
          Auxiliary560.obs F w (fun C => Auxiliary560.hit v ψ C *
          (mOf L β F u φ - mOf L β (F ∪ C) u φ)) ω) μ := h3'.add h4'
      rw [← integral_add h3' h4', ← integral_add h34 G4i, integral_congr_ae hHae,
        integral_add (Hu.const_mul _) (Hv.const_mul _), integral_const_mul, integral_const_mul]
    -- the last identity
    have hLae : ∀ᵐ ω ∂μ, Auxiliary560.obs F w (fun C => (mOf L β F u φ * mOf L β F v ψ - Dof L β u v φ ψ F) -
          (mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ - Dof L β u v φ ψ (F ∪ C))) ω =
        Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ) ω -
        Dof L β u v φ ψ F +
        Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C)) ω := by
      refine ae_of_pieces hβ hw (fun C hdj ω hω => ?_)
      simp only [expo_of_event hw _ hω]
      ring
    have hLval : ∫ ω, Auxiliary560.obs F w (fun C => (mOf L β F u φ * mOf L β F v ψ -
          Dof L β u v φ ψ F) - (mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ -
            Dof L β u v φ ψ (F ∪ C))) ω ∂μ =
        (∫ ω, Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ) ω ∂μ) -
        Dof L β u v φ ψ F +
        ∫ ω, Auxiliary560.obs F w (fun C => Dof L β u v φ ψ (F ∪ C)) ω ∂μ := by
      have hA2 : Integrable (fun ω => Auxiliary560.obs F w (fun C => mOf L β F u φ * mOf L β F v ψ -
          mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ) ω -
          Dof L β u v φ ψ F) μ := hAint.sub (integrable_const _)
      rw [integral_congr_ae hLae, integral_add hA2 h5', integral_sub hAint (integrable_const _)]
      simp
    refine ⟨Iu, Iv, Su, Sv, hAval, ?_, ?_⟩
    · exact G4e
    · have e1 := hHval
      have e2 := hLval
      have e3 := hAval
      have e4 := G4e
      have e5 : (∫ ω, Auxiliary560.obs F w (Auxiliary560.hit u φ) ω ∂μ) =
        ∫ ω, Auxiliary560.obs F w (fun C => mOf L β F u φ - mOf L β (F ∪ C) u φ) ω ∂μ :=
        SHu.trans Su.symm
      have e6 : (∫ ω, Auxiliary560.obs F w (Auxiliary560.hit v ψ) ω ∂μ) =
        ∫ ω, Auxiliary560.obs F w (fun C => mOf L β F v ψ - mOf L β (F ∪ C) v ψ) ω ∂μ :=
        SHv.trans Sv.symm
      change (∫ ω, Auxiliary560.obs F w (fun C => (mOf L β F u φ * mOf L β F v ψ -
          Dof L β u v φ ψ F) - (mOf L β (F ∪ C) u φ * mOf L β (F ∪ C) v ψ -
            Dof L β u v φ ψ (F ∪ C))) ω ∂μ) = _
      rw [hLval]
      rw [e5, e6] at e1
      unfold Dof Auxiliary560.D at e4 e2 ⊢
      change _ = (∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit u φ C *
          (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω ∂μ) +
        (∫ ω, Auxiliary560.obs F w (fun C => Auxiliary560.hit v ψ C * (mOf L β F u φ - mOf L β (F ∪ C) u φ)) ω ∂μ) -
        (∫ ω, Auxiliary560.obs F w (fun C => (mOf L β F u φ - mOf L β (F ∪ C) u φ) *
            (mOf L β F v ψ - mOf L β (F ∪ C) v ψ)) ω ∂μ)
      linarith
end Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Exposure
end Z6

end
