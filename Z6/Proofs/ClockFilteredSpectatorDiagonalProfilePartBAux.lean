module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding

import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import all Z6.Proofs.ClockOrderedContactSwitching
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.ClockGeometricFiniteCut
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Evolution.MarkedAttachmentMeansAux
import all Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux

/-! # Switching with a fixed exterior cluster -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate
namespace Z6

namespace Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartB
open Set Auxiliary107 TreeWitnesses
open Auxiliary574 (Shape tupleEvent rootFactor)
open Auxiliary752 (Lab closed opened cut chain_iff rate mid total mid_meas switch_one count PathT fits
  inside EL edges labels path_edges first second tuple_eq graph coeff)
noncomputable section
variable {L d : ℕ} {β : ℝ≥0}

-- Specialize the switching argument of StoppedSpatialClockSourceFiniteCutCurvatureAux
-- to a single exterior component. Both labels are retained on that component.
private def outside {n : ℕ} (X : Fin n → Site) (A : Shape) : Set Config :=
  {ω | (A : Set Site) ∈ clusters ω ∧ (∀ i, X i ∉ A)}
private theorem out_meas {n : ℕ} (X : Fin n → Site) (A : Shape) : MeasurableSet (outside X A) :=
  (Auxiliary574.clusterEvent_meas _).inter (MeasurableSet.const _)
private abbrev extEvt (u : Site) (A : Shape) := outside (fun _ : Fin 1 => u) A

private theorem out_eq {u v : Site} {ω : Config} {p : Lab d} (h : ω ∈ opened u v p) (A : Shape) :
    cut p ω ∈ outside (chainRoot u p.2) A ↔ ω ∈ extEvt u A := by
  have ht := chain_iff.mp h.2
  let X := chainRoot u p.2
  let η := cut p ω
  have step (C : Shape) : (C : Set Site) ∈ clusters η ∧ (∀ i, X i ∉ C) ↔
      (C : Set Site) ∈ clusters ω ∧ (∀ _i : Fin 1, u ∉ C) := by
    have hag (he : (C : Set Site) ∈ clusters η ∨ (C : Set Site) ∈ clusters ω)
        (hc : ∀ i, X i ∉ C) (e : Bond) (hm : ∃ a ∈ C, a ∈ e.val) : η e = ω e := by
      apply ite_eq_right
      intro he'
      obtain ⟨i,rfl⟩ := mem_contacts.mp he'
      obtain ⟨a,ha,hmem⟩ := hm
      rw [contact_val (ht.ne i),Sym2.mem_iff] at hmem
      rcases hmem with rfl|rfl
      · apply hc i.castSucc
        have hm' := (mem_cluster_comm _ _ _).mp (ht.source_mem i)
        rcases he with hC|hC
        · rwa [Auxiliary652.cluster_at hC ha] at hm'
        have hl : η ≤ ω := fun r => by simp only [η,cut,setBonds]; split <;> simp
        rw [← Finset.mem_coe,← Auxiliary652.cluster_at hC ha]
        exact cluster_mono hl _ hm'
      exact hc i.succ ha
    constructor
    · rintro ⟨he,hc⟩
      obtain ⟨x,hx⟩ := he
      exact ⟨⟨x,Auxiliary574.touch_cluster_eq hx (hag (.inl ⟨x,hx⟩) hc)⟩,fun _ => hc 0⟩
    · rintro ⟨he,hu⟩
      have hc (i) : X i ∉ C := by
        intro hi
        apply hu 0
        have hm := ht.prefix (ω := ω) (fun r => by simp only [setBonds]; split <;> simp)
          i (fun k _ => h.1 _ (mem_contacts.mpr ⟨k,rfl⟩))
        have hs : chainTarget p.1 v i ∈ cluster ω (X i) :=
          cluster_mono (show η ≤ ω from fun r => by simp only [η,cut,setBonds]; split <;> simp) _ (ht.1 i)
        rw [← Finset.mem_coe,← Auxiliary652.cluster_at he hi,← cluster_eq_of_mem hs,cluster_eq_of_mem hm]
        exact mem_cluster_self _ _
      obtain ⟨x,hx⟩ := he
      exact ⟨⟨x,Auxiliary574.touch_cluster_eq hx fun e h => (hag (.inr ⟨x,hx⟩) hc e h).symm⟩,hc⟩
  exact step A
private def kernel (L : ℕ) (d : ℕ) (w : ℕ → ℝ≥0∞) (A : Shape) (u v : Site) (ω : Config) :=
  ∑' p : Lab d, rate L p * (closed u v p).indicator
    ((outside (chainRoot u p.2) A).indicator (fun ξ => w (mid p ξ))) ω
private theorem switched (hL : 1 ≤ L) (hβ : 0 < β) (d : ℕ) (w : ℕ → ℝ≥0∞) (A : Shape) (u v : Site) :
    (∫⁻ ω, kernel L d w A u v ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A then total d w (pivotalDist ω u v) else 0
        ∂percolationMeasure L β := by
  let f (p : Lab d) := (outside (chainRoot u p.2) A).indicator (fun ξ => w (mid p ξ))
  have hm (p) : Measurable (f p) := (mid_meas p w).indicator (out_meas _ A)
  unfold kernel
  rw [lintegral_tsum fun p => (((hm p).indicator (measurable_chainEvent _ _ _ _ _)).const_mul
    (rate L p)).aemeasurable]
  simp_rw [switch_one hL hβ _ u v _ (hm _),ENNReal.tsum_mul_left]
  have hm' (p : Lab d) : Measurable ((opened u v p).indicator (fun ξ => f p (cut p ξ))) :=
    ((hm p).comp (Auxiliary678.meas_set _ false)).indicator (measurable_openChainEvent _ _ _ _ _)
  rw [← lintegral_tsum (fun p => (hm' p).aemeasurable)]
  refine congrArg (_ * ·) (lintegral_congr fun ω => ?_)
  split
  next h =>
    rw [← count h.1]
    refine tsum_congr fun p => ?_
    by_cases hp : ω ∈ opened u v p
    · simp only [indicator_of_mem hp,f,indicator_of_mem ((out_eq hp A).mpr h.2)]
    simp [hp]
  next h =>
    rw [← tsum_zero (α := ℝ≥0∞) (β := Lab d)]
    apply tsum_congr
    intro p
    by_cases hp : ω ∈ opened u v p
    · rw [indicator_of_mem hp]
      exact indicator_of_notMem (fun he => h ⟨((chain_iff.mp hp.2).pivotal rfl hp.1).1,
        (out_eq hp A).mp he⟩) _
    exact indicator_of_notMem hp _

private abbrev pack (A : Shape) (X : PathT d) : Fin (d+2) → Shape := Fin.cons A X
private theorem split_event (A : Shape) (X : PathT d) (ω : Config) :
    ω ∈ tupleEvent (pack A X) ↔ ω ∈ tupleEvent X ∧
      (A : Set Site) ∈ clusters ω ∧ A ∉ range X := by
  rw [pack,Auxiliary574.tupleEvent_cons]
  rfl
private theorem tuple_iff (A : Shape) (u v : Site) (ω : Config) (X : PathT d) (p : Lab d) :
    ω ∈ tupleEvent (pack A X) ∧ fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d) ↔
    ω ∈ closed u v p ∧ ω ∈ outside (chainRoot u p.2) A ∧
      ∀ i, (X i : Set Site) = cluster ω (chainRoot u p.2 i) := by
  rw [split_event,chain_iff]
  have ext (he : ∀ i, (X i : Set Site) = cluster ω (chainRoot u p.2 i)) (C : Shape)
      (hc : (C : Set Site) ∈ clusters ω) : C ∉ range X ↔ ∀ i, chainRoot u p.2 i ∉ C := by
    simp only [mem_range,not_exists]
    exact forall_congr' fun i => not_congr ⟨fun h => by rw [← h,← Finset.mem_coe,he]; exact mem_cluster_self _ _,
      fun h => Finset.coe_injective ((he i).trans (Auxiliary652.cluster_at hc h))⟩
  constructor
  · rintro ⟨⟨h,ha,na⟩,hf,hu,hv⟩
    have he (i) : (X i : Set Site) = cluster ω (chainRoot u p.2 i) := by
      refine (Auxiliary652.cluster_at (h.1 i) ?_).symm
      cases i using Fin.cases with
      | zero => exact hu
      | succ i => exact (hf i).2
    refine ⟨⟨fun i => ?_,fun i j e => h.2 (Finset.coe_injective ((he i).trans (e.trans (he j).symm)))⟩,
      ⟨ha,(ext he A ha).mp na⟩,he⟩
    rw [← he]; cases i using Fin.lastCases with
    | last => simpa [chainTarget] using hv
    | cast i => simpa [chainTarget] using (hf i).1
  · rintro ⟨h,⟨ha,na⟩,he⟩
    have hm (i) : chainRoot u p.2 i ∈ X i := by rw [← Finset.mem_coe,he]; exact mem_cluster_self _ _
    refine ⟨⟨⟨fun i => ⟨_,(he i).symm⟩,fun i j e => h.2 ((he i).symm.trans (by rw [e,he]))⟩,
      ha,(ext he A ha).mpr na⟩,fun i => ⟨?_,hm i.succ⟩,hm 0,?_⟩
    · rw [← Finset.mem_coe,he]; exact h.source_mem i
    rw [← Finset.mem_coe,he]; simpa [chainTarget] using h.1 (Fin.last d)

private theorem row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) (w : ℕ → ℝ≥0∞) (A : Shape) (u v : Site) :
    (∑' X : PathT d, if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A X)).indicator (inside L w X) ω ∂percolationMeasure L β) else 0) =
    ∫⁻ ω, kernel L d w A u v ω ∂percolationMeasure L β := by
  let R (X : PathT d) (ω : Config) (p : Lab d) :=
    if ω ∈ tupleEvent (pack A X) ∧ fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      rate L p * w (mid p ω) else 0
  have he (X : PathT d) : (if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A X)).indicator (inside L w X) ω ∂percolationMeasure L β) else 0) =
      ∫⁻ ω, ∑' p, R X ω p ∂percolationMeasure L β := by
    split
    next h =>
      refine lintegral_congr fun ω => ?_
      by_cases ht : ω ∈ tupleEvent (pack A X)
      · rw [indicator_of_mem ht]
        exact tsum_congr fun p => by simp [R,ht,h.1,h.2,ite_mul]
      simp [R,ht]
    next h => simp only [R,h, and_false,ite_false,tsum_zero,lintegral_zero]
  have hr (X : PathT d) : Measurable fun ω => ∑' p, R X ω p := by
    refine Measurable.tsum fun p => ?_
    by_cases h : fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d)
    · simp only [R,h,and_true]; exact ((mid_meas p w).const_mul _).indicator (Auxiliary574.tupleEvent_meas _)
    simp only [R,h,and_false,ite_false]; exact measurable_const
  simp_rw [he]
  rw [← lintegral_tsum (fun X => (hr X).aemeasurable)]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hw => ?_)
  dsimp only [kernel]
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  let X (i) := (hw (chainRoot u p.2 i)).toFinset
  have eq (i) : (X i : Set Site) = cluster ω (chainRoot u p.2 i) := Set.Finite.coe_toFinset _
  rw [tsum_eq_single X]
  · simp only [R,tuple_iff,eq,implies_true,ite_true,indicator_apply,ite_and,mul_ite,mul_zero]
  intro Y hY
  exact ite_eq_right fun h => hY (funext fun i => Finset.coe_injective
    (((tuple_iff A u v ω Y p).mp h).2.2 i |>.trans (eq i).symm))

private theorem tri_row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : ℕ → ℝ≥0∞) (A : Shape) (u v : Site) :
    (∑' F : Shape, if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A]).indicator (fun η => w (pivotalDist η u v)) ω ∂percolationMeasure L β)
      else 0) = ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A then w (pivotalDist ω u v) else 0
        ∂percolationMeasure L β := by
  let E (F : Shape) := tupleEvent ![F,A] ∩ { _ω : Config | u ∈ F ∧ v ∈ F}
  let f (ω : Config) := w (pivotalDist ω u v)
  have he (F) : (if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A]).indicator f ω ∂percolationMeasure L β) else 0) =
      ∫⁻ ω, (E F).indicator f ω ∂percolationMeasure L β := by
    split <;> rename_i h <;> simp [E,h]
  have hm (F) : Measurable ((E F).indicator f) :=
    ((measurable_of_countable w).comp (pivotalDist_measurable u v)).indicator
      ((Auxiliary574.tupleEvent_meas _).inter (MeasurableSet.const _))
  simp_rw [show (fun η => w (pivotalDist η u v)) = f from rfl,he]
  rw [← lintegral_tsum fun F => (hm F).aemeasurable]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hw => ?_)
  let F := (hw u).toFinset
  have eq : (F : Set Site) = cluster ω u := Set.Finite.coe_toFinset _
  have hh {G} (h : ω ∈ E G) : G = F := Finset.coe_injective
    ((Auxiliary652.cluster_at (h.1.1 0) h.2.1).symm.trans eq.symm)
  dsimp only
  rw [tsum_eq_single F (fun G h => indicator_of_notMem (fun he => h (hh he)) _)]
  rw [indicator_apply]
  have hu : u ∈ F := by rw [← Finset.mem_coe,eq]; exact mem_cluster_self _ _
  have iff (C : Shape) (hc : (C : Set Site) ∈ clusters ω) : u ∉ C ↔ C ≠ F :=
    not_congr ⟨fun h => Finset.coe_injective ((Auxiliary652.cluster_at hc h).symm.trans eq.symm),fun h => h.symm ▸ hu⟩
  refine if_congr ⟨fun h => ?_,fun h => ?_⟩ rfl rfl
  · exact ⟨eq ▸ Finset.mem_coe.mpr h.2.2,h.1.1 1,fun _ => (iff A (h.1.1 1)).mpr
      (fun e => (by decide : (1 : Fin 2) ≠ 0) (h.1.2 e))⟩
  · obtain ⟨hv,ha,na⟩ := h
    have haf := (iff A ha).mp (na 0)
    refine ⟨⟨?_,?_⟩,hu,Finset.mem_coe.mp (eq.symm ▸ hv)⟩
    · intro i; fin_cases i
      · exact ⟨u,eq.symm⟩
      exact ha
    intro i j; fin_cases i <;> fin_cases j <;> simp [haf,haf.symm]

private abbrev Out (U : Shape) := {x : Site // x ∉ U}
private def atom (U A : Shape) := {ω : Config | (A : Set Site) ∈ clustersOff U ω}
private def weight (L : ℕ) (A : Shape) (b c : Site) :=
  ENNReal.ofReal (attachWeight L A b * attachWeight L A c)
private def exterior (L : ℕ) (β : ℝ≥0) (f : Shape → ℝ≥0∞) (U : Shape) (b c : Site) :=
  ∑' x : Out U, ∑' y : Out U,
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x}, finLift f (clusterOff U ω x) ∂percolationMeasure L β)

private lemma off (U : Shape) (x y : Out U) (f : Shape → ℝ≥0∞) :
    (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x}, finLift f (clusterOff U ω x) ∂percolationMeasure L β) =
    ∑' A : Shape, (if x.val ∈ A ∧ y.val ∈ A then f A else 0) * percolationMeasure L β (atom U A) := by
  have hm A : MeasurableSet (atom U A) := Auxiliary45.measurableSet_mem_clustersOff _ _
  rw [← lintegral_indicator (Auxiliary257.measurableSet_mem_clusterOff U x y)]
  simp_rw [← lintegral_indicator_const (hm _)]
  rw [← lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  have eq {A : Shape} (ha : ω ∈ atom U A) (hx : x.val ∈ A) : clusterOff U ω x = (A : Set Site) := by
    obtain ⟨a,_,h⟩ := ha
    exact (Auxiliary257.clusterOff_of_notMem x.2).trans (Auxiliary652.cluster_at ⟨a,h.symm⟩ hx)
  have z (A : Shape) (h : clusterOff U ω x ≠ (A : Set Site)) :
      (atom U A).indicator (fun _ => if x.val ∈ A ∧ y.val ∈ A then f A else 0) ω = 0 := by
    by_cases ha : ω ∈ atom U A
    · simp [ha, show x.val ∉ A from fun hx => h (eq ha hx)]
    simp [ha]
  by_cases hf : (clusterOff U ω x).Finite
  · let A := hf.toFinset
    have e : clusterOff U ω x = (A : Set Site) := (Set.Finite.coe_toFinset _).symm
    have hx : x.val ∈ A := Finset.mem_coe.mp (e ▸ (show x.val ∈ clusterOff U ω x from
      ⟨x.2,mem_cluster_self _ _⟩))
    have ha : ω ∈ atom U A := ⟨x,x.2,e.symm.trans (Auxiliary257.clusterOff_of_notMem x.2)⟩
    rw [tsum_eq_single A (fun B h => z B fun e' => h (Finset.coe_injective (e'.symm.trans e)))]
    simp [indicator_apply,ha,e,hx,finLift_coe]
  simp_rw [fun A => z A (fun h => hf (h.symm ▸ A.finite_toSet))]
  simp [indicator_apply,finLift,hf]

private lemma exterior_eq (f : Shape → ℝ≥0∞) (U : Shape) (b c : Site) :
    exterior L β f U b c = ∑' A, percolationMeasure L β (atom U A) * (weight L A b c * f A) := by
  simp only [exterior,off,← ENNReal.tsum_mul_left]
  simp_rw [tsum_comm (ι := Out U) (ι' := Shape)]
  refine tsum_congr fun A => ?_
  by_cases h : (atom U A).Nonempty
  case neg => simp [Set.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨ω,z,hz,he⟩ := h
  let r (b x : Site) := if x ∈ A then ENNReal.ofReal (interaction L (x-b)) else 0
  have hr (u) : (∑' x : Out U, r u x) = ENNReal.ofReal (attachWeight L A u) := by
    refine (tsum_subtype_eq_of_support_subset (s := {x : Site | x ∉ U}) (f := r u) ?_).trans ?_
    · intro x hx
      apply Auxiliary257.notMem_of_mem_cluster_closeAt hz (ω := ω)
      rw [← he]; by_contra hn; exact hx (by simp [r,show x ∉ A from hn])
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [r,hx]),attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
    exact Finset.sum_congr rfl fun x hx => by unfold r; rw [ite_eq_left hx,← Bridge.interaction_neg L (x-u),neg_sub]
  have hn : 0 ≤ attachWeight L A b := Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  rw [weight,ENNReal.ofReal_mul hn,← hr,← hr]
  simp only [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
  by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A <;> simp [r,hx,hy]
  ac_rfl

private def tri (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Shape → ℝ≥0∞) (D : Fin 2 → Shape) :=
  ∑ b ∈ D 0, ∑ c ∈ D 0, (∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω
    ∂percolationMeasure L β) * (weight L (D 1) b c * f (D 1))
private theorem reroot (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞)
    (f : Shape → ℝ≥0∞) (hf : ∀ A (z : Site), f (A.image (· + z)) = f A) :
    (∑' D, tri L β w f D * rootFactor 0 (D 0)) = ∑' D, tri L β w f D * rootFactor 0 (D 1) := by
  let t (x y : Site) := ∑' D, tri L β w f D * rootFactor x (D 0) * rootFactor y (D 1)
  have hs (z : Site) (D : Fin 2 → Shape) : tri L β w f (Auxiliary155.shiftTuple z D) = tri L β w f D := by
    have hh (b c : Site) : (∫⁻ ω, (tupleEvent (Auxiliary155.shiftTuple z D)).indicator
        (fun η => w (pivotalDist η (b+z) (c+z))) ω ∂percolationMeasure L β) =
        ∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω ∂percolationMeasure L β := by
      rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
        (shiftConfig z).measurableEmbedding]
      refine lintegral_congr fun ω => ?_
      simp only [indicator_apply,Auxiliary678.pivotal_shift]
      rw [tuple_eq,tuple_eq]; exact if_congr (Auxiliary155.mem_tupleEvent_shift ω z D) rfl rfl
    unfold tri
    rw [Auxiliary155.shiftTuple_apply,Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hh]
    simp only [weight,Auxiliary155.shiftTuple_apply,hf,attachWeight,
      Finset.sum_image (add_left_injective z).injOn,add_sub_add_right_eq_sub]
  have ht (x y z : Site) : t (x+z) (y+z) = t x y := by
    unfold t; rw [← (Auxiliary155.shiftTuple z).tsum_eq]
    exact tsum_congr fun D => by
      rw [hs]; simp only [Auxiliary155.shiftTuple_apply,rootFactor,indicator_apply,Finset.mem_coe,
        Finset.card_image_of_injective _ (add_left_injective z)]
      simp
  have one (D : Fin 2 → Shape) (i : Fin 2) :
      tri L β w f D * (∑' x, rootFactor x (D i)) = tri L β w f D := by
    by_cases h : (tupleEvent D).Nonempty
    · obtain ⟨ω,hω⟩ := h
      obtain ⟨x,hx⟩ := hω.1 i
      rw [Auxiliary574.tsum_rootFactor _ ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩,mul_one]
    simp [tri,Set.not_nonempty_iff_eq_empty.mp h]
  have ho : (∑' y, t 0 y) = ∑' D, tri L β w f D * rootFactor 0 (D 0) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_left,mul_right_comm,one]
  have hi : (∑' x, t x 0) = ∑' D, tri L β w f D * rootFactor 0 (D 1) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,one]
  rw [← ho,← hi,← (Equiv.neg Site).tsum_eq (fun x => t x 0)]
  exact tsum_congr fun y => by simpa using (ht 0 y (-y)).symm

private lemma pairs (g : (Fin 2 → Shape) → ℝ≥0∞) :
    ∑' D, g D = ∑' F, ∑' A, g ![F,A] := by
  let e : Shape × Shape ≃ (Fin 2 → Shape) :=
    ⟨fun x => ![x.1,x.2],fun D => (D 0,D 1),fun x => rfl,
      fun D => by funext i; fin_cases i <;> rfl⟩
  rw [← e.tsum_eq,tsum_prod']; rfl

private lemma separate (L : ℕ) (β : ℝ≥0) (F A : Shape) (b c : Site)
    (hb : b ∈ F) (w : ℕ → ℝ≥0∞) :
    (∫⁻ ω, (tupleEvent ![F,A]).indicator (fun η => w (pivotalDist η b c)) ω ∂percolationMeasure L β) *
      rootFactor 0 F = Auxiliary682.mass L β F b c w * percolationMeasure L β (atom F A) := by
  have h : MeasurableSet (atom F A) := Auxiliary45.measurableSet_mem_clustersOff _ _
  rw [Auxiliary682.mass,← one_mul (percolationMeasure L β (atom F A)),← lintegral_indicator_const h,
    ← Auxiliary538.lintegral_mul_separated L β F (Auxiliary682.seed_meas F b c w)
      (measurable_const.indicator h) (Auxiliary682.seed_open F b c hb w)
      (fun ω => by simp only [indicator_apply,atom,mem_ofPred_eq,Auxiliary45.clustersOff_closeAt]),
    ← lintegral_mul_const _ ((show Measurable (fun ω => w (pivotalDist ω b c)) from (measurable_of_countable w).comp (pivotalDist_measurable b c)).indicator
      (Auxiliary574.tupleEvent_meas _))]
  refine lintegral_congr fun ω => ?_
  have hv : ω ∈ tupleEvent ![F,A] ∧ (0 : Site) ∈ F ↔ cluster ω 0 = (F : Set Site) ∧ ω ∈ atom F A := by
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      have he := Auxiliary652.cluster_at (h₁ 0) h₃
      refine ⟨he,?_⟩
      rw [atom,mem_ofPred_eq,Auxiliary45.clustersOff_eq_of_root_cluster_eq ω F he]
      exact ⟨h₁ 1, fun e => (by decide : (1 : Fin 2) ≠ 0) (h₂ (Finset.coe_injective e))⟩
    rintro ⟨he,ha⟩
    simp only [atom,mem_ofPred_eq,Auxiliary45.clustersOff_eq_of_root_cluster_eq ω F he,Ne,Finset.coe_inj] at ha
    refine ⟨⟨?_,?_⟩, Finset.mem_coe.mp (he ▸ mem_cluster_self ω 0)⟩
    · intro i; fin_cases i
      · exact ⟨0,he⟩
      exact ha.1
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha.2,Ne.symm ha.2]
  simp only [rootFactor,indicator_apply,Finset.mem_coe,Auxiliary682.seed]
  split_ifs <;> first | solve | simp; done | ac_rfl | tauto

private abbrev law (L : ℕ) (β : ℝ≥0) (f : Shape → ℝ≥0∞) :=
  F18.seedClockSum L β fun U _ b c N =>
    (exterior L β f U b c * ENNReal.ofReal (cycleUnitU L β 2)⁻¹) • Measure.dirac N

private lemma source (w : ℕ → ℝ≥0∞) (f : Shape → ℝ≥0∞)
    (hf : ∀ A (z : Site), f (A.image (· + z)) = f A) :
    (∫⁻ N, w N ∂law L β f) =
      (∑' D, tri L β w f D * rootFactor 0 (D 1)) * ENNReal.ofReal (cycleUnitU L β 2)⁻¹ := by
  rw [← reroot L β w f hf,pairs]
  simp only [law,F18.seedClockSum,lintegral_sum_measure,lintegral_finsetSum_measure,
    lintegral_smul_measure,lintegral_dirac,smul_eq_mul,← ENNReal.tsum_mul_right]
  refine tsum_congr fun F => ?_
  simp only [tri,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.sum_mul]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_right_comm _ (weight L _ b c * f _) (rootFactor 0 F),separate L β F _ b c hb w]
  simp only [mul_assoc,ENNReal.tsum_mul_left]
  rw [Auxiliary682.mass_eq,exterior_eq]
  simp only [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [tsum_comm]
  refine tsum_congr fun _ => tsum_congr fun _ => ?_
  ac_rfl

private def links (L : ℕ) (A : Shape) (X : PathT d) :=
  ∑ u ∈ X 0, ∑ v ∈ X (Fin.last d), weight L A u v
private def raw (L : ℕ) (β : ℝ≥0) (d : ℕ) (w : ℕ → ℝ≥0∞) (f : Shape → ℝ≥0∞) :=
  ∑' A, ∑' X : PathT d, (∫⁻ ω, (tupleEvent (pack A X)).indicator
    (inside L w X) ω ∂percolationMeasure L β) * links L A X * f A * rootFactor 0 A

private theorem raw_src (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℕ) (w : ℕ → ℝ≥0∞) (f : Shape → ℝ≥0∞) :
    raw L β d w f = ENNReal.ofReal (switchingFactor L β ^ d) *
      ∑' D, tri L β (total d w) f D * rootFactor 0 (D 1) := by
  rw [pairs,tsum_comm (ι := Shape)]
  simp only [raw,← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  simp only [tri,Matrix.cons_val_zero,Matrix.cons_val_one,links,Finset.mul_sum,Finset.sum_mul]
  have pair (F G : Shape) (g : Site → Site → ℝ≥0∞) :
      ∑ u ∈ F, ∑ v ∈ G, g u v = ∑' u, ∑' v, if u ∈ F ∧ v ∈ G then g u v else 0 := by
    rw [tsum_eq_sum (s := F) (fun u hu => by simp [hu])]
    exact Finset.sum_congr rfl fun u hu => by rw [tsum_eq_sum (s := G) (fun v hv => by simp [hv])]; simp [hu]
  simp_rw [pair]
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun u => ?_
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun v => ?_
  have eq := (row hβ d w A u v).trans (switched hL hb d w A u v)
  rw [← tri_row hβ] at eq
  have iteM (p : Prop) [Decidable p] (a b : ℝ≥0∞) : (if p then a*b else 0) = (if p then a else 0)*b := by split <;> simp
  simp only [mul_comm (ENNReal.ofReal (switchingFactor L β ^ d))]
  simp only [iteM,ENNReal.tsum_mul_right]
  rw [eq]; ac_rfl

end
end Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartB

end Z6
