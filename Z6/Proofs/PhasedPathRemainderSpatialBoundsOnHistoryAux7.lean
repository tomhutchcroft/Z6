module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import Z6.Proofs.PathSwitchingCollapseIdentity
import Z6.Assembly.SwitchingLemma
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.PathChordAndDomainSpatialMomentBoundsAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux

public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux8
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne
import all Z6.Proofs.DeficitPathExteriorRootPivotalTail
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5

/-!
# Fourier forms for the exterior terms

The clusters in the exterior integrals are enumerated with their labels fixed. Each displacement
carries a nonnegative coefficient.
-/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
noncomputable section

private abbrev Site := Fin 6 → ℤ
private abbrev Ω := Bond → Bool
private abbrev Shape := Finset Site

private theorem aux36_sum_finite_clusters {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (s : Set (Set Site)) (g : Set Site → E) (hg : ∀ C, ¬ C.Finite → g C = 0) :
    (∑' C : s, g C.val) = ∑' C : Shape, s.indicator g (C : Set Site) := by
  let e := Equiv.ofInjective (fun C : Shape => (C : Set Site)) Finset.coe_injective
  rw [tsum_subtype s g]
  refine ((tsum_subtype_eq_of_support_subset (s := Set.range (fun C : Shape => (C : Set Site)))
    (f := s.indicator g) ?_).symm.trans (e.tsum_eq _).symm)
  intro C hC
  by_contra hn
  have hfin : ¬ C.Finite := fun h => hn h.exists_finset_coe
  exact hC (by simp [indicator_apply, hg C hfin])

private theorem aux36_lift_cases {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (s : Set Site) (g : Shape → E) :
    finLift g s = ∑' C : Shape, if (C : Set Site) = s then g C else 0 := by
  by_cases h : s.Finite
  · obtain ⟨C, rfl⟩ := h.exists_finset_coe
    rw [finLift_coe, tsum_eq_single C (fun D hd => by simp [hd])]
    simp
  · rw [finLift, dite_eq_right h]
    symm
    refine (tsum_congr (g := fun _ => 0) fun C => ?_).trans tsum_zero
    have hn : (C : Set Site) ≠ s := fun e => h (e ▸ C.finite_toSet)
    simp only [ite_eq_right hn]

private def aux36_Form.off_sum {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (L : ℕ) (A : Shape)
    (members : Ω → Set (Set Site))
    (hm : ∀ C : Shape, MeasurableSet {ω | (C : Set Site) ∈ members ω})
    (g : Shape → Space → ℂ) (b : Shape → ℝ≥0∞)
    (hg : ∀ C, aux36_Form m ξ (fun _ : Unit => g C) (fun _ => b C)) :
    aux36_Form m ξ (fun ω : Ω => fun k =>
      ∑' C : members ω,
        ((mergeRate L A C.val).toReal : ℂ) * finLift (fun B => g B k) C.val)
      (fun ω =>
        ∑' C : members ω, mergeRate L A C.val * finLift b C.val) := by
  let s (C : Shape) : Set Ω := {ω | (C : Set Site) ∈ members ω}
  have hs (C : Shape) : MeasurableSet (s C) :=
    hm C
  let test (C : Shape) := (((hg C).of_const (Ω := Ω)).cast_mul
    (d := fun _ => mergeRate L A C) measurable_const).indicator (hs C)
  have he (ω : Ω) (k : Space) :
      (∑' C : members ω,
        ((mergeRate L A C.val).toReal : ℂ) * finLift (fun B => g B k) C.val) =
      ∑' C : Shape, (s C).indicator (fun _ => ((mergeRate L A C).toReal : ℂ) * g C k) ω := by
    refine (aux36_sum_finite_clusters (members ω)
      (fun C => ((mergeRate L A C).toReal : ℂ) * finLift (fun B => g B k) C)
      (fun C hC => by simp [finLift, hC])).trans ?_
    refine tsum_congr fun C => ?_
    by_cases h : (C : Set Site) ∈ members ω <;> simp [s, h, finLift_coe]
  have hbudget (ω : Ω) :
      (∑' C : members ω, mergeRate L A C.val * finLift b C.val) =
      ∑' C : Shape, (s C).indicator (fun _ => mergeRate L A C * b C) ω := by
    refine (aux36_sum_finite_clusters (members ω)
      (fun C => mergeRate L A C * finLift b C) (fun C hC => by simp [finLift, hC])).trans ?_
    refine tsum_congr fun C => ?_
    by_cases h : (C : Set Site) ∈ members ω <;> simp [s, h, finLift_coe]
  simpa only [he, hbudget] using aux36_Form.tsum hξ test

private theorem aux36_off_sum_meas {L : ℕ} (A : Shape) (members : Ω → Set (Set Site))
    (hm : ∀ C : Shape, MeasurableSet {ω | (C : Set Site) ∈ members ω}) (b : Shape → ℝ≥0∞) :
    Measurable fun ω : Ω =>
      ∑' C : members ω, mergeRate L A C.val * finLift b C.val := by
  let s (C : Shape) : Set Ω := {ω | (C : Set Site) ∈ members ω}
  have hs (C : Shape) : MeasurableSet (s C) :=
    hm C
  have hbudget (ω : Ω) :
      (∑' C : members ω, mergeRate L A C.val * finLift b C.val) =
      ∑' C : Shape, (s C).indicator (fun _ => mergeRate L A C * b C) ω := by
    refine (aux36_sum_finite_clusters (members ω)
      (fun C => mergeRate L A C * finLift b C) (fun C hC => by simp [finLift, hC])).trans ?_
    refine tsum_congr fun C => ?_
    by_cases h : (C : Set Site) ∈ members ω <;> simp [s, h, finLift_coe]
  simp_rw [hbudget]
  exact Measurable.tsum fun C => measurable_const.indicator (hs C)

private def aux36_Form.lift_cluster {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (F : Shape) (x : Site)
    (g : Shape → Ω → Space → ℂ) (b : Shape → Ω → ℝ≥0∞)
    (hg : ∀ C, aux36_Form m ξ (g C) (b C)) :
    aux36_Form m ξ (fun ω => fun k => finLift (fun C => g C ω k) (clusterOff F ω x))
      (fun ω => finLift (fun C => b C ω) (clusterOff F ω x)) := by
  let s (C : Shape) : Set Ω := {ω | (C : Set Site) = clusterOff F ω x}
  have hs (C : Shape) : MeasurableSet (s C) := by
    change MeasurableSet {ω | (C : Set Site) = clusterOff F ω x}
    simp only [eq_comm]
    exact (Auxiliary47.measurable_clusterOff' F x) (measurableSet_singleton (C : Set Site))
  have he (ω : Ω) (k : Space) :
      finLift (fun C => g C ω k) (clusterOff F ω x) = ∑' C : Shape, (s C).indicator (g C · k) ω :=
    aux36_lift_cases _ _
  have hb (ω : Ω) :
      finLift (fun C => b C ω) (clusterOff F ω x) = ∑' C : Shape, (s C).indicator (b C) ω :=
    aux36_lift_cases _ _
  simpa only [he, hb] using aux36_Form.tsum hξ (fun C => (hg C).indicator (hs C))

private def aux36_domain_form {L m : ℕ} {β : ℝ≥0} {ξ : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < ξ) (F : Shape) (u v : Site) :
    aux36_Form m ξ (fun _ : Unit => fun k =>
      ∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C.val).toReal : ℂ) * finLift (fun B =>
        ∑' z, ∑' y, F16.latticePhase k (y - z) *
          ((vertexDeficit L β F u z v y - vertexDeficit L β (F ∪ B) u z v y : ℝ) : ℂ)) C.val
          ∂percolationMeasure L β) (fun _ => aux36_domain_cost L β m ξ F u v) := by
  let g (B : Shape) (k : Space) := ∑' z, ∑' y, F16.latticePhase k (y - z) *
    (Auxiliary582.diff L β F B u z v y : ℂ)
  let b (B : Shape) := ∑' z, ∑' y, aux36_weight m ξ (y - z) * ENNReal.ofReal (Auxiliary582.diff L β F B u z v y)
  have h (B : Shape) : aux36_Form m ξ (fun _ : Unit => g B) (fun _ => b B) := by
    unfold g b
    apply aux36_Form.tsum hξ
    intro z
    apply aux36_Form.tsum hξ
    intro y
    simpa only [mul_comm (aux36_weight m ξ _)] using
      aux36_coeff (Ω := Unit) (fun _ => Auxiliary582.diff L β F B u z v y)
        (fun _ => Auxiliary582.diff_nn hb F B u z v y) measurable_const (y - z)
  have hm (C : Shape) : MeasurableSet {ω | (C : Set Site) ∈ clustersOff F ω} :=
    Auxiliary45.measurableSet_mem_clustersOff F C
  have hsum := (aux36_Form.off_sum hξ L F (clustersOff F) hm g b h).integral hξ
    (aux36_off_sum_meas F (clustersOff F) hm b) (μ := percolationMeasure L β)
  simpa only [g, b, Auxiliary582.diff, Auxiliary582.loss, aux36_domain_cost, Auxiliary1300.row] using hsum

private theorem aux36_other_clusters_meas (F A C : Shape) :
    MeasurableSet {ω | (C : Set Site) ∈ clustersOff F ω ∧ (C : Set Site) ≠ (A : Set Site)} :=
  (Auxiliary45.measurableSet_mem_clustersOff F C).inter (MeasurableSet.const _)

private def aux36_attach_delta (L : ℕ) (β : ℝ≥0) (F B : Shape) (v y : Site) : ℝ :=
  (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ B) v y).toReal

private theorem aux36_attach_delta_nonneg (L : ℕ) (β : ℝ≥0) (F B : Shape) (v y : Site) :
    0 ≤ aux36_attach_delta L β F B v y :=
  sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary730.twoPointOff_ne_top L β F v y)
    (Auxiliary558.twoPointOff_union_le L β F B v y))

private def aux36_attach_inner (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ) (F A B : Shape) (v : Site) :=
  ∑ q ∈ B, ∑' y, aux36_weight m ξ (y - q) * ENNReal.ofReal (aux36_attach_delta L β F A v y)

private def aux36_attach_raw (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ) (F : Shape) (u v : Site) (ω : Ω) :=
  finLift (fun A =>
    ∑' C : {C : Set Site // C ∈ clustersOff F ω ∧ C ≠ (A : Set Site)},
      mergeRate L A C.val * finLift (fun B => aux36_attach_inner L β m ξ F A B v) C.val)
    (clusterOff F ω u)

private def aux36_attach_cost (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ) (F : Shape) (u v : Site) :=
  ∫⁻ ω, aux36_attach_raw L β m ξ F u v ω ∂percolationMeasure L β

private theorem aux36_attach_raw_meas (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ) (F : Shape) (u v : Site) :
    Measurable fun ω => aux36_attach_raw L β m ξ F u v ω := by
  let s (A : Shape) := {ω : Ω | (A : Set Site) = clusterOff F ω u}
  have hs (A : Shape) : MeasurableSet (s A) := by
    change MeasurableSet {ω | (A : Set Site) = clusterOff F ω u}
    simp only [eq_comm]
    exact (Auxiliary47.measurable_clusterOff' F u) (measurableSet_singleton (A : Set Site))
  let b (A : Shape) (ω : Ω) :=
    ∑' C : {C : Set Site // C ∈ clustersOff F ω ∧ C ≠ (A : Set Site)},
      mergeRate L A C.val * finLift (fun B => aux36_attach_inner L β m ξ F A B v) C.val
  have he (ω : Ω) : aux36_attach_raw L β m ξ F u v ω = ∑' A : Shape, (s A).indicator (b A) ω :=
    aux36_lift_cases _ _
  simp_rw [he]
  exact Measurable.tsum fun A => (aux36_off_sum_meas A (fun ω => {C | C ∈ clustersOff F ω ∧ C ≠ (A : Set Site)})
    (aux36_other_clusters_meas F A) (fun B => aux36_attach_inner L β m ξ F A B v)).indicator (hs A)

private def aux36_attach_form {L m : ℕ} {β : ℝ≥0} {ξ : ℝ}
    (hξ : 0 < ξ) (F : Shape) (u v : Auxiliary580.Out F) (rev : Bool) :
    aux36_Form m ξ (fun _ : Unit => fun k =>
      ∫ ω, labelledRootAttachment L β F ω u v
        (fun z => F16.latticePhase k (if rev then -z else z)) ∂percolationMeasure L β)
      (fun _ => aux36_attach_cost L β m ξ F u v) := by
  let g (A B : Shape) (k : Space) := ∑ q ∈ B, ∑' y,
    F16.latticePhase k (if rev then -(y - q) else y - q) * (aux36_attach_delta L β F A v y : ℂ)
  let b (A B : Shape) := aux36_attach_inner L β m ξ F A B v
  have hg (A B : Shape) : aux36_Form m ξ (fun _ : Unit => g A B) (fun _ => b A B) := by
    unfold g b aux36_attach_inner
    apply aux36_Form.finsetSum hξ
    intro q _
    apply aux36_Form.tsum hξ
    intro y
    have e : aux36_weight m ξ (if rev then -(y - q) else y - q) = aux36_weight m ξ (y - q) := by
      cases rev
      · rfl
      · exact aux36_weight_neg _
    simpa only [e, mul_comm (aux36_weight m ξ _)] using
      aux36_coeff (Ω := Unit) (m := m) (ξ := ξ) (fun _ => aux36_attach_delta L β F A v y)
        (fun _ => aux36_attach_delta_nonneg L β F A v y) measurable_const (if rev then -(y - q) else y - q)
  have hG (A : Shape) := aux36_Form.off_sum hξ L A (fun ω => {C | C ∈ clustersOff F ω ∧ C ≠ (A : Set Site)})
    (aux36_other_clusters_meas F A) (g A) (b A) (hg A)
  have h := (aux36_Form.lift_cluster hξ F u _ _ hG).integral hξ
    (aux36_attach_raw_meas L β m ξ F u v) (μ := percolationMeasure L β)
  exact h

private theorem aux36_attach_sink_bound {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (L : ℕ) (β : ℝ≥0) (F A : Shape) (v q : Site) {S : ℝ≥0∞}
    (hS : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ S) :
    (∑' y, aux36_weight m ξ (y - q) * ENNReal.ofReal (aux36_attach_delta L β F A v y)) ≤
      S * aux36_weight m ξ (v - q) := by
  let W := aux36_weight m ξ
  calc
    _ ≤ ∑' y, W (v - q) * (twoPoint L β (y - v) * W (y - v)) := by
      refine tsum_le_tsum fun y => ?_
      have ht : ENNReal.ofReal (aux36_attach_delta L β F A v y) ≤ twoPoint L β (y - v) :=
        (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
          (ENNReal.ofReal_toReal_le.trans (Auxiliary227.twoPointOff_le_twoPoint L β F v y))
      have hd : y - q = (v - q) + (y - v) := by abel
      refine (mul_le_mul' (hd ▸ aux36_weight_add hξ (v - q) (y - v)) ht).trans_eq ?_
      change aux36_weight m ξ (v - q) * aux36_weight m ξ (y - v) * twoPoint L β (y - v) =
        aux36_weight m ξ (v - q) * (twoPoint L β (y - v) * aux36_weight m ξ (y - v))
      rw [mul_assoc, mul_comm (aux36_weight m ξ (y - v))]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, Auxiliary581.tsum_sub_right (fun z => twoPoint L β z * W z) v]
      exact (mul_le_mul' le_rfl hS).trans_eq (mul_comm _ _)

private theorem aux36_attach_pointwise {m : ℕ} {ξ : ℝ}
    (L : ℕ) (β : ℝ≥0) (U : Shape) (ω : Ω) (u v : Auxiliary580.Out U) (hξ : 0 < ξ)
    {S : ℝ≥0∞} (hS : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ S) :
    let W := aux36_weight m ξ
    aux36_attach_raw L β m ξ U u v ω ≤
      S * W (v.val - u.val) * ∑' a : Site, ∑' d : Site, ∑' q : Site,
        (ENNReal.ofReal (interaction L (d - a)) * W (d - a) * W (a - u.val) * W (q - d)) *
        (if a ∈ clusterOff U ω u ∧ q ∈ clusterOff U ω d ∧ d ∉ clusterOff U ω u then 1 else 0) := by
  intro W
  have hW := aux36_weight_add (m := m) hξ
  have hWneg := aux36_weight_neg (m := m) (ξ := ξ)
  classical
  let K := clusterOff U ω u
  by_cases hK : K.Finite
  · obtain ⟨A, hA⟩ := hK.exists_finset_coe
    let J := fun z => ENNReal.ofReal (interaction L z) * W z
    have hmass (C : Set Site) :
        finLift (fun B => aux36_attach_inner L β m ξ U A B v) C ≤
        ∑' q : C, S * W (v.val - q.val) := by
      by_cases hC : C.Finite
      · obtain ⟨B, rfl⟩ := hC.exists_finset_coe
        rw [finLift_coe, show (∑' q : (B : Set Site), S * W (v.val - q.val)) =
          ∑ q ∈ B, S * W (v.val - q) from Finset.tsum_subtype B (fun q : Site => S * W (v.val - q))]
        exact Finset.sum_le_sum fun q _ => aux36_attach_sink_bound hξ L β U A v q hS
      · simp [finLift, hC]
    have hsplit (a d q : Site) : W (v.val - q) ≤
        W (v.val - u.val) * (W (d - a) * W (a - u.val) * W (q - d)) := by
      have he : v.val - q = (v.val - u.val) + (-((d - a) + (a - u.val)) + -(q - d)) := by abel
      rw [he]
      refine (hW _ _).trans (mul_le_mul' le_rfl ?_)
      refine (hW (-((d - a) + (a - u.val))) (-(q - d))).trans ?_
      rw [hWneg, hWneg]
      exact mul_le_mul' (hW _ _) le_rfl
    let body := fun (C : Set Site) (a d : Site) =>
      ∑' q : C, J (d - a) * W (a - u.val) * W (q.val - d)
    let H := fun (a d q : Site) => J (d - a) * W (a - u.val) * W (q - d)
    have hfirst :
        aux36_attach_raw L β m ξ U u v ω ≤
          S * W (v.val - u.val) *
          ∑ a ∈ A, ∑' C : clustersOff U ω,
            if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0 := by
      unfold aux36_attach_raw
      rw [← show (A : Set Site) = clusterOff U ω u from hA, finLift_coe, Finset.mul_sum]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      let idx := {C : Set Site // C ∈ clustersOff U ω ∧ C ≠ (A : Set Site)}
      calc
        _ ≤ ∑' C : idx, ∑ a ∈ A, S * W (v.val - u.val) * ∑' d : C.val, body C.val a d := by
          refine tsum_le_tsum fun C => ?_
          refine (mul_le_mul' le_rfl (hmass C.val)).trans ?_
          unfold mergeRate
          rw [show (∑' a : (A : Set Site), ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a.val))) =
            ∑ a ∈ A, ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a)) from
            Finset.tsum_subtype A (fun a : Site =>
              ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a))), Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← ENNReal.tsum_mul_right]
          simp_rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun d => ?_
          unfold body
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun q => ?_
          have ha := hsplit a d q
          unfold J
          calc
            _ ≤ ENNReal.ofReal (interaction L (d.val - a)) *
                (S * (W (v.val - u.val) *
                  (W (d.val - a) * W (a - u.val) * W (q.val - d.val)))) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl ha)
            _ = _ := by ring
        _ ≤ _ := by
          let f := fun C : clustersOff U ω => ∑ a ∈ A,
            if C.val ≠ (A : Set Site) then
              S * W (v.val - u.val) * ∑' d : C.val, body C.val a d else 0
          let e : idx ↪ clustersOff U ω :=
            ⟨fun C => ⟨C.val, C.property.1⟩, fun _ _ h => Subtype.ext (congrArg (fun C : clustersOff U ω => C.val) h)⟩
          calc
            _ = ∑' C : idx, f (e C) := by
              refine tsum_congr fun C => Finset.sum_congr rfl fun a _ => ?_
              exact (ite_eq_left C.property.2).symm
            _ ≤ ∑' C, f C := tsum_comp_le_tsum_of_injective e.injective f
            _ = _ := by
              unfold f
              refine tsum_congr fun C => Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> simp_all
    refine hfirst.trans (mul_le_mul' le_rfl ?_)
    rw [← Finset.tsum_subtype A (fun a : Site => ∑' C : clustersOff U ω,
      if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0)]
    refine le_trans (b := ∑' a : (A : Set Site), ∑' d : Site, ∑' q : Site,
      H a d q * (if a.val ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0))
      (tsum_le_tsum fun a => ?_) (Auxiliary581.tsum_subtype_le (fun a : Site => ∑' d : Site, ∑' q : Site,
        H a d q * (if a ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0)) (A : Set Site))
    rw [show (∑' C : clustersOff U ω,
        if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0) =
        ∑' C : clustersOff U ω, ∑' d : C.val,
          if C.val ≠ (A : Set Site) then body C.val a d else 0 from by
      refine tsum_congr fun C => ?_
      split_ifs <;> simp_all]
    rw [Auxiliary49.tsum_clustersOff_vertices U ω
      (fun C d => if C ≠ (A : Set Site) then body C a d else 0)]
    refine (tsum_le_tsum fun (d : {d : Site // d ∉ U}) => ?_).trans
      (Auxiliary581.tsum_subtype_le (fun d : Site => ∑' q : Site,
        H a d q * (if a.val ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0)) {d | d ∉ U})
    have ha : a.val ∈ K := hA ▸ a.property
    have hd := clusterOff_of_notMem d.property ω
    have hdK : cluster (closeAt U ω) d = (A : Set Site) ↔ d.val ∈ K := by
      rw [hA, show K = cluster (closeAt U ω) u from clusterOff_of_notMem u.property ω]
      exact ⟨fun h => h ▸ mem_cluster_self _ _, cluster_eq_of_mem⟩
    by_cases hd' : d.val ∈ K
    · simp [hdK.mpr hd', hd']
    · rw [ite_eq_left (mt hdK.mp hd')]
      unfold body H
      simp only [ha, hd', not_false_eq_true, and_true, true_and, hd, mul_ite, mul_one, mul_zero]
      exact (tsum_subtype (cluster (closeAt U ω) d) (H a d)).le
  · simp [aux36_attach_raw, finLift, show ¬ (clusterOff U ω u).Finite from hK]

private theorem aux36_attach_mass {L m : ℕ} {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (U : Shape) (u v : Auxiliary580.Out U) {S D : ℝ≥0∞}
    (hS : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ S)
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ D) (hSfin : S ≠ ⊤) :
    aux36_attach_cost L β m ξ U u v ≤ S ^ 3 * D * aux36_weight m ξ (v.val - u.val) := by
  unfold aux36_attach_cost
  let W := aux36_weight m ξ
  have hWfin (x : Site) : W x ≠ ⊤ := ENNReal.ofReal_ne_top
  classical
  let J := fun z => ENNReal.ofReal (interaction L z) * W z
  let T := fun z => twoPoint L β z * W z
  let h := fun (a d q : Site) => J (d - a) * W (a - u.val) * W (q - d)
  let E := fun (a d q : Site) => {ω : Ω |
    a ∈ clusterOff U ω u ∧ q ∈ clusterOff U ω d ∧ d ∉ clusterOff U ω u}
  have hE (a d q : Site) : MeasurableSet (E a d q) :=
    ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem a)).inter
      (((Auxiliary47.measurable_clusterOff' U d) (measurableSet_mem q)).inter
        ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem d)).compl)
  let I := fun (a d q : Site) (ω : Ω) => (E a d q).indicator (fun _ => h a d q) ω
  have hi (a d q : Site) : Measurable (I a d q) := measurable_const.indicator (hE a d q)
  have hprod (a d q : Site) : (∫⁻ ω, I a d q ω ∂percolationMeasure L β) ≤
      T (a - u.val) * (J (d - a) * T (q - d)) := by
    dsimp only [I]
    rw [lintegral_indicator_const (hE a d q)]
    have hp := (Auxiliary47.marked_pair_le_product L β U u a d q).trans
      (mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β U u a)
        (Auxiliary227.twoPointOff_le_twoPoint L β U d q))
    exact (mul_le_mul' le_rfl hp).trans_eq (by unfold T h; ac_rfl)
  have hrow : (∫⁻ ω, ∑' (a : Site) (d : Site) (q : Site), I a d q ω
      ∂percolationMeasure L β) ≤ S * (D * S) := by
    rw [lintegral_tsum fun a => (Measurable.tsum fun d =>
      Measurable.tsum (hi a d)).aemeasurable]
    simp_rw [lintegral_tsum fun d => (Measurable.tsum (hi _ d)).aemeasurable,
      lintegral_tsum fun q => (hi _ _ q).aemeasurable]
    refine (tsum_le_tsum fun a => tsum_le_tsum fun d => tsum_le_tsum fun q =>
      hprod a d q).trans ?_
    have hq (a d : Site) : (∑' q : Site, T (a - u.val) * (J (d - a) * T (q - d))) =
        T (a - u.val) * (J (d - a) * ∑' q, T q) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Auxiliary581.tsum_sub_right T]
    have hd (a : Site) : (∑' d : Site, T (a - u.val) * (J (d - a) * ∑' q, T q)) =
        T (a - u.val) * ((∑' d, J d) * ∑' q, T q) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Auxiliary581.tsum_sub_right J]
    simp_rw [hq, hd]
    rw [ENNReal.tsum_mul_right, Auxiliary581.tsum_sub_right T]
    exact mul_le_mul' hS (mul_le_mul' hJ hS)
  calc
    _ ≤ ∫⁻ ω, S * W (v.val - u.val) * ∑' (a : Site) (d : Site) (q : Site), I a d q ω
        ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      simpa only [I, Set.indicator_apply, E, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, h, J]
        using aux36_attach_pointwise L β U ω u v hξ hS
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hSfin (hWfin _))]
      exact (mul_le_mul' le_rfl hrow).trans_eq (by ring)

private theorem aux36_end_mass {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hG : 0 < flowG L β) {R : ℝ}
    (hR : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (n - 1) *
        (1 + ‖latticeEuclid x‖ / ξ) ^ m) ∂percolationMeasure L β) ≤ ENNReal.ofReal R) :
    Auxiliary582.pathSum L β n (fun A => pathWeight L A * Auxiliary582.ends (aux36_weight m ξ) A) ≤
      ENNReal.ofReal ((flowG L β * chiReal L β) ^ (n - 1) * R) := by
  have hsw := Auxiliary631.switchingFactor_pos hL hb₀
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsw
  let F := fun (_ : Shape) (b c : Site) (_ : Ω) => aux36_weight m ξ (c - b)
  have hcollapse := ((path_switching_collapse_identity_of_inputs
    (fun _ hL _ hβ₀ hβ => switching_lemma hL hβ₀ hβ)
    (path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ => pivotal_path_order))
    L hL β hb₀ hb n).1 F
    ⟨fun _ _ _ => measurable_const, fun B b c _ z => by simp only [F, add_sub_add_left_eq_sub]⟩).1
  have he (A : Auxiliary580.T n) : Auxiliary582.ends (aux36_weight m ξ) A =
      ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), aux36_weight m ξ (c - b) := by
    unfold Auxiliary582.ends
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [← neg_sub c b]
      exact aux36_weight_neg _
  unfold Auxiliary582.pathSum
  simp_rw [he]
  simp only [F, mul_one] at hcollapse
  rw [hcollapse]
  exact Auxiliary581.collapsed_kernel L β (n - 1) hb hsw hn
    (fun z => (1 + ‖latticeEuclid z‖ / ξ) ^ m) hR

private theorem aux36_plain_mass {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ}
    (hξ : 0 < ξ) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Auxiliary580.T n → Site → Site → ℝ≥0∞) {d A R : ℝ}
    (hd : 0 ≤ d) (hA : 0 ≤ A) (_hR : 0 ≤ R)
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ ENNReal.ofReal d)
    (hf : ∀ F u v, f F u v ≤ ENNReal.ofReal A * aux36_weight m ξ (v - u))
    (he : Auxiliary582.pathSum L β n (fun F => pathWeight L F * Auxiliary582.ends (aux36_weight m ξ) F) ≤
      ENNReal.ofReal R) :
    aux36_path_budget L β f ≤ ENNReal.ofReal (A * d ^ 2 * R) := by
  have ht := aux36_path_budget_of_row hb f (Auxiliary582.ends (aux36_weight m ξ))
    (B := ENNReal.ofReal A * ENNReal.ofReal d ^ 2) (by finiteness) (fun F => by
      simpa only [mul_one] using aux36_row_budget hξ f hJ (fun _ => 1)
        (fun F u v => by simpa only [mul_one] using hf F u v) F)
  refine ht.trans ((mul_le_mul_right he _).trans_eq ?_)
  rw [← ENNReal.ofReal_pow hd, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]

/- Polynomial contact moments for the pivotal tails. -/
private theorem aux36_root_moment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 ≤ zetaReal L β) (n j₁ j₂ : ℕ) (Cv : ℝ) (hCv : 0 < Cv)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ n * j₁ + n * j₂ + 2 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv ∧
      volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
        ENNReal.ofReal Cv) :
    volumeBiased L β (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ n)) ≤
      ENNReal.ofReal (2 ^ (n * j₁ + n * j₂ + 2) * (2 * Cv + max Cv 0)) := by
  have hvol (k : ℕ) (hk : k ≤ n * j₁ + n * j₂ + 1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
        ENNReal.ofReal Cv := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_sub_cancel] using
      (hm (k + 1) (by omega) (by omega)).1)
  have hsp (k : ℕ) : Auxiliary530.spreadLift L β k =
      finLift (fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) := by
    simp only [Auxiliary530.spreadLift, shapeSpread, corrLength_sq, div_eq_inv_mul]
  refine Auxiliary530.moment_poly hβ hζ n j₁ j₂ Cv Cv hCv.le
    (by simpa only [pow_zero] using hvol 0 (by omega)) (hvol _ le_rfl)
    ?_
  rw [hsp]
  exact (hm (n * j₁ + n * j₂ + 1) (by omega) (by omega)).2

/-- The root and exterior moments give one factor of the shell count, uniformly in L. -/
private theorem aux36_contact_moment {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n j₁ j₂ j₃ j₄ : ℕ) (Cv Cs c M R : ℝ) (hCv : 0 < Cv) (hc : 0 < c)
    (hg : c ≤ flowG L β) (hb : flowB L β ≤ M) (ht : 1 + flowTime L β ≤ R)
    (hκ : 0 ≤ clockScale L β)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ n * j₁ + n * j₂ + 2 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv ∧
      volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
        ENNReal.ofReal Cv)
    (hsh : ∀ (S : Finset Site) (u : Site),
        (∫⁻ ω, ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ (n * j₃) *
            (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ (n * j₄))
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cs * chiReal L β * (1 + flowTime L β) * flowB L β ^ (n * j₄))) :
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Site) - b)) * ∑' y : F.val,
            Auxiliary530.gfull L β j₁ j₂ j₃ j₄ ω A F c y ^ n) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (max Cs 1 * (2 ^ (n * j₁ + n * j₂ + 2) * (2 * Cv + max Cv 0)) *
        c⁻¹ * (max M 1) ^ (n * j₄) * R) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hβ')
  have ht0 : 0 ≤ flowTime L β := flowTime_nonneg hβ'
  have hG := hc.trans_le hg
  have hB : 0 ≤ flowB L β := β.coe_nonneg.trans (beta_le_flowB hL hβ)
  have hCs : 0 < max Cs 1 := lt_max_of_lt_right one_pos
  have hmom := aux36_root_moment hβ hζ n j₁ j₂ Cv hCv hm
  have hν : ∀ F : Set Site, 0 ≤ 1 + normalizedVolume L β F :=
    fun _ => add_nonneg zero_le_one (div_nonneg ENNReal.toReal_nonneg hζ)
  have hnum := Auxiliary530.one_numerator_le hL hβ (fun A _ hE => cluster_conditioning_indep L β A 0 hE)
    j₁ j₂ j₃ j₄ n (max Cs 1 * chiReal L β * (1 + flowTime L β) * flowB L β ^ (n * j₄))
    (Auxiliary530.pw_nonneg hζ j₁ j₂) hν hκ (fun S u =>
      (hsh S u).trans (ENNReal.ofReal_le_ofReal (by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cs 1) hχ.le) (by positivity))
          (pow_nonneg hB _))))
  have hX : (∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (((A : Set Site).encard : ℝ≥0∞) *
          ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ (A : Set Site) ^ n))) =
      susceptibility L β * volumeBiased L β (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ n)) := by
    rw [volumeBiased_eq_tsum hβ, mul_comm, ENNReal.div_mul_cancel
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne]
  rw [hX] at hnum
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hbound := hnum.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmom))
  refine (Auxiliary530.final_calc hχ hG ht0 (pow_nonneg hB (n * j₄)) hCs.le hsusc hbound le_rfl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_right_comm _ _ R, mul_right_comm _ c⁻¹ R]
  have hR : 0 ≤ R := (add_nonneg zero_le_one ht0).trans ht
  have hB' := hb.trans (le_max_left M 1)
  have hinv := one_div_le_one_div_of_le hc hg
  rw [one_div, one_div] at hinv
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hinv
    (by positivity) (by positivity)) (pow_le_pow_left₀ hB hB' _) (by positivity) (by positivity)

private theorem aux36_two_to_one {L : ℕ} {β : ℝ≥0} (j₁ j₂ j₃ j₄ : ℕ)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hcs : 0 ≤ clockScale L β) :
        let G := flowG L β
        let χ := chiReal L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤
          (2 : ℝ≥0∞) ^ (j₄ + 1) * one (fun ω A F c y => Y A F * g ω A F c y) := by
  intro G χ two one Y g
  have hK : (2 : ℝ≥0∞) ^ j₄ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hmain := Auxiliary532.core L β G χ hG hχ ((2 : ℝ≥0∞) ^ j₄) hK
    (fun ω A F c y => g ω A F c y) (by
      intro ω A F hF c hc d hd y hy
      obtain ⟨x, rfl⟩ := hF
      have hxc : x ∈ cluster ω c := (mem_cluster_comm ω x c).1 hc
      have hdc : d ∈ cluster ω c := Auxiliary532.cl_trans hxc hd
      have hyc : y ∈ cluster ω c := Auxiliary532.cl_trans hxc hy
      have htri := Auxiliary532.pivotalDist_triangle hdc hyc
      exact Auxiliary532.ofReal_poly_le j₄ (mul_nonneg hcs (Real.sqrt_nonneg _))
        (by exact_mod_cast htri) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pow_succ]
  exact hmain

private noncomputable abbrev aux36_one (L : ℕ) (β : ℝ≥0)
    (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
  rootBracket L β (fun ω A =>
    ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A}, Auxiliary1300.contact L A F (f ω A F)) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private theorem aux36_polynomial {C₀ c₀ M : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) (j₁ j₂ j₃ j₄ : ℕ) (hj₄ : 1 ≤ j₄) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ),
    ∀ (L : ℕ) (β : ℝ≥0), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ) ≤ (β : ℝ) → c₀ ≤ flowG L β → flowB L β ≤ M → ∀ R : ℝ,
      1 + flowTime L β ≤ R →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom k ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q + 1))) ^ (1 / 2 : ℝ)) →
      (∀ (U : Finset Site) (u : Site) (r : ℝ), 2 ≤ r →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal r},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
              pivotalDist (closeAt U ω) u v / (4 * Real.sqrt r))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
      let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)
      Auxiliary1304.pair L β (fun A F => Y A F ^ 2) ≤ ENNReal.ofReal C₀ →
      aux36_one L β (fun ω A F c y => Y A F * Auxiliary530.gfull L β j₁ j₂ j₃ j₄ ω A F c y) ≤
        ENNReal.ofReal (C * R) ∧
      (rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          ∑' (_ : A) (_ : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ i, ENNReal.ofReal (interaction L ((y i).val - (x i).val))) *
              Auxiliary530.gfull L β j₁ j₂ j₃ j₄ ω A F.val (y 0) (y 1))) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤ ENNReal.ofReal (C * R) := by
  let p := 2 * j₃
  let r := 2 * j₄
  let J := max (2 * j₁ + 2 * j₂ + 2) (2 * r + 2 * p + 2)
  let Cv := 1 + ∑ k ∈ Finset.range (J + 1), |Cmom k|
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  have hCv' (k : ℕ) (hk : k ≤ J) : Cmom k ≤ Cv :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |Cmom i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨Cs, hCs⟩ := Auxiliary529.perL_pos r p (by dsimp [r]; omega) Cv (Cpiv (2 * r)) hCv
  let D := max Cs 1 * (2 ^ (2 * j₁ + 2 * j₂ + 2) * (2 * Cv + max Cv 0)) *
    c₀⁻¹ * (max M 1) ^ r
  let C := 2 ^ (j₄ + 1) * (C₀ + D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨J, by unfold J; omega, C, hC, ?_⟩
  intro L β hL hb hhalf hG hM R hR hm hp he Y hY
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hg := hc₀.trans_le hG
  have hχ := chiReal_pos hβ'
  have hR₁ : 1 ≤ R := (le_add_of_nonneg_right (flowTime_nonneg hβ')).trans hR
  obtain ⟨hg', -, -, hv⟩ := flowG_flowV_bounds hL hb
  have hshell := hCs L β hL hb hhalf (hhalf.trans (beta_le_flowB hL hb)) (flowTime_nonneg hβ') hg' hv
    (fun k hk hk' => ⟨(hm k hk (hk'.trans (le_max_right _ _))).1,
      (hm k hk (hk'.trans (le_max_right _ _))).2.1.trans (hCv' k (hk'.trans (le_max_right _ _)))⟩)
    he (hp (2 * r) (by dsimp [r]; omega) ((by omega : 2 * r ≤ 2 * r + 2 * p + 2).trans (le_max_right _ _)))
  have hclk : 0 ≤ clockScale L β := by
    unfold clockScale switchingFactor
    exact div_nonneg (mul_nonneg hg.le hχ.le) (div_nonneg (entryJ_pos hL).le
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg β.coe_nonneg (entryJ_pos hL).le))))
  let f := Auxiliary530.gfull L β j₁ j₂ j₃ j₄
  have hq : aux36_one L β (fun ω A F c y => f ω A F c y ^ 2) ≤ ENNReal.ofReal (D * R) := by
    refine aux36_contact_moment hL hb 2 j₁ j₂ j₃ j₄ Cv Cs c₀ M R hCv hc₀ hG hM hR hclk ?_ hshell
    intro k hk hK
    have hJ : k ≤ J := hK.trans (le_max_left _ _)
    exact ⟨(hm k hk hJ).2.1.trans (hCv' k hJ),
      (hm k hk hJ).2.2.trans (ENNReal.ofReal_le_ofReal (hCv' k hJ))⟩
  have hqy : aux36_one L β (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C₀ := by
    exact (congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
      (Auxiliary530.one_const_eq_pair L β (fun A F => Y A F ^ 2))).le.trans hY
  have half : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hsharp : aux36_one L β (fun ω A F c y => Y A F * f ω A F c y) ≤
      ENNReal.ofReal ((C₀ + D) * R) := by
    have hMono := Auxiliary531.one_mono L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
      (fun ω A F c y => Y A F * f ω A F c y)
      (fun ω A F c y => Y A F ^ 2 + f ω A F c y ^ 2) (by
        intro ω A F c y
        have hAM := Auxiliary531.amgm_ennreal half ENNReal.ofReal_ne_top half ENNReal.ofReal_ne_top
          (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num) (x := Y A F) (y := f ω A F c y)
        exact hAM.trans (add_le_add (mul_le_of_le_one_left' (by norm_num)) (mul_le_of_le_one_left' (by norm_num))))
    have hadd := Auxiliary531.one_add L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) hb
      (fun _ A F _ _ => Y A F ^ 2) (fun ω A F c y => f ω A F c y ^ 2)
      (fun A _ _ x => ((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).pow_const 2)
    refine hMono.trans (hadd.trans ((add_le_add hqy hq).trans ?_))
    rw [← ENNReal.ofReal_add hC₀.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hR₁ hC₀.le])
  have hC' : C₀ + D ≤ C := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨hsharp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC' (zero_le_one.trans hR₁))), ?_⟩
  have h := aux36_two_to_one j₁ j₂ j₃ j₄ hg hχ hclk
  refine h.trans ((mul_le_mul_right hsharp _).trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold C
  ring

end
end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
