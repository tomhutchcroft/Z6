module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Foundations.FlowVariables
import Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.External.Harris
import PercLib.Probability.DeterminedIndependence

/-!
# Odd-first comparison after removing a small-rate endpoint
Reroot at an odd position before applying Harris at the even positions. This keeps the reciprocal
root volume constant.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1024
open Auxiliary164
noncomputable section
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Tup (g : ContactGraph) := Fin g.n → Finset Site
abbrev Env (g : ContactGraph) := Option (Fin g.n) → Config
variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph}

def occ (B : Finset Site) : Set Config := {ω | (B : Set Site) ∈ clusters ω}

theorem occ_meas (B : Finset Site) : MeasurableSet (occ B) := by
  change MeasurableSet {ω : Config | ∃ x, cluster ω x = (B : Set Site)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B

def odds (g : ContactGraph) (A : Tup g) : Set Config :=
  {ω | ∀ i, g.odd i = true → ω ∈ occ (A i)}

theorem odds_meas (A : Tup g) : MeasurableSet (odds g A) := by
  simp only [odds, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => occ_meas _

def rect (g : ContactGraph) (S : Set Config) (F : Fin g.n → Set Config) : Set (Env g) :=
  Set.univ.pi (fun j => Option.casesOn j S F)

theorem rect_mu (μ : Measure Config) [IsProbabilityMeasure μ]
    (S : Set Config) (F : Fin g.n → Set Config) :
    (Measure.pi fun _ : Option (Fin g.n) => μ) (rect g S F) = μ S * ∏ i, μ (F i) := by
  simp only [rect, Measure.pi_pi, Fintype.prod_option]

theorem rect_iff (S : Set Config) (F : Fin g.n → Set Config) (ω : Env g) :
    ω ∈ rect g S F ↔ ω none ∈ S ∧ ∀ i, ω (some i) ∈ F i := by
  refine ⟨fun h => ⟨h none trivial, fun i => h (some i) trivial⟩, ?_⟩
  rintro ⟨h, h'⟩ (_ | i) _
  · exact h
  · exact h' i

def sides (g : ContactGraph) (A : Tup g) (i : Fin g.n) : Set Config :=
  {ω | g.odd i = false → (A i : Set Site) ∈ clustersOff (g.oddUnion A) ω}

def boxJ (g : ContactGraph) (A : Tup g) := rect g (odds g A) (sides g A)

theorem sides_meas (A : Tup g) (i : Fin g.n) : MeasurableSet (sides g A i) := by
  rw [sides, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => Auxiliary45.measurableSet_mem_clustersOff _ _

theorem boxJ_meas (A : Tup g) : MeasurableSet (boxJ g A) := by
  apply MeasurableSet.univ_pi
  rintro (_ | i)
  · exact odds_meas _
  · exact sides_meas _ _

def consistent (g : ContactGraph) (A : Tup g) : Prop :=
  ∀ i j, A i = A j → g.odd i = g.odd j

def common (g : ContactGraph) (A : Tup g) : Set Config :=
  {ω | (∀ i, ω ∈ occ (A i)) ∧ consistent g A}

def J (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (A : Tup g) : ℝ≥0∞ :=
  (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) (boxJ g A)

def D (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (A : Tup g) : ℝ≥0∞ :=
  percolationMeasure L β (common g A)

def anchor (A : Finset Site) : ℝ≥0∞ := if (0 : Site) ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0

def mass (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (p : Tup g → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A, p A * anchor (A r) *
    labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ _ => false) A

theorem expand (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (F : Tup g → Set (Env g)) (hF : ∀ A, MeasurableSet (F A)) :
    exposureSum L β g r (fun ω A => ω ∈ F A) (fun ω _ _ => ω none) a
      (withCutoff L β g a γ fun _ _ _ _ => 1) =
    mass L β g r a γ (fun A =>
      (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) (F A)) := by
  let w (A : Tup g) := anchor (A r) *
    labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ _ => false) A
  have he (ω : Env g) (A : Tup g) :
      (if ω ∈ F A ∧ (0 : Site) ∈ A r then
        labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ => ω none) A /
          (A r).card else 0) = (F A).indicator (fun _ => w A) ω := by
    simp only [w, anchor, Set.indicator_apply, div_eq_mul_inv, ite_and]
    split_ifs <;> first | rfl | exact mul_comm .. | exact (zero_mul _).symm
  unfold exposureSum mass
  simp_rw [he]
  rw [lintegral_tsum fun A => (measurable_const.indicator (hF A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hF A), mul_comm, mul_assoc]

theorem odd_mem {A : Tup g} {i : Fin g.n} (hi : g.odd i = true) :
    A i ⊆ g.oddUnion A := fun _ hx =>
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hx⟩

theorem odds_indep (L : ℕ) (β : ℝ≥0) (A : Tup g) (E : Set Config) (hE : MeasurableSet E) :
    percolationMeasure L β (odds g A ∩ closeAt (g.oddUnion A) ⁻¹' E) =
      percolationMeasure L β (odds g A) *
        percolationMeasure L β (closeAt (g.oddUnion A) ⁻¹' E) := by
  let U := g.oddUnion A
  let S : Set (Sym2 Site) := {e | ∃ z ∈ U, z ∈ e}
  have agree {T : Set (Sym2 Site)} {ω ω' : Set (Sym2 Site)} (h : ω ∩ T = ω' ∩ T)
      (e : Bond) (he : e.1 ∈ T) : Bridge.toBondConfig ω e = Bridge.toBondConfig ω' e := by
    apply Bool.eq_iff_iff.mpr
    rw [Bridge.toBondConfig_apply, Bridge.toBondConfig_apply]
    simpa only [Set.mem_inter_iff, he, and_true] using
      (show e.1 ∈ ω ∩ T ↔ e.1 ∈ ω' ∩ T by rw [h])
  have det (ω ω' : Set (Sym2 Site)) (h : ω ∩ S = ω' ∩ S) :
      Bridge.toBondConfig ω ∈ odds g A → Bridge.toBondConfig ω' ∈ odds g A := by
    intro ho i hi
    obtain ⟨x, hx⟩ := ho i hi
    have hm : x ∈ A i := show x ∈ (A i : Set Site) from hx ▸ mem_cluster_self (Bridge.toBondConfig ω) x
    refine ⟨x, (Auxiliary59.cluster_eq_of_agree_touching _ _ hm _ _ ?_).mp hx⟩
    rintro e ⟨z, hz, he⟩
    exact agree h e ⟨z, odd_mem (A := A) hi hz, he⟩
  have hm := hE.preimage (measurable_closeAt U)
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
    ((odds_meas A).inter hm), Measure.map_apply Bridge.measurable_toBondConfig (odds_meas A),
    Measure.map_apply Bridge.measurable_toBondConfig hm, Set.preimage_inter]
  apply PercLib.Probability.prodBernoulli_inter_of_determined _ (disjoint_compl_right (a := S))
    ((odds_meas A).preimage Bridge.measurable_toBondConfig) (hm.preimage Bridge.measurable_toBondConfig)
  · exact fun ω ω' h => ⟨det ω ω' h, det ω' ω h.symm⟩
  · intro ω ω' h
    change closeAt U (Bridge.toBondConfig ω) ∈ E ↔ closeAt U (Bridge.toBondConfig ω') ∈ E
    have he : closeAt U (Bridge.toBondConfig ω) = closeAt U (Bridge.toBondConfig ω') := by
      funext e
      unfold closeAt
      split_ifs with hs
      · rfl
      · exact agree h e hs
    rw [he]

theorem harris_all (L : ℕ) (β : ℝ≥0) {ι : Type} [Fintype ι] (E : ι → Set Config)
    (hm : ∀ i, MeasurableSet (E i)) (hu : ∀ i, IsUpperSet (E i)) :
    ∏ i, percolationMeasure L β (E i) ≤ percolationMeasure L β (⋂ i, E i) := by
  let μ := percolationMeasure L β
  suffices ∀ s : Finset ι, ∏ i ∈ s, μ (E i) ≤ μ (⋂ i ∈ s, E i) by
    simpa [μ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [μ]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.set_biInter_insert]
    refine (mul_le_mul_right ih _).trans ?_
    have hm' : MeasurableSet (⋂ j ∈ s, E j) :=
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j
    have hu' : IsUpperSet (⋂ j ∈ s, E j) :=
      fun _ _ h hx => Set.mem_iInter₂.mpr fun j hj => hu j h (Set.mem_iInter₂.mp hx j hj)
    refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)) (measure_ne_top _ _)).mp ?_
    rw [ENNReal.toReal_mul]
    exact percolationMeasure_harris_events L β (hu i) hu' (hm i) hm'

def hit (U : Finset Site) (x : Site) (p : Finset Site → Prop) : Set Config :=
  {ω | x ∉ U ∧ ∃ B : Finset Site, p B ∧ (B : Set Site) ⊆ cluster ω x}

theorem hit_meas (U : Finset Site) (x : Site) (p : Finset Site → Prop) :
    MeasurableSet (hit U x p) := by
  simp only [hit, Set.ofPred_and, Set.ofPred_exists]
  refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun B =>
    (MeasurableSet.const _).inter ?_)
  change MeasurableSet {ω : Config | ∀ y, y ∈ (B : Set Site) → y ∈ cluster ω x}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
    (Bridge.measurable_cluster x) (measurableSet_mem y)

theorem off_eq {A U : Finset Site} {ω : Config} {x : Site}
    (h : (A : Set Site) ∈ clustersOff U ω) (hx : x ∈ A) :
    x ∉ U ∧ cluster (closeAt U ω) x = (A : Set Site) := by
  refine ⟨fun he => Set.disjoint_left.mp (Auxiliary57.clustersOff_disjoint_seed U ω h) hx he, ?_⟩
  obtain ⟨z, _, he⟩ := h
  rw [he]
  exact cluster_eq_of_mem (he ▸ (show x ∈ (A : Set Site) from hx))

theorem exterior_mem {A : Tup g} {ω : Config} (ho : ω ∈ odds g A) {x : Site}
    (hx : x ∉ g.oddUnion A) :
    cluster (closeAt (g.oddUnion A) ω) x = cluster ω x := by
  apply Auxiliary270.closeAt_preserves_cluster
  intro y hy h
  obtain ⟨i, hi, hiy⟩ := Finset.mem_biUnion.mp h
  have hi' := (Finset.mem_filter.mp hi).2
  obtain ⟨z, hz⟩ := ho i hi'
  have hy' : y ∈ cluster ω z := by rw [hz]; exact hiy
  have he := (cluster_eq_of_mem hy).symm.trans ((cluster_eq_of_mem hy').trans hz)
  exact hx (odd_mem hi' (show x ∈ (A i : Set Site) from he ▸ mem_cluster_self ω x))

def project (g : ContactGraph) (A : Tup g) : Tup g :=
  fun i => if g.odd i then A i else ∅

theorem proj_eq {A B : Tup g} (h : project g A = B) {i : Fin g.n} (hi : g.odd i = true) :
    A i = B i := by simpa [project, hi] using congrFun h i

theorem union_eq {A B : Tup g} (h : project g A = B) : g.oddUnion A = g.oddUnion B :=
  Finset.biUnion_congr rfl fun _ hi => proj_eq h (Finset.mem_filter.mp hi).2

def fibre (g : ContactGraph) (B : Tup g) (p : Fin g.n → Finset Site → Prop) : Set (Tup g) :=
  {A | project g A = B ∧ ∀ i, p i (A i)}

theorem assemble {ω : Config} {B : Tup g} (ho : ω ∈ odds g B)
    {C : Tup g} (hC : project g C = B)
    (h : ∀ i, g.odd i = false → (C i : Set Site) ∈ clustersOff (g.oddUnion B) ω) :
    ω ∈ common g C := by
  have hne (i j) (hi : g.odd i = true) (hj : g.odd j = false) (he : C i = C j) : False := by
    obtain ⟨z, hz⟩ := ho i hi
    have hm : z ∈ B i := show z ∈ (B i : Set Site) from hz ▸ mem_cluster_self ω z
    have h' : z ∈ C j := by rw [← he, proj_eq hC hi]; exact hm
    exact Set.disjoint_left.mp (Auxiliary57.clustersOff_disjoint_seed _ _ (h j hj)) h' (odd_mem hi hm)
  constructor
  · intro i
    cases hi : g.odd i with
    | true => rw [proj_eq hC hi]; exact ho i hi
    | false =>
      obtain ⟨x, hx, he⟩ := h i hi
      exact ⟨x, (exterior_mem ho hx).symm.trans he.symm⟩
  · intro i j he
    cases hi : g.odd i <;> cases hj : g.odd j
    · rfl
    · exact (hne j i hj hi he.symm).elim
    · exact (hne i j hi hj he).elim
    · rfl

theorem fibre_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) (B : Tup g)
    (p : Fin g.n → Finset Site → Prop) (x : Fin g.n → Site)
    (hp : ∀ i A, p i A → x i ∈ A)
    (hmono : ∀ i A C, A ⊆ C → p i A → p i C) :
    (∑' A : fibre g B p, J L β g A) ≤ ∑' A : fibre g B p, D L β g A := by
  by_cases hn : (fibre g B p).Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp
  obtain ⟨A₀, hA₀⟩ := hn
  let U := g.oddUnion B
  let μ := percolationMeasure L β
  let ν := Measure.pi fun _ : Option (Fin g.n) => μ
  let F (i : Fin g.n) : Set Config := {ω | g.odd i = false → ω ∈ hit U (x i) (p i)}
  let E (i : Fin g.n) := closeAt U ⁻¹' F i
  have hm (i) : MeasurableSet (F i) := by
    unfold F
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => hit_meas _ _ _
  have hu (i) : IsUpperSet (E i) := by
    intro ω τ h hω hi
    obtain ⟨hx, A, ha, hsub⟩ := hω hi
    exact ⟨hx, A, ha, hsub.trans (cluster_mono (monotone_closeAt _ h) _)⟩
  have hoff (A : fibre g B p) {ω : Env g} (h : ω ∈ boxJ g A.val) (i) (hi : g.odd i = false) :
      x i ∉ U ∧ cluster (closeAt U (ω (some i))) (x i) = (A.val i : Set Site) := by
    have hh := (rect_iff _ _ ω).mp h |>.2 i hi
    rw [union_eq A.property.1] at hh
    exact off_eq hh (hp i _ (A.property.2 i))
  have hd : Pairwise (fun A C : fibre g B p => Disjoint (boxJ g A.val) (boxJ g C.val)) := by
    intro A C hne
    refine Set.disjoint_left.mpr fun ω ha hc => hne (Subtype.ext (funext fun i => ?_))
    cases hi : g.odd i with
    | true => rw [proj_eq A.property.1 hi, proj_eq C.property.1 hi]
    | false => exact Finset.coe_injective ((hoff A ha i hi).2.symm.trans (hoff C hc i hi).2)
  calc
    _ = ν (⋃ A : fibre g B p, boxJ g A.val) :=
      (measure_iUnion hd (fun _ => boxJ_meas _)).symm
    _ ≤ ν (rect g (odds g B) E) := by
      apply measure_mono
      refine Set.iUnion_subset fun A ω ha => (rect_iff _ _ _).mpr ⟨?_, ?_⟩
      · intro i hi
        rw [← proj_eq A.property.1 hi]
        exact ((rect_iff _ _ _).mp ha).1 i hi
      · intro i hi
        obtain ⟨hx, he⟩ := hoff A ha i hi
        exact ⟨hx, A.val i, A.property.2 i, he.ge⟩
    _ = μ (odds g B) * ∏ i, μ (E i) := rect_mu μ _ _
    _ ≤ μ (odds g B) * μ (⋂ i, E i) :=
      mul_le_mul_right (harris_all L β E (fun i => (hm i).preimage (measurable_closeAt _)) hu) _
    _ = μ (odds g B ∩ closeAt U ⁻¹' (⋂ i, F i)) := by
      simpa only [Set.preimage_iInter] using
        (odds_indep L β B _ (MeasurableSet.iInter hm)).symm
    _ ≤ μ (⋃ A : fibre g B p, common g A.val) := by
      apply measure_mono_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
      rintro ⟨ho, he⟩
      change closeAt U ω ∈ ⋂ i, F i at he
      have hfin' (i) := (hfin (x i)).subset (cluster_mono (Auxiliary13.closeAt_le U ω) (x i))
      let C (i : Fin g.n) := if g.odd i then A₀ i else (hfin' i).toFinset
      have hC : project g C = B := by
        refine Eq.trans ?_ hA₀.1
        funext i
        cases hi : g.odd i <;> simp [project, C, hi]
      have hc (i) (hi : g.odd i = false) :
          (C i : Set Site) = cluster (closeAt U ω) (x i) := by simp [C, hi]
      have ok (i) : p i (C i) := by
        cases hi : g.odd i with
        | true => simpa [C, hi] using hA₀.2 i
        | false =>
          obtain ⟨_, A, ha, hsub⟩ := Set.mem_iInter.mp he i hi
          exact hmono i A _ (Finset.coe_subset.mp (by rw [hc i hi]; exact hsub)) ha
      refine Set.mem_iUnion.mpr ⟨⟨C, hC, ok⟩, assemble ho hC fun i hi =>
        ⟨x i, (Set.mem_iInter.mp he i hi).1, hc i hi⟩⟩
    _ ≤ _ := measure_iUnion_le _

theorem group_sum (p : Fin g.n → Finset Site → Prop) (r : Fin g.n) (hr : g.odd r = true)
    (m : Tup g → ℝ≥0∞) :
    (∑' B : Tup g, (∑' A : fibre g B p, m A) * anchor (B r)) =
      ∑' A : Tup g, if ∀ i, p i (A i) then m A * anchor (A r) else 0 := by
  simp_rw [tsum_subtype _ m, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun A => ?_
  rw [tsum_eq_single (project g A)]
  · simp [Set.indicator_apply, fibre, project, hr, ite_mul]
  · intro B hb
    simp [fibre, Ne.symm hb]

def fits (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site)
    (i : Fin g.n) (A : Finset Site) : Prop :=
  (∀ e, (g.ends e).1 = i → (ℓ e).1 ∈ A) ∧
  (∀ e, (g.ends e).2 = i → (ℓ e).2 ∈ A) ∧
  (∀ j, v i j ∈ A) ∧ flowLambda L β ^ γ ≤ normalizedVolume L β A

theorem unfold_mass (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (m : Tup g → ℝ≥0∞) :
    mass L β g r a γ m = ∑' ℓ : Fin g.m → Site × Site,
      ∑' v : (i : Fin g.n) → Fin (a i) → Site,
      (∑' A : Tup g, if ∀ i, fits L β g a γ ℓ v i (A i) then m A * anchor (A r) else 0) *
        ∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) := by
  unfold mass labelledWeight
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun ℓ => ?_
  rw [tsum_comm]
  refine tsum_congr fun v => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  have he : (∀ i, fits L β g a γ ℓ v i (A i)) ↔
      (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) ∧
      (∀ i j, v i j ∈ A i) ∧ (∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i)) :=
    ⟨fun h => ⟨fun e => ⟨(h _).1 e rfl, (h _).2.1 e rfl⟩, fun i => (h i).2.2.1,
        fun i => (h i).2.2.2⟩,
      fun h i => ⟨fun e he => he ▸ (h.1 e).1, fun e he => he ▸ (h.1 e).2, h.2.1 i, h.2.2 i⟩⟩
  have hv : (∏ i, ∏ j, if v i j ∈ A i then (1 : ℝ≥0∞) else 0) =
      if ∀ i j, v i j ∈ A i then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · obtain ⟨i, j, hj⟩ := not_forall.mp h |>.imp fun _ => not_forall.mp
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
  rw [hv]
  simp only [withCutoff, cutoffWeight, Fintype.prod_boole]
  simp only [Fintype.prod_ite_zero, he]
  simp only [ite_and]
  split_ifs <;> simp

theorem compare (hβ : (β : ℝ≥0∞) < criticalIntensity L) (r : Fin g.n) (hr : g.odd r = true)
    (hi : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (a : Fin g.n → ℕ) (γ : ℝ) :
    mass L β g r a γ (J L β g) ≤ mass L β g r a γ (D L β g) := by
  rw [unfold_mass, unfold_mass]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_left ?_ _
  let p := fits L β g a γ ℓ v
  have hx (i) : ∃ x : Site, ∀ A, p i A → x ∈ A := by
    obtain ⟨e, he | he⟩ := hi i
    · exact ⟨(ℓ e).1, fun _ h => h.1 e he⟩
    · exact ⟨(ℓ e).2, fun _ h => h.2.1 e he⟩
  choose x hx using hx
  have hmono (i A C) (hs : A ⊆ C) (ha : p i A) : p i C := by
    refine ⟨fun e he => hs (ha.1 e he), fun e he => hs (ha.2.1 e he),
      fun j => hs (ha.2.2.1 j), ha.2.2.2.trans ?_⟩
    have hz : 0 ≤ zetaReal L β :=
      zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))
    simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) hz
  rw [← group_sum p r hr, ← group_sum p r hr]
  exact tsum_le_tsum fun B => mul_le_mul_left (fibre_bound hβ B p x hx hmono) _

def move (z : Site) : Equiv.Perm (Tup g) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

theorem move_coe (z : Site) (A : Tup g) (i : Fin g.n) :
    (move z A i : Set Site) = (· + z) '' (A i : Set Site) := by
  simp [move, Equiv.finsetCongr, Finset.map_eq_image]

theorem move_union (z : Site) (A : Tup g) : g.oddUnion (move z A) =
    (g.oddUnion A).map (Equiv.addRight z).toEmbedding := by
  ext x
  obtain ⟨x, rfl⟩ := (Equiv.addRight z).surjective x
  simp only [Equiv.coe_addRight, Auxiliary77.mem_shift, ContactGraph.oddUnion, Finset.mem_biUnion]
  exact exists_congr fun i => and_congr_right fun _ => Auxiliary77.mem_shift _ _ _

theorem J_move (L : ℕ) (β : ℝ≥0) (A : Tup g) (z : Site) : J L β g (move z A) = J L β g A := by
  have hInject := (add_left_injective z : Function.Injective (fun x : Site => x + z)).image_injective
  have he (ω : Config) (i : Fin g.n) :
      shiftConfig z ω ∈ occ (move z A i) ↔ ω ∈ occ (A i) := by
    change (∃ x, cluster (shiftConfig z ω) x = (move z A i : Set Site)) ↔
      ∃ x, cluster ω x = (A i : Set Site)
    rw [move_coe]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
      exact ⟨y, hInject (by simpa only [Equiv.coe_addRight, cluster_shiftConfig] using hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x + z, by rw [cluster_shiftConfig, hx]⟩
  have hs := measurePreserving_shiftConfig L β z
  rw [J, J, boxJ, boxJ, rect_mu, rect_mu]
  congr 1
  · rw [← hs.measure_preimage (odds_meas (move z A)).nullMeasurableSet]
    congr 1
    ext ω
    simp only [odds, Set.mem_preimage, Set.mem_ofPred_eq, he]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hs.measure_preimage (sides_meas (move z A) i).nullMeasurableSet]
    congr 1
    ext ω
    simp only [sides, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun _ => ?_
    rw [move_union, move_coe]
    simp only [clustersOff, Set.mem_ofPred_eq, Auxiliary77.close_shift]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
      rw [Equiv.coe_addRight, Auxiliary77.mem_shift] at hx
      exact ⟨y, hx, hInject (by simpa only [Equiv.coe_addRight, cluster_shiftConfig] using h)⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x + z, (Auxiliary77.mem_shift _ _ _).not.mpr hx, by rw [cluster_shiftConfig, h]⟩

theorem J_nonempty (A : Tup g) (hne : J L β g A ≠ 0) (i : Fin g.n) : (A i).Nonempty := by
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hne
  obtain ⟨ho, he⟩ := (rect_iff _ _ _).mp hω
  cases hi : g.odd i with
  | true =>
    obtain ⟨x, hx⟩ := ho i hi
    exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self _ x)⟩
  | false =>
    obtain ⟨x, _, hx⟩ := he i hi
    exact ⟨x, Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self _ x)⟩

def share (B : Finset Site) (x : Site) : ℝ≥0∞ := if x ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0

theorem share_sum (B : Finset Site) (h : B.Nonempty) : ∑' x, share B x = 1 := by
  rw [tsum_eq_sum (s := B) (fun x hx => show share B x = 0 from ite_eq_right hx)]
  have hn : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp only [share, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hn (by finiteness)

theorem reroot_gen (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r t : Fin g.n)
    (w : Tup g → ℝ≥0∞) (hw : ∀ (z : Site) (A : Tup g), w (move z A) = w A) :
    ∑' A : Tup g, J L β g A * anchor (A r) * w A =
      ∑' A : Tup g, J L β g A * anchor (A t) * w A := by
  let tr (i j : Fin g.n) (x : Site) := ∑' A : Tup g,
    J L β g A * anchor (A i) * w A * share (A j) x
  have hm (i j) : ∑' x, tr i j x = ∑' A : Tup g, J L β g A * anchor (A i) * w A := by
    unfold tr
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hn : J L β g A = 0
    · simp [hn]
    rw [ENNReal.tsum_mul_left, share_sum _ (J_nonempty A hn j), mul_one]
  rw [← hm r t, ← hm t r, ← (Equiv.neg Site).tsum_eq (tr t r)]
  refine tsum_congr fun x => ?_
  unfold tr
  rw [← (move (g := g) x).tsum_eq (fun A : Tup g =>
    J L β g A * anchor (A r) * w A * share (A t) x)]
  refine tsum_congr fun A => ?_
  have h1 : anchor (move x A r) = share (A r) (-x) := by
    have he : (0 : Site) ∈ move x A r ↔ -x ∈ A r := by
      simpa only [neg_add_cancel] using! Auxiliary77.mem_shift (A r) (-x) x
    simp only [anchor, share, he, show (move x A r).card = (A r).card from Finset.card_map _]
  have h2 : share (move x A t) x = anchor (A t) := by
    have he : x ∈ move x A t ↔ (0 : Site) ∈ A t := by
      simpa only [zero_add] using! Auxiliary77.mem_shift (A t) 0 x
    simp only [anchor, share, he, show (move x A t).card = (A t).card from Finset.card_map _]
  rw [J_move, hw, h1, h2, Equiv.neg_apply]
  ac_rfl

theorem cutoffWeight_move (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) (z : Site) (A : Tup g) :
    cutoffWeight L β g γ (move z A) = cutoffWeight L β g γ A := by
  have hc (i) : (move z A i).card = (A i).card := Finset.card_map _
  simp only [cutoffWeight, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, hc]

/-- The label weight of a cluster tuple with the test equal to one. -/
def Wm (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ) (A : Tup g) : ℝ≥0∞ :=
  (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) * ∏ i, ((A i).card : ℝ≥0∞) ^ a i

theorem Wm_move (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ) (z : Site) (A : Tup g) :
    Wm L g a (move z A) = Wm L g a A := by
  have hc (i) : (move z A i).card = (A i).card := Finset.card_map _
  simp only [Wm, hc, move_coe, Auxiliary45.mergeRate_shift]

theorem reroot (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r t : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) :
    mass L β g r a γ (J L β g) = mass L β g t a γ (J L β g) := by
  have e : withCutoff L β g a γ (fun _ _ _ _ => 1) =
      fun _ B _ _ => cutoffWeight L β g γ B := by
    funext η B ℓ v
    simp only [withCutoff, mul_one]
  have hw (z : Site) (A : Tup g) :
      labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ _ => false) (move z A) =
      labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ _ => false) A := by
    have h := Wm_move L g a z A
    unfold Wm at h
    simp only [e, label_identity, cutoffWeight_move, h]
  exact reroot_gen L β g r t _ hw

abbrev Index (g : ContactGraph) :=
  Σ m : Fin (g.n + 1), {q : Fin g.n → Fin m.val //
    Function.Surjective q ∧ ∀ i j, q i = q j → g.odd i = g.odd j}

abbrev graph (g : ContactGraph) (b : Index g) := Auxiliary167.quotGraph g b.2.val
abbrev marks (g : ContactGraph) (b : Index g) (a : Fin g.n → ℕ) := Auxiliary167.marks g b.2.val a

def part (g : ContactGraph) (b : Index g) (A : Tup g) : Set Config :=
  {ω | (∀ i, ω ∈ occ (A i)) ∧ ∀ i j, A i = A j ↔ b.2.val i = b.2.val j}

theorem part_meas (b : Index g) (A : Tup g) : MeasurableSet (part g b A) := by
  simp only [part, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => occ_meas _

theorem D_le (L : ℕ) (β : ℝ≥0) (A : Tup g) :
    D L β g A ≤ ∑' b : Index g, percolationMeasure L β (part g b A) := by
  by_cases h : consistent g A
  · let m := Fintype.card (Set.range A)
    have hm : m ≤ g.n := by simpa [m] using Fintype.card_range_le A
    let e := Fintype.equivFin (Set.range A)
    let q : Fin g.n → Fin m := fun i => e (Set.rangeFactorization A i)
    have hq : Function.Surjective q :=
      e.surjective.comp (Set.rangeFactorization_surjective (f := A))
    have he (i j) : A i = A j ↔ q i = q j :=
      ⟨fun hij => congrArg e (Subtype.ext hij), fun hij => congrArg Subtype.val (e.injective hij)⟩
    let b : Index g := ⟨⟨m, Nat.lt_succ_of_le hm⟩, q, hq, fun i j hij => h i j ((he i j).mpr hij)⟩
    refine le_trans ?_ (le_tsum (fun b : Index g => percolationMeasure L β (part g b A)) b)
    exact measure_mono fun _ hw => ⟨hw.1, he⟩
  · simp [D, common, h]

abbrev raw (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : LabelledTest g a) :=
  exposureSum L β g r
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a F

abbrev full (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) := raw L β g r a (withCutoff L β g a γ fun _ _ _ _ => 1)

abbrev block (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (b : Index g) :=
  full L β (graph g b) (b.2.val r) (marks g b a) γ

theorem block_eq (L : ℕ) (β : ℝ≥0) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (b : Index g) : block L β g r a γ b =
      mass L β g r a γ (fun A => percolationMeasure L β (part g b A)) := by
  let F (A : Tup g) := (fun ω : Env g => ω none) ⁻¹' part g b A
  have hm (A) : MeasurableSet (F A) := (part_meas b A).preimage (measurable_pi_apply none)
  refine (Auxiliary167.identified_eq L β g b.2.val b.2.property.1 r a γ).symm.trans
    ((expand L β g r a γ F hm).trans ?_)
  congr 1
  funext A
  exact (measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β)
    none).measure_preimage (part_meas b A).nullMeasurableSet

theorem mass_le_blocks (hβ : (β : ℝ≥0∞) < criticalIntensity L) (r t : Fin g.n)
    (ht : g.odd t = true) (hi : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
    (a : Fin g.n → ℕ) (γ : ℝ) :
    mass L β g r a γ (J L β g) ≤ ∑ b, block L β g t a γ b := by
  rw [reroot L β g r t, ← tsum_fintype (L := .unconditional _)]
  refine (compare hβ t ht hi a γ).trans ?_
  simp_rw [block_eq, mass]
  rw [tsum_comm (f := fun b : Index g => fun A : Tup g =>
    percolationMeasure L β (part g b A) * anchor (A t) *
      labelledWeight L g a (withCutoff L β g a γ fun _ _ _ _ => 1) (fun _ _ => false) A)]
  refine tsum_le_tsum fun A => ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (mul_le_mul_left (D_le L β A) _) _

/-- The weighted sum over cluster tuples with the odd-first weights. -/
def wsum (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (Φ : Tup g → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A : Tup g, J L β g A * anchor (A r) * (Wm L g a A * Φ A)

theorem expandΦ (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (Φ : Tup g → ℝ≥0∞) :
    exposureSum L β g r (fun ω A => ω ∈ boxJ g A) (fun ω _ _ => ω none) a
      (fun _ A _ _ => Φ A) = wsum L β g r a Φ := by
  let w (A : Tup g) := anchor (A r) * (Wm L g a A * Φ A)
  have he (ω : Env g) (A : Tup g) :
      (if ω ∈ boxJ g A ∧ (0 : Site) ∈ A r then
        labelledWeight L g a (fun _ A _ _ => Φ A) (fun _ => ω none) A /
          (A r).card else 0) = (boxJ g A).indicator (fun _ => w A) ω := by
    simp only [w, anchor, Set.indicator_apply, div_eq_mul_inv, ite_and, label_identity, Wm]
    split_ifs <;> first | rfl | exact mul_comm .. | exact (zero_mul _).symm
  unfold exposureSum wsum
  simp_rw [he]
  rw [lintegral_tsum fun A => (measurable_const.indicator (boxJ_meas A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (boxJ_meas A)]
  change _ = (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) (boxJ g A) * _ * _
  ring

theorem jo_le (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ)
    (ψ : Tup g → ℝ≥0∞) :
    exposureSum L β g r (joLaw g) (joEta g) a
      (withCutoff L β g a γ fun _ A _ _ => ψ A) ≤
    wsum L β g r a (fun A => cutoffWeight L β g γ A * ψ A) := by
  rw [← expandΦ]
  unfold exposureSum
  apply lintegral_mono
  intro ω
  refine tsum_le_tsum fun A => ?_
  by_cases ha : joLaw g ω A ∧ (0 : Site) ∈ A r
  · have hb : ω ∈ boxJ g A ∧ (0 : Site) ∈ A r :=
      ⟨(rect_iff _ _ _).mpr ⟨ha.1.1, ha.1.2.2⟩, ha.2⟩
    rw [ite_eq_left ha, ite_eq_left hb]
    exact le_of_eq (by
      change labelledWeight L g a (fun _ B _ _ => cutoffWeight L β g γ B * ψ B) _ A / _ =
        labelledWeight L g a (fun _ B _ _ => cutoffWeight L β g γ B * ψ B) _ A / _
      rw [label_identity, label_identity])
  · rw [ite_eq_right ha]
    exact zero_le

theorem leaf_prob (L : ℕ) (β : ℝ≥0) (U : Finset Site) (z : Site) (τ : ℝ≥0∞)
    (p : Finset Site → Prop) (hp : ∀ B, p B → τ ≤ (B.card : ℝ≥0∞)) :
    ∑' B : Finset Site, (if z ∈ B ∧ p B then
        percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω} else 0) ≤
      percolationMeasure L β {ω | τ ≤ ((clusterOff U ω z).encard : ℝ≥0∞)} := by
  let S : Set (Finset Site) := {B | z ∈ B ∧ p B}
  let E (B : Finset Site) : Set Config := {ω | (B : Set Site) ∈ clustersOff U ω}
  have key (B : Finset Site) (hB : z ∈ B) (ω : Config) (h : ω ∈ E B) :
      clusterOff U ω z = (B : Set Site) := by
    obtain ⟨hz, hc⟩ := off_eq h hB
    ext y
    simp only [clusterOff, Set.mem_ofPred_eq, hz, not_false_eq_true, true_and, hc]
  have hd : Pairwise (fun B B' : S => Disjoint (E B.val) (E B'.val)) := by
    intro B B' hne
    refine Set.disjoint_left.mpr fun ω h h' => hne (Subtype.ext ?_)
    exact Finset.coe_injective ((key B.val B.property.1 ω h).symm.trans
      (key B'.val B'.property.1 ω h'))
  have hs : ∑' B : Finset Site, (if z ∈ B ∧ p B then
        percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω} else 0) =
      ∑' B : S, percolationMeasure L β (E B.val) := by
    rw [tsum_subtype S (fun B => percolationMeasure L β (E B))]
    refine tsum_congr fun B => ?_
    simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, E]
  rw [hs]
  calc ∑' B : S, percolationMeasure L β (E B.val)
      = percolationMeasure L β (⋃ B : S, E B.val) :=
        (measure_iUnion hd (fun B => Auxiliary45.measurableSet_mem_clustersOff _ _)).symm
    _ ≤ _ := by
        apply measure_mono
        refine Set.iUnion_subset fun B ω h => ?_
        change τ ≤ _
        rw [key B.val B.property.1 ω h, Set.encard_coe_eq_coe_finsetCard]
        exact hp _ B.property.2

theorem wsum_leaf_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) :
    wsum L β g r a (fun A => cutoffWeight L β g γ A) = mass L β g r a γ (J L β g) := by
  have e : withCutoff L β g a γ (fun _ _ _ _ => 1) =
      fun _ B _ _ => cutoffWeight L β g γ B := by
    funext η B ℓ v
    simp only [withCutoff, mul_one]
  unfold wsum mass
  refine tsum_congr fun A => ?_
  rw [e, label_identity]
  rfl

abbrev extra (g : ContactGraph) (H E : Fin g.n) : ContactGraph :=
  ⟨g.n, g.m + 1, Fin.cons (α := fun _ => Fin g.n × Fin g.n) (H, E) g.ends, g.odd, false⟩

end
end Auxiliary1024
end Z6
