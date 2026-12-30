module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Bridge.Law
import Z6.Foundations.Brackets
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Spatial.PivotalPathSwitchingAux
import PercLib.Percolation.Bond.ClusterLaw

/-!
# Seed exposure form of the closure functional: the seed side

Domain Markov property for events determined by the bonds touching the seed, and the left side of
the closure functional as one integral over a single configuration.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace ClockClosureCutCycleIdentification

theorem b1a_closeAt_det (F : Finset Site) (ω ω' : PercLib.Percolation.Bond.Config Site)
    (h : ∀ a ∉ F, ∀ b ∉ F, (s(a, b) ∈ ω ↔ s(a, b) ∈ ω')) :
    closeAt F (Bridge.toBondConfig ω) = closeAt F (Bridge.toBondConfig ω') := by
  classical
  funext e
  by_cases ht : ∃ a ∈ F, a ∈ e.1
  · simp only [closeAt, ht, ite_true]
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∉ F := fun ha => ht ⟨a, ha, Sym2.mem_mk_left a b⟩
      have hb : b ∉ F := fun hb => ht ⟨b, hb, Sym2.mem_mk_right a b⟩
      simp only [closeAt, ht, ite_false]
      apply Bool.eq_iff_iff.mpr
      simpa only [Bridge.toBondConfig_apply] using h a ha b hb

/-- Domain Markov property for an event determined by the bonds touching `F`. -/
theorem b1a_cond (L : ℕ) (β : ℝ≥0) (F : Finset Site) {S : Set (Bond → Bool)}
    (hS : MeasurableSet S)
    (hSd : ∀ ω ω' : Bond → Bool, (∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) →
      (ω ∈ S ↔ ω' ∈ S))
    {E : Set (Bond → Bool)} (hE : MeasurableSet E) :
    percolationMeasure L β (S ∩ closeAt F ⁻¹' E) =
      percolationMeasure L β S * percolationMeasure L β (closeAt F ⁻¹' E) := by
  classical
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β
  let A' : Set (PercLib.Percolation.Bond.Config Site) := Bridge.toBondConfig ⁻¹' S
  let B : Set (PercLib.Percolation.Bond.Config Site) :=
    Bridge.toBondConfig ⁻¹' (closeAt F ⁻¹' E)
  have hA' : MeasurableSet A' := hS.preimage Bridge.measurable_toBondConfig
  have hB : MeasurableSet B := (hE.preimage (measurable_closeAt F)).preimage
    Bridge.measurable_toBondConfig
  have hEd : ∀ ω, ω ∈ A' ↔ ω ∩ {e | ∃ v ∈ e, v ∈ F} ∈ A' := by
    intro ω
    refine hSd _ _ fun e he => ?_
    obtain ⟨a, haF, hae⟩ := he
    have hm : e.1 ∈ {e : Sym2 Site | ∃ v ∈ e, v ∈ F} := ⟨a, hae, haF⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bridge.toBondConfig_apply, Set.mem_inter_iff, hm, and_true]
  have hFd : ∀ ω, ω ∈ B ↔ ω ∩ {e | ∀ v ∈ e, v ∉ F} ∈ B := by
    intro ω
    change closeAt F (Bridge.toBondConfig ω) ∈ E ↔
      closeAt F (Bridge.toBondConfig (ω ∩ {e | ∀ v ∈ e, v ∉ F})) ∈ E
    rw [b1a_closeAt_det F ω (ω ∩ {e | ∀ v ∈ e, v ∉ F}) ?_]
    intro a ha b hb
    have : s(a, b) ∈ {e : Sym2 Site | ∀ v ∈ e, v ∉ F} := by
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ha
      · exact hb
    simp [this]
  have h := PercLib.Probability.prodBernoulli_inter_of_determined_inter q
    {e | ∃ v ∈ e, v ∈ F} {e | ∀ v ∈ e, v ∉ F}
    (Set.disjoint_left.2 fun e ⟨v, hv, hvC⟩ he => he v hv hvC) hA' hB hEd hFd
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
      (hS.inter (hE.preimage (measurable_closeAt F))),
    Measure.map_apply Bridge.measurable_toBondConfig hS,
    Measure.map_apply Bridge.measurable_toBondConfig (hE.preimage (measurable_closeAt F))]
  exact h

/-- Integral form of the domain Markov property. -/
theorem b1a_lint_cond (L : ℕ) (β : ℝ≥0) (F : Finset Site) {S : Set (Bond → Bool)}
    (hS : MeasurableSet S)
    (hSd : ∀ ω ω' : Bond → Bool, (∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) →
      (ω ∈ S ↔ ω' ∈ S))
    (f : (Bond → Bool) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (closeAt F ω) * S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β) =
      (∫⁻ ω, f (closeAt F ω) ∂percolationMeasure L β) * percolationMeasure L β S := by
  let M : MeasurableSpace (Bond → Bool) :=
    MeasurableSpace.comap (closeAt F) MeasurableSpace.pi
  have hM : M ≤ MeasurableSpace.pi := (measurable_closeAt F).comap_le
  have hind : ProbabilityTheory.IndepSets {s | MeasurableSet[M] s} {S}
      (percolationMeasure L β) := by
    rw [ProbabilityTheory.IndepSets_iff]
    intro s t hs ht
    have ht' : t = S := by simpa using ht
    subst t
    rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨E, hE, rfl⟩
    rw [Set.inter_comm, b1a_cond L β F hS hSd hE, mul_comm]
  have hmf : Measurable[M] (fun ω => f (closeAt F ω)) := hf.comp (comap_measurable (closeAt F))
  have h := ProbabilityTheory.lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator
    hM 1 hS hind hmf
  have hone : (∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β) =
      percolationMeasure L β S := by
    have heq : (fun _ : Bond → Bool => (1 : ℝ≥0∞)) = (1 : (Bond → Bool) → ℝ≥0∞) := rfl
    rw [heq]
    exact lintegral_indicator_one hS
  rw [hone] at h
  exact h

/-- A cluster contained in `F` is determined by the bonds touching `F`. -/
theorem b1a_clAgree {F : Finset Site} {η η' : Bond → Bool} {b : Site}
    (hag : ∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → η e = η' e)
    (hsub : cluster η b ⊆ (F : Set Site)) : cluster η' b = cluster η b := by
  have h1 : ∀ y, Relation.ReflTransGen (fun a c => ∃ h : a ≠ c,
      η' ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) b y → y ∈ cluster η b := by
    intro y hy
    induction hy with
    | refl => exact mem_cluster_self η b
    | @tail u w _ hbc ih =>
      obtain ⟨hne, hb'⟩ := hbc
      have hm : ∃ a ∈ F, a ∈ (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond).1 :=
        ⟨u, hsub ih, Sym2.mem_mk_left u w⟩
      exact Relation.ReflTransGen.tail ih ⟨hne, by rw [hag _ hm]; exact hb'⟩
  have h2 : ∀ y, Relation.ReflTransGen (fun a c => ∃ h : a ≠ c,
      η ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) b y → Relation.ReflTransGen
      (fun a c => ∃ h : a ≠ c, η' ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) b y := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w hab hbc ih =>
      obtain ⟨hne, hb'⟩ := hbc
      have hm : ∃ a ∈ F, a ∈ (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond).1 :=
        ⟨u, hsub hab, Sym2.mem_mk_left u w⟩
      exact Relation.ReflTransGen.tail ih ⟨hne, by rw [← hag _ hm]; exact hb'⟩
  ext y
  exact ⟨fun hy => h1 y hy, fun hy => h2 y hy⟩

theorem b1a_meets_of_mem_toBonds {F : Finset Site} {e : Bond}
    (he : e ∈ TreeWitnesses.toBonds F.sym2) : ∃ a ∈ F, a ∈ e.1 := by
  rcases e with ⟨e, hd⟩
  induction e using Sym2.ind with
  | _ u w =>
    rw [TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff] at he
    exact ⟨u, he u (Sym2.mem_mk_left u w), Sym2.mem_mk_left u w⟩

theorem b1a_update_agree {F : Finset Site} {ω ω' : Bond → Bool}
    (hag : ∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) (e : Bond) :
    ∀ e' : Bond, (∃ a ∈ F, a ∈ e'.1) →
      Function.update ω e false e' = Function.update ω' e false e' := by
  intro e' he'
  by_cases h : e' = e
  · subst h; simp
  · simp only [Function.update_of_ne h]
    exact hag e' he'

theorem b1a_piv_fwd {F : Finset Site} {ω ω' : Bond → Bool}
    (hag : ∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) (hω : cluster ω 0 = (F : Set Site))
    {b c : Site} (hb : b ∈ F) {e : Bond} (he : e ∈ pivotalBonds ω b c) :
    e ∈ pivotalBonds ω' b c := by
  have hb0 : b ∈ cluster ω 0 := hω ▸ hb
  have hcb : cluster ω b = (F : Set Site) := (cluster_eq_of_mem hb0).trans hω
  obtain ⟨h1, h2, h3⟩ := he
  have hm : ∃ a ∈ F, a ∈ e.1 := by
    by_contra hnm
    apply h3
    have hag2 : ∀ e' : Bond, (∃ a ∈ F, a ∈ e'.1) → ω e' = Function.update ω e false e' := by
      intro e' he'
      have : e' ≠ e := fun h => hnm (h ▸ he')
      simp [Function.update_of_ne this]
    have := (Auxiliary59.cluster_eq_of_agree_touching F b hb ω _ hag2).1 hcb
    rw [this]
    rwa [hcb] at h2
  have hcb' : cluster ω' b = cluster ω b :=
    b1a_clAgree hag (by rw [hcb])
  refine ⟨(hag e hm) ▸ h1, by rw [hcb']; exact h2, ?_⟩
  have hup : cluster (Function.update ω' e false) b = cluster (Function.update ω e false) b :=
    b1a_clAgree (fun e' he' => b1a_update_agree hag e e' he')
      (by
        rw [← hcb]
        exact cluster_mono (fun e' => by
          by_cases h : e' = e
          · subst h; simp
          · simp [Function.update_of_ne h]) b)
  rw [hup]
  exact h3

theorem b1a_piv_eq {F : Finset Site} {ω ω' : Bond → Bool}
    (hag : ∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) (hω : cluster ω 0 = (F : Set Site))
    {b c : Site} (hb : b ∈ F) : pivotalDist ω b c = pivotalDist ω' b c := by
  have h0 : (0 : Site) ∈ F := by
    have := mem_cluster_self ω 0
    rw [hω] at this
    exact_mod_cast this
  have hω' : cluster ω' 0 = (F : Set Site) :=
    (Auxiliary59.cluster_eq_of_agree_touching F 0 h0 ω ω' hag).1 hω
  unfold pivotalDist
  congr 1
  ext e
  exact ⟨b1a_piv_fwd hag hω hb, b1a_piv_fwd (fun e he => (hag e he).symm) hω' hb⟩

/-- The seed event: root cluster `F`, internal open set `E`, clock `N`. -/
def b1a_S (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) : Set (Bond → Bool) :=
  {ω | cluster ω 0 = (F : Set Site) ∧
    (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧ pivotalDist ω b c = N}

theorem b1a_S_det (F : Finset Site) (E : Finset Bond) {b c : Site} (hb : b ∈ F) (N : ℕ)
    (ω ω' : Bond → Bool) (hag : ∀ e : Bond, (∃ a ∈ F, a ∈ e.1) → ω e = ω' e) :
    ω ∈ b1a_S F E b c N → ω' ∈ b1a_S F E b c N := by
  rintro ⟨h1, h2, h3⟩
  have h0 : (0 : Site) ∈ F := by
    have := mem_cluster_self ω 0
    rw [h1] at this
    exact_mod_cast this
  refine ⟨(Auxiliary59.cluster_eq_of_agree_touching F 0 h0 ω ω' hag).1 h1, ?_, ?_⟩
  · rw [← h2]
    refine Finset.filter_congr fun e he => ?_
    rw [hag e (b1a_meets_of_mem_toBonds he)]
  · rw [← b1a_piv_eq hag h1 hb]; exact h3

theorem b1a_meas_filter (F : Finset Site) (E : Finset Bond) :
    MeasurableSet {cfg : Bond → Bool |
      (TreeWitnesses.toBonds F.sym2).filter (fun e => cfg e = true) = E} := by
  classical
  have : {cfg : Bond → Bool | (TreeWitnesses.toBonds F.sym2).filter (fun e => cfg e = true) = E}
      = ⋂ e : Bond, {cfg | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ cfg e = true) ↔ e ∈ E} := by
    ext cfg
    simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun e => ?_
  have hs : MeasurableSet {cfg : Bond → Bool | cfg e = true} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have hs' : MeasurableSet {cfg : Bond → Bool | cfg e = false} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  by_cases h1 : e ∈ TreeWitnesses.toBonds F.sym2 <;> by_cases h2 : e ∈ E <;> simp [h1, h2]
  · exact measurableSet_setOfPred.mp hs
  · exact measurableSet_setOfPred.mp hs'

theorem b1a_meas_G (F : Finset Site) (b c : Site) (G : Finset Bond → ℕ → ℝ≥0∞) :
    Measurable fun cfg : Bond → Bool =>
      G ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true) (pivotalDist cfg b c) := by
  classical
  let _ : MeasurableSpace (Finset Bond) := ⊤
  have _ : MeasurableSingletonClass (Finset Bond) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h : Measurable fun cfg : Bond → Bool =>
      ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true, pivotalDist cfg b c) := by
    refine measurable_to_countable' fun p => ?_
    have : (fun cfg : Bond → Bool => ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true,
        pivotalDist cfg b c)) ⁻¹' {p} = {cfg | (TreeWitnesses.toBonds F.sym2).filter
          (fun e => cfg e = true) = p.1} ∩ {cfg | pivotalDist cfg b c = p.2} := by
      ext cfg
      simp [Prod.ext_iff]
    rw [this]
    exact (b1a_meas_filter F p.1).inter
      ((Auxiliary107.pivotalDist_measurable b c) (measurableSet_singleton p.2))
  exact (measurable_of_countable (fun p : Finset Bond × ℕ => G p.1 p.2)).comp h

theorem b1a_S_meas (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    MeasurableSet (b1a_S F E b c N) :=
  (measurableSet_cluster_eq (0 : Site) (F : Set Site)).inter
    ((b1a_meas_filter F E).inter ((Auxiliary107.pivotalDist_measurable b c) (measurableSet_singleton N)))

open Classical in
/-- Cluster weight of the closing cluster at a mark pair. -/
noncomputable def b1a_Psi (x y : Site) (η : Bond → Bool) : ℝ≥0∞ :=
  if y ∈ cluster η x then ((cluster η x).encard : ℝ≥0∞) ^ 2 else 0

theorem b1a_Psi_meas (x y : Site) : Measurable (b1a_Psi x y) := by
  classical
  have hc : MeasurableSet {ω : Bond → Bool | y ∈ cluster ω x} :=
    Bridge.measurable_cluster x (measurableSet_mem y)
  have : Measurable fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞) ^ 2 :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const 2
  exact Measurable.ite hc this measurable_const

/-- The exterior weight of a configuration, summed over the two roots off `F`. -/
noncomputable def b1a_Wc (L : ℕ) (F : Finset Site) (b c : Site) (η : Bond → Bool) :
    ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      b1a_Psi x.val y.val η

theorem b1a_Wc_meas (L : ℕ) (F : Finset Site) (b c : Site) : Measurable (b1a_Wc L F b c) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_const.mul (b1a_Psi_meas _ _)

theorem b1a_Wc_closeAt (L : ℕ) {F : Finset Site} {ω : Bond → Bool}
    (hω : cluster ω 0 = (F : Set Site)) (b c : Site) :
    b1a_Wc L F b c (closeAt F ω) = b1a_Wc L F b c ω := by
  unfold b1a_Wc
  refine tsum_congr fun x => tsum_congr fun y => ?_
  have hcl : cluster (closeAt F ω) x.val = cluster ω x.val :=
    Auxiliary530.cluster_closeAt_eq_of_disjoint fun u hu =>
      Auxiliary49.cluster_disjoint_of_root_cluster_eq ω F hω x.2 hu
  simp only [b1a_Psi]
  rw [hcl]

theorem b1a_weight_eq (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) :
    (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        ∫⁻ w in {w | y.val ∈ clusterOff F w x}, ((clusterOff F w x).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β) =
      ∫⁻ w, b1a_Wc L F b c (closeAt F w) ∂percolationMeasure L β := by
  classical
  have hm (x y : {x : Site // x ∉ F}) : Measurable fun w : Bond → Bool =>
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        b1a_Psi x.val y.val (closeAt F w) :=
    measurable_const.mul ((b1a_Psi_meas _ _).comp (measurable_closeAt F))
  unfold b1a_Wc
  rw [lintegral_tsum fun x => (Measurable.tsum fun y => hm x y).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum fun y => (hm x y).aemeasurable]
  refine tsum_congr fun y => ?_
  have hmeas : Measurable fun a : Bond → Bool => b1a_Psi x.val y.val (closeAt F a) :=
    (b1a_Psi_meas _ _).comp (measurable_closeAt F)
  rw [lintegral_const_mul _ hmeas]
  congr 1
  have hset : {w : Bond → Bool | y.val ∈ clusterOff F w x.val} =
      {w | y.val ∈ cluster (closeAt F w) x.val} := by
    ext w
    simp [clusterOff, x.2]
  have hS : MeasurableSet {w : Bond → Bool | y.val ∈ clusterOff F w x.val} := by
    rw [hset]
    exact (Bridge.measurable_cluster x.val (measurableSet_mem y.val)).preimage
      (measurable_closeAt F)
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun w => ?_
  by_cases h : y.val ∈ clusterOff F w x.val
  · have hw : w ∈ {w : Bond → Bool | y.val ∈ clusterOff F w x.val} := h
    have h' : y.val ∈ cluster (closeAt F w) x.val := h.2
    have hcl : clusterOff F w x.val = cluster (closeAt F w) x.val := by
      ext z; simp [clusterOff, x.2]
    rw [Set.indicator_of_mem hw]
    unfold b1a_Psi
    simp only [h', ↓reduceIte]
    rw [hcl]
  · have hw : w ∉ {w : Bond → Bool | y.val ∈ clusterOff F w x.val} := h
    have h' : y.val ∉ cluster (closeAt F w) x.val := fun h'' => h ⟨x.2, h''⟩
    rw [Set.indicator_of_notMem hw]
    unfold b1a_Psi
    simp only [h', ↓reduceIte]

theorem b1a_smass (L : ℕ) (β : ℝ≥0) (F : Finset Site) (E : Finset Bond) (b c : Site)
    (N : ℕ) : F18.seedClockMass L β F E b c N =
      (F.card : ℝ≥0∞)⁻¹ * percolationMeasure L β (b1a_S F E b c N) := by
  classical
  unfold F18.seedClockMass rootBracket
  have h : ∀ ω : Bond → Bool, finLift (fun K : Finset Site =>
      if K = F ∧ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
        pivotalDist ω b c = N then (1 : ℝ≥0∞) else 0) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞) =
      (b1a_S F E b c N).indicator (fun _ => (F.card : ℝ≥0∞)⁻¹) ω := by
    intro ω
    by_cases hω : ω ∈ b1a_S F E b c N
    · obtain ⟨h1, h2, h3⟩ := hω
      rw [Set.indicator_of_mem (show ω ∈ b1a_S F E b c N from ⟨h1, h2, h3⟩), h1, finLift_coe]
      simp [h2, h3, Set.encard_coe_eq_coe_finsetCard]
    · rw [Set.indicator_of_notMem hω]
      by_cases hfin : (cluster ω 0).Finite
      · have : ¬ (hfin.toFinset = F ∧
            (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
              pivotalDist ω b c = N) := fun ⟨a, b', c'⟩ =>
          hω ⟨by rw [← Set.Finite.coe_toFinset hfin, a], b', c'⟩
        simp [finLift, hfin, this]
      · simp [finLift, hfin]
  rw [lintegral_congr h, lintegral_indicator_const (b1a_S_meas F E b c N), mul_comm]

theorem b1a_term (L : ℕ) (β : ℝ≥0) (F : Finset Site) (E : Finset Bond) {b : Site}
    (hb : b ∈ F) (c : Site) (N : ℕ) (g : ℝ≥0∞) :
    F18.seedClockMass L β F E b c N * (∫⁻ w, b1a_Wc L F b c (closeAt F w) ∂percolationMeasure L β)
        * g =
      ∫⁻ ω, (b1a_S F E b c N).indicator
        (fun ω => (F.card : ℝ≥0∞)⁻¹ * b1a_Wc L F b c ω * g) ω ∂percolationMeasure L β := by
  have hS := b1a_S_meas F E b c N
  have hd := b1a_S_det F E hb (c := c) N
  have key := b1a_lint_cond L β F hS
    (fun ω ω' h => ⟨hd ω ω' h, hd ω' ω fun e he => (h e he).symm⟩) _ (b1a_Wc_meas L F b c)
  have hpt : ∀ ω, (b1a_S F E b c N).indicator
      (fun ω => (F.card : ℝ≥0∞)⁻¹ * b1a_Wc L F b c ω * g) ω =
      (F.card : ℝ≥0∞)⁻¹ * g * (b1a_Wc L F b c (closeAt F ω) *
        (b1a_S F E b c N).indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    intro ω
    by_cases h : ω ∈ b1a_S F E b c N
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, b1a_Wc_closeAt L h.1]
      ring
    · simp [Set.indicator_of_notMem h]
  have hmeas : Measurable fun ω : Bond → Bool => b1a_Wc L F b c (closeAt F ω) *
      (b1a_S F E b c N).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    ((b1a_Wc_meas L F b c).comp (measurable_closeAt F)).mul (measurable_const.indicator hS)
  rw [lintegral_congr hpt, lintegral_const_mul _ hmeas, key, b1a_smass]
  ring

open Classical in
/-- The common integrand: the seed cluster `F` with its exterior weight. -/
noncomputable def b1a_Theta (L : ℕ)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (F : Finset Site) (b c : Site)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  {ω : Bond → Bool | cluster ω 0 = (F : Set Site)}.indicator
    (fun ω => (F.card : ℝ≥0∞)⁻¹ * b1a_Wc L F b c ω *
      G F ((TreeWitnesses.toBonds F.sym2).filter fun e => ω e = true) b c
        (pivotalDist ω b c)) ω

theorem b1a_Theta_meas (L : ℕ)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (F : Finset Site) (b c : Site) :
    Measurable (b1a_Theta L G F b c) :=
  ((measurable_const.mul (b1a_Wc_meas L F b c)).mul
    (b1a_meas_G F b c (fun E N => G F E b c N))).indicator (measurableSet_cluster_eq 0 _)

theorem b1a_sumEN (L : ℕ) (β : ℝ≥0)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (F : Finset Site) {b : Site}
    (hb : b ∈ F) (c : Site) :
    (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N : ℕ,
      F18.seedClockMass L β F E b c N *
        (∫⁻ w, b1a_Wc L F b c (closeAt F w) ∂percolationMeasure L β) * G F E b c N) =
      ∫⁻ ω, b1a_Theta L G F b c ω ∂percolationMeasure L β := by
  have hm (E : Finset Bond) (N : ℕ) : Measurable ((b1a_S F E b c N).indicator
      (fun ω => (F.card : ℝ≥0∞)⁻¹ * b1a_Wc L F b c ω * G F E b c N)) :=
    ((measurable_const.mul (b1a_Wc_meas L F b c)).mul measurable_const).indicator
      (b1a_S_meas F E b c N)
  simp only [b1a_term L β F _ hb c]
  rw [Finset.sum_congr rfl fun E _ => (lintegral_tsum fun N => (hm E N).aemeasurable).symm,
    ← lintegral_finsetSum _ fun E _ => Measurable.tsum fun N => hm E N]
  refine lintegral_congr fun ω => ?_
  by_cases hK : cluster ω 0 = (F : Set Site)
  · set E0 := (TreeWitnesses.toBonds F.sym2).filter fun e => ω e = true with hE0
    set N0 := pivotalDist ω b c with hN0
    have hmem : E0 ∈ (TreeWitnesses.toBonds F.sym2).powerset :=
      Finset.mem_powerset.2 (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem E0 hmem]
    · rw [tsum_eq_single N0]
      · unfold b1a_Theta
        rw [Set.indicator_of_mem (show ω ∈ b1a_S F E0 b c N0 from ⟨hK, rfl, rfl⟩),
          Set.indicator_of_mem (show ω ∈ {ω : Bond → Bool | cluster ω 0 = (F : Set Site)} from hK)]
      · intro N hN
        exact Set.indicator_of_notMem (fun h : ω ∈ b1a_S F E0 b c N => hN h.2.2.symm) _
    · intro E _ hE
      exact (tsum_congr fun N => Set.indicator_of_notMem
        (fun h : ω ∈ b1a_S F E b c N => hE h.2.1.symm) _).trans tsum_zero
  · unfold b1a_Theta
    rw [Set.indicator_of_notMem (show ω ∉ {ω : Bond → Bool | cluster ω 0 = (F : Set Site)} from hK)]
    refine Finset.sum_eq_zero fun E _ => ?_
    refine (tsum_congr fun N => Set.indicator_of_notMem (fun h : ω ∈ b1a_S F E b c N => hK h.1) _).trans tsum_zero

theorem b1a_lhs (L : ℕ) (β : ℝ≥0)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    (∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
      ∑' N : ℕ, F18.seedClockMass L β F E b c N *
        (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            ∫⁻ w in {w | y.val ∈ clusterOff F w x}, ((clusterOff F w x).encard : ℝ≥0∞) ^ 2
              ∂percolationMeasure L β) * G F E b c N) =
      ∫⁻ ω, ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c ω
        ∂percolationMeasure L β := by
  simp only [b1a_weight_eq]
  rw [lintegral_tsum fun F => (Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun c _ => b1a_Theta_meas L G F b c).aemeasurable]
  refine tsum_congr fun F => ?_
  rw [lintegral_finsetSum _ fun b _ =>
    Finset.measurable_sum _ fun c _ => b1a_Theta_meas L G F b c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [lintegral_finsetSum _ fun c _ => b1a_Theta_meas L G F b c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => b1a_sumEN L β G F hb c

end ClockClosureCutCycleIdentification
end Z6
