module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import Z6.Evolution.FutureVolumeSprinklingAux

/-! # Future volume sprinkling -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary53

private abbrev Site := Fin 6 → ℤ

private abbrev Sample := (Bond → Bool) × (Bond → Bool)

private def stepEvent (a w v : Site) : Set Sample :=
  if h : w ≠ a then
    {p | p.2 ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧
      v ∈ cluster p.1 w}
  else ∅

private theorem seed_edge_outside (A : Finset Site) (ω ω' : Bond → Bool)
    {x y : Site} (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) :
    seedConfig A ω ω' ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      closeAt A ω ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
  have ht : ¬ ∃ a ∈ A, a ∈ s(x,y) := by
    rintro ⟨a, ha, he⟩
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · exact hx ha
    · exact hy ha
  have htouch : ¬ ∃ a ∈ A, a = x ∨ a = y := by
    simpa only [Sym2.mem_iff] using ht
  simp [seedConfig, closeAt, htouch, Sym2.mem_iff]

private theorem seed_edge_enter (A : Finset Site) (ω ω' : Bond → Bool)
    {x y : Site} (hx : x ∉ A) (hy : y ∈ A) (hne : x ≠ y) :
    seedConfig A ω ω' ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      ω' ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
  have ht : ∃ a ∈ A, a ∈ s(x,y) := ⟨y, hy, Sym2.mem_mk_right x y⟩
  have hi : ¬ ∀ z ∈ s(x,y), z ∈ A := fun h => hx (h x (Sym2.mem_mk_left x y))
  have htouch : ∃ a ∈ A, a = x ∨ a = y := by
    simpa only [Sym2.mem_iff] using ht
  simp [seedConfig, htouch, Sym2.mem_iff, hx, hy]

private theorem seed_first_entry (A : Finset Site) (ω ω' : Bond → Bool)
    {v x : Site} (hv : v ∉ A)
    (hx : x ∈ cluster (seedConfig A ω ω') v) :
    (x ∉ A ∧ x ∈ cluster (closeAt A ω) v) ∨
    ∃ (a w : Site), a ∈ A ∧ w ∉ A ∧ ∃ h : w ≠ a,
      ω' ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧
      w ∈ cluster (closeAt A ω) v := by
  induction hx with
  | refl => exact Or.inl ⟨hv, mem_cluster_self _ _⟩
  | @tail u z _ hstep ih =>
    rcases ih with ⟨hu, hpath⟩ | hwit
    · obtain ⟨hne, hopen⟩ := hstep
      by_cases hz : z ∈ A
      · exact Or.inr ⟨z, u, hz, hu, hne,
          (seed_edge_enter A ω ω' hu hz hne) ▸ hopen, hpath⟩
      · refine Or.inl ⟨hz, hpath.tail ⟨hne, ?_⟩⟩
        exact (seed_edge_outside A ω ω' hu hz hne) ▸ hopen
    · exact Or.inr hwit

private theorem edge_prob_le (L : ℕ) (δ : ℝ≥0) {w a : Site} (h : w ≠ a) :
    percolationMeasure L δ
      {ω | ω ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true} ≤
    ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) := by
  let e : Bond := ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩
  have hm : MeasurableSet {ω : Bond → Bool | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have heq : {ω : Bond → Bool | ω e = true} = (fun ω => ω e) ⁻¹' {true} := rfl
  rw [show {ω : Bond → Bool | ω ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true} =
      {ω | ω e = true} from rfl, heq,
    ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
    percolationMeasure, Measure.infinitePi_map_eval,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change 1 - Real.exp (-((δ : ℝ) * interaction L (a - w))) ≤ _
  have hExp := Real.add_one_le_exp (-((δ : ℝ) * interaction L (a - w)))
  linarith

private theorem measure_stepEvent_le (L : ℕ) (β δ : ℝ≥0) (a w v : Site) :
    ((percolationMeasure L β).prod (percolationMeasure L δ)) (stepEvent a w v) ≤
      ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) * twoPoint L β (v - w) := by
  classical
  by_cases h : w = a
  · subst a
    simp [stepEvent, interaction]
  · simp only [stepEvent, dite_eq_left h]
    let E : Set (Bond → Bool) := {ω | v ∈ cluster ω w}
    let F : Set (Bond → Bool) :=
      {ω | ω ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true}
    have hrect : {p : Sample |
        p.2 ⟨s(w,a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧
        v ∈ cluster p.1 w} = E ×ˢ F := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, E, F]
      tauto
    rw [hrect, Measure.prod_prod, Auxiliary13.percolationMeasure_mem_cluster]
    calc
      _ ≤ twoPoint L β (v - w) *
          ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) :=
        by gcongr; exact edge_prob_le L δ h
      _ = _ := mul_comm _ _

private theorem future_join_bound_enn (L : ℕ) (βs βt : ℝ≥0)
    (A : Finset Site) (v : Site) :
    futureJoinProb L βs βt A v ≤
      (if v ∈ A then 1 else 0) +
      ∑ a ∈ A, ∑' w : Site,
        ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ) * interaction L (a - w)) *
          twoPoint L βt (v - w) := by
  classical
  let μ := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  by_cases hv : v ∈ A
  · simp only [hv, ↓reduceIte]
    have hprob : futureJoinProb L βs βt A v ≤ 1 := by
      change μ _ ≤ 1
      exact prob_le_one
    exact hprob.trans (le_add_of_nonneg_right zero_le)
  · simp only [hv, ↓reduceIte, zero_add]
    have hsubset :
        {p : Sample | ∃ a ∈ A, v ∈ cluster (seedConfig A p.1 p.2) a} ⊆
          ⋃ a : (A : Set Site), ⋃ w : Site, stepEvent a.1 w v := by
      intro p hp
      obtain ⟨a, ha, hconn⟩ := hp
      have hconn' : a ∈ cluster (seedConfig A p.1 p.2) v :=
        (mem_cluster_comm _ a v).mp hconn
      rcases seed_first_entry A p.1 p.2 hv hconn' with ⟨hna, -⟩ | ⟨b, w, hb, hw, h, he, hpath⟩
      · exact (hna ha).elim
      · apply Set.mem_iUnion.mpr
        refine ⟨⟨b, hb⟩, ?_⟩
        apply Set.mem_iUnion.mpr
        refine ⟨w, ?_⟩
        change p ∈ stepEvent b w v
        simp only [stepEvent, dite_eq_left h, Set.mem_ofPred_eq]
        exact ⟨he, (mem_cluster_comm _ v w).mp (Auxiliary13.mem_cluster_of_closeAt hpath)⟩
    calc
      futureJoinProb L βs βt A v ≤ μ (⋃ a : (A : Set Site), ⋃ w : Site,
          stepEvent a.1 w v) := measure_mono hsubset
      _ ≤ ∑' a : (A : Set Site), μ (⋃ w : Site, stepEvent a.1 w v) :=
        measure_iUnion_le _
      _ ≤ ∑' a : (A : Set Site), ∑' w : Site, μ (stepEvent a.1 w v) :=
        tsum_le_tsum fun a => measure_iUnion_le _
      _ ≤ ∑' a : (A : Set Site), ∑' w : Site,
          ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ) * interaction L (a.1 - w)) *
            twoPoint L βt (v - w) :=
        tsum_le_tsum fun a => tsum_le_tsum fun w =>
          measure_stepEvent_le L βt (βt - βs) a.1 w v
      _ = _ := by
        rw [tsum_fintype]
        exact (Finset.sum_coe_sort A (fun a : Site => ∑' w : Site,
          ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ) * interaction L (a - w)) *
            twoPoint L βt (v - w)))

private theorem interaction_le_one (L : ℕ) (w : Site) : interaction L w ≤ 1 := by
  rw [interaction_eq_ite]
  split_ifs
  · unfold entryJ
    by_cases h : rangeCount L = 0
    · simp [h]
    · have hpos : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact inv_le_one_of_one_le₀ hpos
  · exact zero_le_one

private theorem tsum_interaction_le_one (L : ℕ) (a : Site) :
    (∑' w : Site, interaction L (a - w)) ≤ 1 := by
  have h : (∑' w : Site, interaction L (a - w)) =
      ∑' w : Site, interaction L w := by
    exact (Equiv.subLeft a).tsum_eq (interaction L)
  rw [h]
  cases L with
  | zero => simp [interaction]
  | succ k =>
      rw [Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) (by omega)]

private theorem tsum_edge_weights_le (L : ℕ) (δ : ℝ≥0) (a : Site) :
    (∑' w : Site, ENNReal.ofReal ((δ : ℝ) * interaction L (a - w))) ≤
      ENNReal.ofReal (δ : ℝ) := by
  have hs : Summable fun w : Site => interaction L (a - w) :=
    (Equiv.subLeft a).summable_iff.mpr (Bridge.summable_interaction L)
  calc
    _ = ENNReal.ofReal ((δ : ℝ) * ∑' w : Site, interaction L (a - w)) := by
      rw [← tsum_mul_left]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun w => mul_nonneg (NNReal.coe_nonneg δ) (Bridge.interaction_nonneg L _))
        (hs.mul_left (δ : ℝ))).symm
    _ ≤ ENNReal.ofReal (δ : ℝ) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [tsum_interaction_le_one L a, NNReal.coe_nonneg δ]

private theorem summable_term {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (v : Site) :
    Summable fun w : Site =>
      (∑ a ∈ A, interaction L (w - a)) * (twoPoint L β (v - w)).toReal := by
  have hs : Summable fun w : Site => (twoPoint L β (v - w)).toReal :=
    (Equiv.subLeft v).summable_iff.mpr (summable_twoPoint_toReal hβ)
  refine Summable.of_norm_bounded (hs.mul_left (A.card : ℝ)) fun w => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hJ0 : 0 ≤ ∑ a ∈ A, interaction L (w - a) :=
    Finset.sum_nonneg fun a _ => Bridge.interaction_nonneg L _
  have hJ1 : (∑ a ∈ A, interaction L (w - a)) ≤ A.card := by
    calc (∑ a ∈ A, interaction L (w - a)) ≤ ∑ _a ∈ A, (1 : ℝ) := by
          exact Finset.sum_le_sum fun a _ => interaction_le_one L _
      _ = A.card := by simp
  rw [abs_of_nonneg hJ0, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hJ1 ENNReal.toReal_nonneg

private theorem step_sum_eq_real {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (δ : ℝ≥0)
    (A : Finset Site) (v : Site) :
    (∑ a ∈ A, ∑' w : Site,
      ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) * twoPoint L β (v - w)) =
      ENNReal.ofReal ((δ : ℝ) * ∑' w : Site,
        (∑ a ∈ A, interaction L (w - a)) * (twoPoint L β (v - w)).toReal) := by
  classical
  let term : Site → ℝ := fun w =>
    (∑ a ∈ A, interaction L (w - a)) * (twoPoint L β (v - w)).toReal
  have hterm : Summable term := summable_term hβ A v
  have hnonneg (w : Site) : 0 ≤ term w :=
    mul_nonneg (Finset.sum_nonneg fun a _ => Bridge.interaction_nonneg L _)
      ENNReal.toReal_nonneg
  have hsingle (a w : Site) :
      ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) * twoPoint L β (v - w) =
        ENNReal.ofReal ((δ : ℝ) *
          (interaction L (w - a) * (twoPoint L β (v - w)).toReal)) := by
    rw [← mul_assoc, ENNReal.ofReal_mul
      (mul_nonneg (NNReal.coe_nonneg δ) (Bridge.interaction_nonneg L _)),
      ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
    congr 1
    rw [← Bridge.interaction_neg L (w - a), neg_sub]
  calc
    _ = ∑ a : (A : Set Site), ∑' w : Site,
        ENNReal.ofReal ((δ : ℝ) * interaction L (a.1 - w)) * twoPoint L β (v - w) := by
          exact (Finset.sum_coe_sort A (fun a : Site => ∑' w : Site,
            ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) *
              twoPoint L β (v - w))).symm
    _ = ∑' a : (A : Set Site), ∑' w : Site,
        ENNReal.ofReal ((δ : ℝ) * interaction L (a.1 - w)) * twoPoint L β (v - w) :=
          (tsum_fintype (fun a : (A : Set Site) => ∑' w : Site,
            ENNReal.ofReal ((δ : ℝ) * interaction L (a.1 - w)) *
              twoPoint L β (v - w))).symm
    _ = ∑' w : Site, ∑' a : (A : Set Site),
        ENNReal.ofReal ((δ : ℝ) * interaction L (a.1 - w)) * twoPoint L β (v - w) :=
          tsum_comm
    _ = ∑' w : Site, ∑ a ∈ A,
        ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) * twoPoint L β (v - w) := by
          apply tsum_congr
          intro w
          rw [tsum_fintype]
          exact Finset.sum_coe_sort A (fun a : Site =>
            ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) *
              twoPoint L β (v - w))
    _ = ∑' w : Site, ENNReal.ofReal ((δ : ℝ) * term w) := by
      apply tsum_congr
      intro w
      simp_rw [hsingle]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
        mul_nonneg (NNReal.coe_nonneg δ)
          (mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg))]
      congr 1
      simp only [term, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg (NNReal.coe_nonneg δ)
        (hnonneg w)) (hterm.mul_left (δ : ℝ)), tsum_mul_left]

private theorem future_join_bound {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (v : Site) :
    let term := fun w : Site =>
      (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
    Summable term ∧
      futureJoinProb L βs βt A v ≤
        (if v ∈ A then 1 else 0) +
          ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w) := by
  dsimp
  refine ⟨summable_term hβt A v, ?_⟩
  have h := future_join_bound_enn L βs βt A v
  rw [step_sum_eq_real hβt (βt - βs) A v] at h
  simpa only [NNReal.coe_sub hst] using h

private theorem tsum_mem_indicator (A : Finset Site) :
    (∑' v : Site, if v ∈ A then (1 : ℝ≥0∞) else 0) = A.card := by
  classical
  calc
    _ = ∑' v : Site, (A : Set Site).indicator (fun _ => (1 : ℝ≥0∞)) v := by
      apply tsum_congr
      intro v
      simp [Set.indicator_apply]
    _ = ∑' v : (A : Set Site), (1 : ℝ≥0∞) :=
      (tsum_subtype (A : Set Site) (fun _ => (1 : ℝ≥0∞))).symm
    _ = A.card := by simp [tsum_fintype]

private theorem tsum_twoPoint_shift (L : ℕ) (β : ℝ≥0) (w : Site) :
    (∑' v : Site, twoPoint L β (v - w)) = susceptibility L β := by
  calc
    _ = ∑' v : Site, twoPoint L β v := (Equiv.subRight w).tsum_eq _
    _ = susceptibility L β := tsum_twoPoint L β

private theorem tsum_step_mass_le (L : ℕ) (β δ : ℝ≥0) (A : Finset Site) :
    (∑' v : Site, ∑ a ∈ A, ∑' w : Site,
      ENNReal.ofReal ((δ : ℝ) * interaction L (a - w)) * twoPoint L β (v - w)) ≤
      (A.card : ℝ≥0∞) * ENNReal.ofReal (δ : ℝ) * susceptibility L β := by
  classical
  let c : Site → Site → ℝ≥0∞ := fun a w =>
    ENNReal.ofReal ((δ : ℝ) * interaction L (a - w))
  have hsum (v : Site) :
      (∑ a ∈ A, ∑' w : Site, c a w * twoPoint L β (v - w)) =
        ∑' a : (A : Set Site), ∑' w : Site, c a.1 w * twoPoint L β (v - w) := by
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort A (fun a : Site =>
      ∑' w : Site, c a w * twoPoint L β (v - w))).symm
  calc
    _ = ∑' v : Site, ∑' a : (A : Set Site), ∑' w : Site,
        c a.1 w * twoPoint L β (v - w) := by
          apply tsum_congr
          intro v
          exact hsum v
    _ = ∑' a : (A : Set Site), ∑' v : Site, ∑' w : Site,
        c a.1 w * twoPoint L β (v - w) := tsum_comm
    _ = ∑' a : (A : Set Site), ∑' w : Site, ∑' v : Site,
        c a.1 w * twoPoint L β (v - w) := by
          apply tsum_congr
          intro a
          exact tsum_comm
    _ = ∑' a : (A : Set Site), ∑' w : Site,
        c a.1 w * susceptibility L β := by
          apply tsum_congr
          intro a
          apply tsum_congr
          intro w
          rw [ENNReal.tsum_mul_left, tsum_twoPoint_shift]
    _ = ∑' a : (A : Set Site), (∑' w : Site, c a.1 w) * susceptibility L β := by
          simp only [ENNReal.tsum_mul_right]
    _ ≤ ∑' _a : (A : Set Site), ENNReal.ofReal (δ : ℝ) * susceptibility L β := by
          apply tsum_le_tsum
          intro a
          dsimp only
          gcongr
          exact tsum_edge_weights_le L δ a.1
    _ = _ := by
          rw [tsum_fintype]
          simp [nsmul_eq_mul, mul_assoc]

private theorem tsum_futureJoin_le (L : ℕ) (βs βt : ℝ≥0) (A : Finset Site) :
    (∑' v : Site, futureJoinProb L βs βt A v) ≤
      (A.card : ℝ≥0∞) +
        (A.card : ℝ≥0∞) * ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ)) *
          susceptibility L βt := by
  classical
  calc
    _ ≤ ∑' v : Site, ((if v ∈ A then (1 : ℝ≥0∞) else 0) +
        ∑ a ∈ A, ∑' w : Site,
          ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ) * interaction L (a - w)) *
            twoPoint L βt (v - w)) :=
      tsum_le_tsum fun v => future_join_bound_enn L βs βt A v
    _ = (∑' v : Site, if v ∈ A then (1 : ℝ≥0∞) else 0) +
        (∑' v : Site, ∑ a ∈ A, ∑' w : Site,
          ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ) * interaction L (a - w)) *
            twoPoint L βt (v - w)) := tsum_add
    _ ≤ _ := by
      rw [tsum_mem_indicator A]
      gcongr
      exact tsum_step_mass_le L βt (βt - βs) A

private theorem tsum_futureJoin_lt_top {L : ℕ} {βs βt : ℝ≥0}
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑' v : Site, futureJoinProb L βs βt A v) < ⊤ := by
  have hχ := susceptibility_lt_top hβt
  apply lt_of_le_of_lt (tsum_futureJoin_le L βs βt A)
  finiteness

private theorem seed_moment_zero_eq (L : ℕ) (βs βt : ℝ≥0) (A : Finset Site) :
    seedSpatialMoment L βs βt 0 A =
      susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) ^ 2) *
        ((A.card : ℝ≥0∞) * ∑' v : Site, futureJoinProb L βs βt A v) := by
  classical
  simp only [seedSpatialMoment, pow_zero, ENNReal.ofReal_one, one_mul,
    Finset.sum_const, nsmul_eq_mul]

private theorem seed_moment_zero_lt_top {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) :
    seedSpatialMoment L βs βt 0 A < ⊤ := by
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hβt
  have hχs := susceptibility_lt_top hβs
  have hχt := susceptibility_lt_top hβt
  have hχt0 := (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne'
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hsum := tsum_futureJoin_lt_top (βs := βs) hβt A
  rw [seed_moment_zero_eq]
  finiteness

private theorem seed_moment_zero_real_le {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) :
    (seedSpatialMoment L βs βt 0 A).toReal ≤
      chiReal L βs / chiReal L βt +
        chiReal L βs * ((βt : ℝ) - βs) := by
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hβt
  have hχs : 0 < chiReal L βs := chiReal_pos (by simpa using hβs)
  have hχt : 0 < chiReal L βt := chiReal_pos (by simpa using hβt)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let X : ℝ≥0∞ := ∑' v : Site, futureJoinProb L βs βt A v
  have hX : X ≠ ⊤ := (tsum_futureJoin_lt_top (βs := βs) hβt A).ne
  have hR : (A.card : ℝ≥0∞) +
      (A.card : ℝ≥0∞) * ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ)) *
        susceptibility L βt ≠ ⊤ := by
    have hχ := susceptibility_lt_top hβt
    finiteness
  have hXle := ENNReal.toReal_mono hR (tsum_futureJoin_le L βs βt A)
  have hCardFin : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hProdFin : (A.card : ℝ≥0∞) *
      ENNReal.ofReal (((βt - βs : ℝ≥0) : ℝ)) * susceptibility L βt ≠ ⊤ := by
    have hχ := susceptibility_lt_top hβt
    finiteness
  rw [ENNReal.toReal_add hCardFin hProdFin, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hXle
  simp only [ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg (βt - βs))] at hXle
  rw [← chiReal_coe L βt] at hXle
  change X.toReal ≤ (A.card : ℝ) + (A.card : ℝ) *
    ((βt - βs : ℝ≥0) : ℝ) * chiReal L βt at hXle
  have hD : (seedSpatialMoment L βs βt 0 A).toReal =
      chiReal L βs * X.toReal / (chiReal L βt * A.card) := by
    rw [seed_moment_zero_eq]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, chiReal_coe]
    field_simp
    rfl
  rw [hD, NNReal.coe_sub hst] at *
  apply (div_le_iff₀ (mul_pos hχt hn)).2
  have hmul := mul_le_mul_of_nonneg_left hXle hχs.le
  calc
    chiReal L βs * X.toReal ≤ chiReal L βs *
        ((A.card : ℝ) + (A.card : ℝ) * ((βt : ℝ) - βs) * chiReal L βt) := hmul
    _ = (chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs)) *
        (chiReal L βt * A.card) := by
      field_simp

private theorem rooted_norm_le {L : ℕ} {βs βt : ℝ≥0} {M : ℝ}
    (hM : 0 ≤ M)
    (hD : ∀ A : Finset Site, A.Nonempty →
      (seedSpatialMoment L βs βt 0 A).toReal ≤ M) :
    eLpNorm (fun p => finLift
      (fun A => (seedSpatialMoment L βs βt 0 A).toReal) p.1)
      ⊤ (rootedLaw L βs) ≤ ENNReal.ofReal M := by
  let f : Set Site × Site → ℝ := fun p =>
    finLift (fun A => (seedSpatialMoment L βs βt 0 A).toReal) p.1
  have hf : AEStronglyMeasurable f (rootedLaw L βs) := by
    unfold rootedLaw
    exact AEStronglyMeasurable.sum_measure fun p =>
      (aestronglyMeasurable_dirac (f := f)).smul_measure _
  have hbound (p : Set Site × Site) : ‖f p‖ ≤ M := by
    classical
    unfold f finLift
    split_ifs with h
    · by_cases hA : h.toFinset.Nonempty
      · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hD _ hA
      · have he : h.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        simp [he, seedSpatialMoment, hM]
    · simpa using hM
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbound)

end Auxiliary53

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law. -/
theorem future_volume_sprinkling_of_inputs
    (h_chi_bijection : ∀ (L : ℕ) (_hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0)
    (h_flowG_flowV_bounds : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowV L β ∧ flowV L β ≤ 1)
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      let Site := Fin 6 → ℤ
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
      (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
        let term := fun w : Site =>
          (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
        Summable term ∧
        futureJoinProb L βs βt A v ≤
          (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
      (∀ A : Finset Site, A.Nonempty →
        seedSpatialMoment L βs βt 0 A < ⊤ ∧
        D βs βt A ≤ chiReal L βs / chiReal L βt +
          chiReal L βs * ((βt : ℝ) - βs)) ∧
      chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) := by
  let C : ℝ := 1 + 1 / (1 - κ)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro L hL βs βt hst hβt hrate
  have _hchi := h_chi_bijection L hL
  have hGpos : ∀ b : ℝ≥0, βs ≤ b → b ≤ βt → 0 < flowG L b := by
    intro b hsb hbt
    have hb : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hbt) hβt
    exact (h_flowG_flowV_bounds L hL b hb).1
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hβt
  have hGs1 : flowG L βs ≤ 1 := (h_flowG_flowV_bounds L hL βs hβs).2.1
  have hscalar : chiReal L βs / chiReal L βt +
      chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs := by
    by_cases hs0 : βs = 0
    · subst βs
      simpa only [NNReal.coe_zero, sub_zero, C] using
        (Auxiliary53.scalar_bound_zero hκ hβt
          (fun b hb => hGpos b bot_le hb)
          hGs1 (fun b hb => hrate b bot_le hb))
    · have hspos : 0 < βs := lt_of_le_of_ne bot_le (Ne.symm hs0)
      exact Auxiliary53.scalar_bound_pos hκ hspos hst hβt hGpos hGs1 hrate
  have hM : 0 ≤ C / flowG L βs :=
    div_nonneg hC.le (hGpos βs le_rfl hst).le
  have hDpoint : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      (seedSpatialMoment L βs βt 0 A).toReal ≤ C / flowG L βs := by
    intro A hA
    exact (Auxiliary53.seed_moment_zero_real_le hst hβt hA).trans hscalar
  dsimp only
  refine ⟨?_, ?_, hscalar, ?_⟩
  · intro A hA v
    exact Auxiliary53.future_join_bound hst hβt A v
  · intro A hA
    exact ⟨Auxiliary53.seed_moment_zero_lt_top hst hβt hA,
      Auxiliary53.seed_moment_zero_real_le hst hβt hA⟩
  · exact Auxiliary53.rooted_norm_le hM hDpoint

end Z6

end
