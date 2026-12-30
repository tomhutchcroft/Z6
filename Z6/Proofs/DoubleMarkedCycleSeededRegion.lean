module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Resolving the second mark on the seeded region -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1035

private abbrev Site := Fin 6 → ℤ
private abbrev Tuple (r : ℕ) := Fin r → Set Site

variable {L r : ℕ} {β : ℝ≥0}

-- The pointwise conclusion also covers infinite sets, even though
-- normalizedVolume sends an infinite set to zero.
private theorem volume_comparison (A H : Set Site) {lam ν : ℝ}
    (hl : 0 < lam) (hz : 0 < zetaReal L β)
    (hH : lam ^ ν ≤ normalizedVolume L β H) (hA : normalizedVolume L β A ≤ lam ^ (-ν)) :
    (A.encard : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (lam ^ (-ν - ν)) *
      (A.encard : ℝ≥0∞) * (H.encard : ℝ≥0∞) := by
  unfold normalizedVolume at hH hA
  have hp := Real.rpow_pos_of_pos hl ν
  have hc := Real.rpow_pos_of_pos hl (-ν - ν)
  by_cases ha : (A.encard : ℝ≥0∞) = ⊤
  · have hh : (H.encard : ℝ≥0∞) ≠ 0 := by
      intro h
      rw [h, ENNReal.toReal_zero, zero_div] at hH
      exact hp.not_ge hH
    rw [ha, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', ENNReal.top_mul hh]
    exact le_top
  have h : (A.encard : ℝ≥0∞).toReal ≤ lam ^ (-ν - ν) * (H.encard : ℝ≥0∞).toReal := by
    calc
      _ ≤ lam ^ (-ν) * zetaReal L β := (div_le_iff₀ hz).mp hA
      _ = lam ^ (-ν - ν) * (lam ^ ν * zetaReal L β) := by
        rw [← mul_assoc, ← Real.rpow_add hl, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hz).mp hH) hc.le
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_mul hc.le] at h'
  rw [sq, mul_right_comm]
  exact mul_le_mul' (h'.trans (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le)) le_rfl

private theorem pair_marks (q : Tuple r) (i k : Fin r) :
    (∏ j, ((q j).encard : ℝ≥0∞) ^ markVector [i, k] j) =
      ((q i).encard : ℝ≥0∞) * ((q k).encard : ℝ≥0∞) := by
  have h (a : Fin r) : (∏ j, ((q j).encard : ℝ≥0∞) ^ (if a = j then 1 else 0 : ℕ)) =
      ((q a).encard : ℝ≥0∞) := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [markVector, List.count_cons, List.count_nil, zero_add, beq_iff_eq, pow_add,
    Finset.prod_mul_distrib, h]
  exact mul_comm _ _

private theorem union_bound {ι : Type} [Fintype ι] (q : ι → Set Site) :
    ((⋃ i, q i).encard : ℝ≥0∞) ≤ ∑ i, ((q i).encard : ℝ≥0∞) := by
  exact (ENat.toENNReal_mono (Set.encard_iUnion_le_of_fintype q)).trans_eq
    (map_sum ENat.toENNRealRingHom (fun i => (q i).encard) Finset.univ)

variable [NeZero r]

-- Below criticality, index by finite shapes and test the tuple event for each one.
private theorem row_measurable (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Tuple r → ℝ≥0∞) :
    AEMeasurable (fun ω => (∑' p : cycleTuples r ω (cluster ω 0), f p.val) /
      ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
  let sets (p : Fin r → Finset Site) : Tuple r := fun i => p i
  let event (p : Fin r → Finset Site) := {ω | sets p ∈ cycleTuples r ω (cluster ω 0)}
  have hm (p) : MeasurableSet (event p) := by
    have hc (B : Set Site) : MeasurableSet {ω | B ∈ clusters ω} := by
      rw [show {ω | B ∈ clusters ω} = ⋃ x : Site, {ω | cluster ω x = B} by
        ext ω
        simp [clusters]]
      exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
    rw [show event p = ((⋂ i, {ω | sets p i ∈ clusters ω}) ∩
        ({_ω | Function.Injective (sets p)} ∩ {ω | cluster ω 0 = sets p 0})) by
      ext ω
      simp [event, cycleTuples, eq_comm]]
    exact (MeasurableSet.iInter fun i => hc (sets p i)).inter
      ((MeasurableSet.const _).inter (measurableSet_cluster_eq 0 _))
  have hm' : Measurable (fun ω => ∑' p, (event p).indicator (fun _ => f (sets p)) ω) :=
    Measurable.tsum fun p => measurable_const.indicator (hm p)
  refine AEMeasurable.congr (hm'.div measurable_encard_cluster).aemeasurable ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  let S := {p | sets p ∈ cycleTuples r ω (cluster ω 0)}
  let e : S → cycleTuples r ω (cluster ω 0) := fun p => ⟨sets p.val, p.property⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (funext fun j =>
      Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) j)), ?_⟩
    rintro ⟨A, hA⟩
    have hf (j) : (A j).Finite := by
      obtain ⟨x, hx⟩ := hA.1 j
      rw [← hx]
      exact hω x
    choose X hX using fun j => (hf j).exists_finset_coe
    have h : sets X = A := funext hX
    exact ⟨⟨X, by change sets X ∈ cycleTuples r ω (cluster ω 0); rwa [h]⟩, Subtype.ext h⟩
  rw [Pi.div_apply]
  congr 1
  rw [← (Equiv.ofBijective e he).tsum_eq]
  change _ = ∑' p : S, f (sets p.val)
  rw [tsum_subtype S (fun p => f (sets p))]
  refine tsum_congr fun p => ?_
  by_cases hp : sets p ∈ cycleTuples r ω (cluster ω 0) <;> simp [event, S, hp]

-- Push the pointwise comparison through the tuple sum and the root average.
private theorem bracket_bound {ι : Type} [Fintype ι]
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (D c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Tuple r → ℝ≥0∞) (g : ι → Tuple r → ℝ≥0∞)
    (h : ∀ q, f q ≤ c * ∑ i, g i q) :
    rootBracket L β (fun ω A => ∑' p : cycleTuples r ω A, f p.val) / D ≤
      c * ∑ i, rootBracket L β (fun ω A => ∑' p : cycleTuples r ω A, g i p.val) / D := by
  unfold rootBracket
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul' _ le_rfl
  have hm := fun i => row_measurable hb (g i)
  simp only [div_eq_mul_inv] at hm
  rw [← lintegral_finsetSum' Finset.univ (fun i _ => hm i), ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  have hsum := tsum_le_tsum fun p : cycleTuples r ω (cluster ω 0) => h p.val
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] at hsum
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul' hsum le_rfl

-- Resolving the union uses only subadditivity of cardinality. No disjointness
-- assumption on the sets is needed in this comparison.
private theorem split_tuple (L : ℕ) (q : Tuple r) (c : ℝ≥0∞) (s t : Prop)
    [Decidable s] [Decidable t]
    (h : t → ((q 0).encard : ℝ≥0∞) ^ 2 ≤ c * ((q 0).encard : ℝ≥0∞) *
      ((⋃ j : {j : Fin r // j ≠ 0}, q j).encard : ℝ≥0∞)) :
    cycleWeight L q * (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, 0] i) *
        (if s ∧ t then 1 else 0) ≤
      c * ∑ j : {j : Fin r // j ≠ 0}, cycleWeight L q *
        (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, j.val] i) * (if s then 1 else 0) := by
  by_cases hst : s ∧ t
  · simp only [ite_eq_left hst, ite_eq_left hst.1, mul_one, pair_marks, ← Finset.mul_sum]
    rw [← sq, mul_left_comm c, ← mul_assoc c]
    exact mul_le_mul' le_rfl ((h hst.2).trans
      (mul_le_mul' le_rfl (union_bound fun j : {j : Fin r // j ≠ 0} => q j)))
  · rw [ite_eq_right hst, mul_zero]
    exact zero_le

private theorem scale_seeded {ι : Type} [Fintype ι] {lam γ C : ℝ}
    (hl : 0 < lam) (f : ι → ℝ≥0∞)
    (h : ∀ i, f i ≤ ENNReal.ofReal (C * lam ^ (γ / 16))) :
    ENNReal.ofReal (lam ^ (-(γ / 64) - γ / 64)) * ∑ i, f i ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * C * lam ^ (γ / 32)) := by
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show γ / 32 = (-(γ / 64) - γ / 64) + γ / 16 by ring, Real.rpow_add hl]
  ring

end Auxiliary1035

open Auxiliary1035

end Z6
