module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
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
namespace Auxiliary2486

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

end Auxiliary2486

open Auxiliary2486

set_option linter.unusedVariables false in
/-- Resolving one mark into the cut pieces gives one summand for each position different from the
doubly marked position. -/
theorem double_marked_cycle_seeded_region_of_inputs_v2
    (h_small_cluster_seeded_cycle_and_path : ∀ (r n : ℕ) (inst : NeZero r)
    (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let lam := flowLambda L β
        let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          if ∃ i, normalizedVolume L β (q i) < lam ^ γ then 1 else 0
        let bound (d : ℕ) := ENNReal.ofReal (C * lam ^ (γ / (if d = 2 then 16 else 32)))
        (∀ a : Fin r → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycle a small ≤ bound d) ∧
        (∀ a : Fin (n + 1) → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
          rawPath a < ⊤ ∧ path n a small ≤ bound d))
    (r : ℕ) [NeZero r] (hr : 6 ≤ r)
    (he : Even r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let lam := flowLambda L β
        let ν := γ / 64
        let H := fun q : Fin r → Set (Fin 6 → ℤ) => ⋃ j : {j : Fin r // j ≠ 0}, q j
        let region := fun q : Fin r → Set (Fin 6 → ℤ) =>
          lam ^ ν ≤ normalizedVolume L β (H q) ∧ normalizedVolume L β (q 0) ≤ lam ^ (-ν)
        let small := fun q : Fin r → Set (Fin 6 → ℤ) => ∃ j, normalizedVolume L β (q j) < lam ^ γ
        let seeded := ∑ j : {j : Fin r // j ≠ 0},
          cycle (markVector [0, j.val])
            (fun q => if small q then 1 else 0)
        (∀ q, region q → ((q 0).encard : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (lam ^ (-ν - ν)) *
          ((q 0).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞)) ∧
        cycle (markVector [0, 0]) (fun q => if small q ∧ region q then 1 else 0) ≤
          ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ∧
        ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ≤ ENNReal.ofReal (C * lam ^ (γ / 32)) := by
  obtain ⟨C, hC, N, hN⟩ := h_small_cluster_seeded_cycle_and_path r 1 inferInstance
    (by omega) le_rfl γ hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁
  have hcard : 0 < Fintype.card {j : Fin r // j ≠ 0} := by
    refine Fintype.card_pos_iff.mpr ⟨⟨⟨1, by omega⟩, ?_⟩⟩
    intro e
    exact Nat.one_ne_zero (congrArg Fin.val e)
  refine ⟨(Fintype.card {j : Fin r // j ≠ 0} : ℝ) * C, by positivity, max N 1, ?_⟩
  intro L hL T hist β hb hs ht cycle lam ν H region small seeded
  obtain ⟨hN', hL'⟩ := max_le_iff.mp hL
  have hcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hbpos : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (Auxiliary269.lambda_le_of_stopped hL' hist hb hs ht).1
  have hl : 0 < lam := flowLambda_pos hL' hbpos hcrit
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hcrit)
  have point (q) (hq : region q) : ((q 0).encard : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (lam ^ (-ν - ν)) * ((q 0).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞) :=
    volume_comparison (q 0) (H q) hl hz hq.1 hq.2
  refine ⟨point, ?_, ?_⟩
  · simp only [seeded, cycle, sum_markVector, List.length_cons, List.length_nil]
    exact bracket_bound (r := r) hb _ _ ENNReal.ofReal_ne_top
      (fun q => cycleWeight L q * (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, 0] i) *
        (if small q ∧ region q then 1 else 0))
      (fun (j : {j : Fin r // j ≠ 0}) q => cycleWeight L q *
        (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, j.val] i) * (if small q then 1 else 0))
      (fun q => split_tuple L q _ (small q) (region q) (point q))
  · apply scale_seeded (γ := γ) hl
    intro j
    have hd : (∑ i, markVector [0, j.val] i) = 2 := by simp [sum_markVector]
    have hm : ∃ i k, i ≠ k ∧ 0 < markVector [0, j.val] i ∧ 0 < markVector [0, j.val] k :=
      ⟨0, j.val, j.property.symm, by simp [markVector], by simp [markVector]⟩
    have h := (hN L hN' T hist β hb hs ht).1 (markVector [0, j.val]) (Or.inl hd) hm
    simpa only [cycle, hd, ite_true] using h

end Z6
