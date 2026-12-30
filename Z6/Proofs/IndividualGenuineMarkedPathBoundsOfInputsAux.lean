module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.ClusterGraphTruncationBoundsAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.TreeGraphBounds

/-! # Individual genuine marked path bounds: helpers -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2670

open Auxiliary2975.ClusterGraphTruncationBounds (Tuple X genuine_formula label_identity)

theorem aux9_cutoff_split (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) (hu : 0 ≤ exposureUnit L β g a)
    (hf : exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1) < ⊤) :
    let small : LabelledTest g a := fun _ A _ _ =>
      if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0
    let cut := exposureG L β g root a (withCutoff L β g a γ (fun _ _ _ _ => 1))
    cut ≤ exposureG L β g root a (fun _ _ _ _ => 1) ∧
      exposureG L β g root a (fun _ _ _ _ => 1) = cut + exposureG L β g root a small ∧
      0 ≤ exposureG L β g root a small := by
  classical
  intro small cut
  let bad : Tuple g.n → ℝ≥0∞ := fun A =>
    if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0
  let good := cutoffWeight L β g γ
  let raw (f : Tuple g.n → ℝ≥0∞) :=
    exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => f A)
  have hadd : raw (fun _ => 1) = raw good + raw bad := by
    unfold raw
    simp only [genuine_formula]
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    by_cases hA : Function.Injective A ∧ (0 : X) ∈ A root
    · simp only [hA]
      by_cases hb : ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
      · obtain ⟨i, hi⟩ := hb
        have hzero : good A = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le_of_gt hi))
        simp [hzero, bad, show ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ from ⟨i, hi⟩]
      · have hone : good A = 1 := by
          have hAll (i : Fin g.n) : flowLambda L β ^ γ ≤ normalizedVolume L β (A i) :=
            le_of_not_gt fun hi => hb ⟨i, hi⟩
          simp [good, cutoffWeight, hAll]
        simp [hone, bad, hb]
    · simp [hA]
  have hfinite : raw good + raw bad < ⊤ := hadd ▸ hf
  have hgood : raw good ≠ ⊤ := (lt_of_le_of_lt le_self_add hfinite).ne
  have hbad : raw bad ≠ ⊤ := (lt_of_le_of_lt le_add_self hfinite).ne
  have heq : exposureG L β g root a (fun _ _ _ _ => 1) =
      cut + exposureG L β g root a small := by
    have htest : withCutoff L β g a γ (fun _ _ _ _ => 1) = fun _ A _ _ => good A := by
      funext η A ℓ v
      exact mul_one _
    simp only [cut, exposureG, htest]
    change (raw (fun _ => 1)).toReal / _ = (raw good).toReal / _ + (raw bad).toReal / _
    rw [hadd, ENNReal.toReal_add hgood hbad, add_div]
  have hsmall : 0 ≤ exposureG L β g root a small := div_nonneg ENNReal.toReal_nonneg hu
  exact ⟨by linarith, heq, hsmall⟩

abbrev Aux9Site := Fin 6 → ℤ
abbrev Aux9Labels (n : ℕ) := Fin n → Aux9Site × Aux9Site

def aux9Incoming {n : ℕ} (p : Aux9Labels n) : Fin (n + 1) → Aux9Site :=
  Fin.cases 0 fun i => (p i).2

def aux9Offsets {n : ℕ} (p : Aux9Labels n) : Aux9Labels n :=
  fun i => ((p i).1 - aux9Incoming p i.castSucc, (p i).2 - (p i).1)

theorem aux9Offsets_injective (n : ℕ) : Function.Injective (@aux9Offsets n) := by
  intro p q he
  have h₁ (i : Fin n) := congrArg Prod.fst (congrFun he i)
  have h₂ (i : Fin n) := congrArg Prod.snd (congrFun he i)
  change ∀ i : Fin n, (p i).1 - aux9Incoming p i.castSucc =
      (q i).1 - aux9Incoming q i.castSucc at h₁
  change ∀ i : Fin n, (p i).2 - (p i).1 = (q i).2 - (q i).1 at h₂
  have sameIncoming (i : Fin (n + 1)) : aux9Incoming p i = aux9Incoming q i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := h₁ i
      rw [ih, sub_left_inj] at h
      have heq := h₂ i
      rw [h, sub_left_inj] at heq
      exact heq
  funext i
  have h := h₁ i
  rw [sameIncoming, sub_left_inj] at h
  exact Prod.ext h (sameIncoming i.succ)

theorem aux9_independent {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω : Option ι → Ω, ∏ i, f i (ω (some i)) ∂Measure.pi fun _ => μ) =
      ∏ i, ∫⁻ ω, f i ω ∂μ := by
  classical
  let F : Option ι → Ω → ℝ≥0∞ := Option.elim' (fun _ => 1) f
  have hF (i : Option ι) : Measurable (F i) := by cases i <;> simp [F, hf]
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (ω : Option ι → Ω) => F i (ω i))
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ => μ) (fun i => (hF i).aemeasurable))
    (fun i => (hF i).comp (measurable_pi_apply i))
  simpa only [(measurePreserving_eval (fun _ => μ) _).lintegral_comp (hF _), Fintype.prod_option, F,
    Option.elim'_none, Option.elim'_some, one_mul, lintegral_const, measure_univ, mul_one] using h

-- Keep the endpoint and its displacement separate when taking the product integral.
noncomputable def aux9Row (k : ℕ) (x : Aux9Site) (y : Option Aux9Site)
    (ω : Bond → Bool) : ℝ≥0∞ := open Classical in
  match y with
  | none => ((cluster ω x).encard : ℝ≥0∞) ^ k
  | some y => if y ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) ^ k else 0

theorem aux9Row_meas (k : ℕ) (x : Aux9Site) (y : Option Aux9Site) :
    Measurable (aux9Row k x y) := by
  cases y with
  | none =>
    exact (Auxiliary2965.measurable_size x).pow_const k
  | some y =>
    exact ((Auxiliary2965.measurable_size x).pow_const k).ite (Auxiliary2965.measurable_mem x y) measurable_const

theorem aux9Row_shift (L : ℕ) (β : ℝ≥0) (k : ℕ) (x y : Aux9Site) :
    (∫⁻ ω, aux9Row k x (some y) ω ∂percolationMeasure L β) =
      ∫⁻ ω, aux9Row k 0 (some (y - x)) ω ∂percolationMeasure L β := by
  rw [← (measurePreserving_shiftConfig L β x).lintegral_comp (aux9Row_meas k x (some y))]
  apply lintegral_congr
  intro ω
  have hmem := add_mem_cluster_shiftConfig_iff x ω 0 (y - x)
  rw [zero_add, sub_add_cancel] at hmem
  have hsize := Auxiliary2965.size_shift ω 0 x
  rw [zero_add] at hsize
  simp only [aux9Row, hmem, Auxiliary2965.size, hsize]

theorem aux9Row_sum (L : ℕ) (β : ℝ≥0) (k : ℕ) :
    (∑' y : Aux9Site, ∫⁻ ω, aux9Row k 0 (some y) ω ∂percolationMeasure L β) =
      volumeMoment L β (k + 1) := by
  rw [← lintegral_tsum (fun y => (aux9Row_meas k 0 (some y)).aemeasurable)]
  unfold volumeMoment
  apply lintegral_congr
  intro ω
  simp only [aux9Row]
  rw [pow_succ']
  conv_rhs =>
    lhs
    rw [← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) (fun _ => (1 : ℝ≥0∞))]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  by_cases h : y ∈ cluster ω 0 <;> simp [h]

-- The incoming site and the contact displacement determine each successive label.
theorem aux9_alt_integral_finite (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (a : Fin (n + 1) → ℕ) (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let μ := percolationMeasure L β
    let weight := fun p : Aux9Labels n =>
      ∏ e, ENNReal.ofReal (interaction L ((p e).2 - (p e).1))
    let row := fun p i => aux9Row (a i) (aux9Incoming p i)
      (Fin.lastCases none (fun e => some (p e).1) i)
    (∫⁻ ω : Option (Fin (n + 1)) → Bond → Bool,
      ∑' p, weight p * ∏ i, row p i (ω (some i)) ∂Measure.pi fun _ => μ) < ⊤ := by
  intro μ weight row
  have hm (p : Aux9Labels n) : Measurable
      (fun ω : Option (Fin (n + 1)) → Bond → Bool => ∏ i, row p i (ω (some i))) :=
    Finset.measurable_prod _ fun i _ => (aux9Row_meas ..).comp (measurable_pi_apply (some i))
  rw [lintegral_tsum (fun p => ((hm p).const_mul (weight p)).aemeasurable)]
  have hprod (p : Aux9Labels n) :
      (∫⁻ ω : Option (Fin (n + 1)) → Bond → Bool,
        weight p * ∏ i, row p i (ω (some i)) ∂Measure.pi fun _ => μ) =
        weight p * ∏ i, ∫⁻ ω, row p i ω ∂μ := by
    rw [lintegral_const_mul _ (hm p), aux9_independent μ (row p) (fun i => aux9Row_meas ..)]
  simp_rw [hprod]
  have hlast (p : Aux9Labels n) :
      (∫⁻ ω, row p (Fin.last n) ω ∂μ) = volumeMoment L β (a (Fin.last n)) := by
    simp only [row, Fin.lastCases_last]
    rw [← (measurePreserving_shiftConfig L β (aux9Incoming p (Fin.last n))).lintegral_comp
      (aux9Row_meas _ _ _)]
    apply lintegral_congr
    intro ω
    have h := Auxiliary2965.size_shift ω 0 (aux9Incoming p (Fin.last n))
    rw [zero_add] at h
    simpa only [aux9Row, Auxiliary2965.size] using
      congrArg (· ^ a (Fin.last n)) h
  let F (e : Fin n) (z : Aux9Site × Aux9Site) :=
    ENNReal.ofReal (interaction L z.2) * ∫⁻ ω, aux9Row (a e.castSucc) 0 (some z.1) ω ∂μ
  have hfactor (p : Aux9Labels n) :
      weight p * ∏ i, ∫⁻ ω, row p i ω ∂μ =
        (∏ i, F i (aux9Offsets p i)) * volumeMoment L β (a (Fin.last n)) := by
    rw [Fin.prod_univ_castSucc, hlast, ← mul_assoc]
    unfold F weight aux9Offsets
    simp only [row, Fin.lastCases_castSucc, Finset.prod_mul_distrib]
    congr 2
    exact Finset.prod_congr rfl fun i _ => aux9Row_shift L β _ _ _
  simp_rw [hfactor, ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top (?_ : (∑' p, ∏ i, F i (aux9Offsets p i)) < ⊤)
    (volumeMoment_lt_top hβ _)
  refine (tsum_comp_le_tsum_of_injective (aux9Offsets_injective n)
    (fun p => ∏ i, F i (p i))).trans_lt ?_
  rw [Auxiliary170.prod_tsum_weights]
  apply ENNReal.prod_lt_top
  intro e _
  unfold F
  rw [tsum_prod']
  have hrate : (∑' z : Aux9Site, ENNReal.ofReal (interaction L z)) = 1 := by
    simpa only [Auxiliary2965.rate, sub_zero] using Auxiliary2965.rate_row L 0 hL
  simp_rw [ENNReal.tsum_mul_right, hrate, one_mul]
  rw [aux9Row_sum]
  exact volumeMoment_lt_top hβ _

theorem aux9_alternating_cutoff_le (L : ℕ) (β : ℝ≥0) (n : ℕ) (b : Bool)
    (a : Fin (n + 1) → ℕ) (γ : ℝ) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (hu : 0 ≤ exposureUnit L β (ContactGraph.path n b) a) :
    exposureIe L β (ContactGraph.path n b) (0 : Fin (n + 1)) a
      (withCutoff L β (ContactGraph.path n b) a γ (fun _ _ _ _ => 1)) ≤
      exposureIe L β (ContactGraph.path n b) (0 : Fin (n + 1)) a (fun _ _ _ _ => 1) := by
  classical
  let g := ContactGraph.path n b
  let law (ω : Option (Fin (n + 1)) → Bond → Bool) (A : Tuple (n + 1)) :=
    (∀ i, g.odd i = false → (A i : Set Aux9Site) ∈ clusters (ω (some i))) ∧
    ∀ i, g.odd i = true →
      (A i : Set Aux9Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))
  let η (ω : Option (Fin (n + 1)) → Bond → Bool) (A : Tuple (n + 1)) (i : Fin (n + 1)) :=
    if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i)) else ω (some i)
  let raw (F : LabelledTest g a) := exposureSum L β g (0 : Fin (n + 1)) law η a F
  let test : LabelledTest g a := fun _ _ _ _ => 1
  let fit (A : Tuple (n + 1)) (p : Aux9Labels n) :=
    ∀ i : Fin n, (p i).1 ∈ A i.castSucc ∧ (p i).2 ∈ A i.succ
  let weight (p : Aux9Labels n) := ∏ i, ENNReal.ofReal (interaction L ((p i).2 - (p i).1))
  let volume (A : Tuple (n + 1)) := ∏ i, ((A i).card : ℝ≥0∞) ^ a i
  let row (p : Aux9Labels n) (i : Fin (n + 1)) :=
    aux9Row (a i) (aux9Incoming p i) (Fin.lastCases none (fun e => some (p e).1) i)
  have hlabels (ω : Option (Fin (n + 1)) → Bond → Bool) (A : Tuple (n + 1)) :
      labelledWeight L g a test (η ω A) A = ∑' p, if fit A p then weight p * volume A else 0 := by
    have hsum (i : Fin n) : mergeRate L (A i.castSucc) (A i.succ) =
        ∑' z : Aux9Site × Aux9Site, Auxiliary170.edgeWeight L (A i.castSucc) (A i.succ) z := by
      let S := A i.castSucc ×ˢ A i.succ
      rw [tsum_eq_sum (s := S) (fun z hz => by
        unfold Auxiliary170.edgeWeight
        exact ite_eq_right fun h => hz (Finset.mem_product.mpr h)),
        Finset.sum_congr rfl (g := fun z => ENNReal.ofReal (interaction L (z.2 - z.1)))
          (fun z hz => by simp [Auxiliary170.edgeWeight, Finset.mem_product.mp (show z ∈ S from hz)]),
        Finset.sum_product, mergeRate]
      rw [Finset.tsum_subtype' (A i.castSucc) (fun x => ∑' y : (A i.succ : Set Aux9Site),
        ENNReal.ofReal (interaction L (y - x)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.tsum_subtype' (A i.succ) (fun y => ENNReal.ofReal (interaction L (y - x)))
    have h := label_identity L g a (η ω A) A (fun _ => 1)
    change labelledWeight L g a test (η ω A) A =
      (∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ)) * volume A * 1 at h
    rw [h, mul_one]
    simp_rw [hsum]
    rw [← Auxiliary170.prod_tsum_weights, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    simp only [Auxiliary170.edgeWeight, Fintype.prod_ite_zero, fit, weight, ite_zero_mul]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hcluster (ω : Option (Fin (n + 1)) → Bond → Bool) (A : Tuple (n + 1))
      (h : law ω A) (i : Fin (n + 1)) (x : Aux9Site) (hx : x ∈ A i) :
      cluster (η ω A i) x = (A i : Set Aux9Site) := by
    have eq_of_cluster {σ : Bond → Bool} {y : Aux9Site}
        (hy : cluster σ y = (A i : Set Aux9Site)) : cluster σ x = (A i : Set Aux9Site) :=
      (cluster_eq_of_mem (hy ▸ hx : x ∈ cluster σ y)).trans hy
    cases hi : g.odd i with
    | false =>
      obtain ⟨y, hy⟩ := h.1 i hi
      simpa only [η, hi, Bool.false_eq_true, ite_false] using eq_of_cluster hy
    | true =>
      obtain ⟨y, _, hy⟩ := h.2 i hi
      simpa only [η, hi, ite_true] using eq_of_cluster hy.symm
  have hraw_le : raw test ≤
      ∫⁻ ω : Option (Fin (n + 1)) → Bond → Bool,
        ∑' p, weight p * ∏ i, row p i (ω (some i)) ∂Measure.pi fun _ => percolationMeasure L β := by
    unfold raw exposureSum
    refine lintegral_mono fun ω => ?_
    change Option (Fin (n + 1)) → Bond → Bool at ω
    let valid (A : Tuple (n + 1)) (p : Aux9Labels n) :=
      (law ω A ∧ (0 : Aux9Site) ∈ A 0) ∧ fit A p
    have hin (A : Tuple (n + 1)) (p : Aux9Labels n) (h : valid A p) (i : Fin (n + 1)) :
        aux9Incoming p i ∈ A i :=
      Fin.cases (motive := fun i => aux9Incoming p i ∈ A i) h.1.2 (fun e => (h.2 e).2) i
    have hs (A : Tuple (n + 1)) (p : Aux9Labels n) (h : valid A p) (i : Fin (n + 1)) :
        (A i : Set Aux9Site) ⊆ cluster (ω (some i)) (aux9Incoming p i) := by
      rw [← hcluster ω A h.1.1 i _ (hin A p h i)]
      apply cluster_mono
      unfold η
      split_ifs
      · exact Auxiliary13.closeAt_le _ _
      · exact le_rfl
    let w (A : Tuple (n + 1)) (p : Aux9Labels n) :=
      if valid A p then weight p * volume A / ((A 0).card : ℝ≥0∞) else 0
    have he (A : Tuple (n + 1)) :
        (if law ω A ∧ (0 : Aux9Site) ∈ A 0 then
          labelledWeight L g a test (η ω A) A / ((A 0).card : ℝ≥0∞) else 0) = ∑' p, w A p := by
      by_cases h : law ω A ∧ (0 : Aux9Site) ∈ A 0
      · rw [ite_eq_left h, hlabels ω A, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        simp only [w, valid, h, true_and]
        refine tsum_congr fun p => ?_
        split_ifs <;> simp [div_eq_mul_inv]
      · rw [ite_eq_right h]
        have hw (p) : w A p = 0 := ite_eq_right fun hv => h hv.1
        have hz : (∑' p : Aux9Labels n, w A p) = 0 := by simp only [hw, tsum_zero]
        exact hz.symm
    suffices hsums : (∑' A : Tuple (n + 1), ∑' p, w A p) ≤ _ by
      refine (le_of_eq (tsum_congr fun A => ?_)).trans hsums
      exact (ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans (he A)
    rw [tsum_comm]
    refine tsum_le_tsum fun p => ?_
    by_cases h : ∃ A, valid A p
    · obtain ⟨A, hA⟩ := h
      -- The even clusters fix the deleted domains of all the odd clusters.
      have huniq (B : Tuple (n + 1)) (hB : valid B p) : A = B := by
        have heven (i : Fin (n + 1)) (hi : g.odd i = false) : A i = B i := by
          have ha := hcluster ω A hA.1.1 i _ (hin A p hA i)
          have hb := hcluster ω B hB.1.1 i _ (hin B p hB i)
          simp only [η, hi, Bool.false_eq_true, ite_false] at ha hb
          exact Finset.coe_injective (ha.symm.trans hb)
        funext i
        cases hi : g.odd i with
        | false => exact heven i hi
        | true =>
          have hU : g.evenNeighbourUnion A i = g.evenNeighbourUnion B i := by
            unfold ContactGraph.evenNeighbourUnion
            refine Finset.biUnion_congr rfl fun e he => heven e (Finset.mem_filter.mp he).2.1
          have ha := hcluster ω A hA.1.1 i _ (hin A p hA i)
          have hb := hcluster ω B hB.1.1 i _ (hin B p hB i)
          simp only [η, hi, ite_true, hU] at ha hb
          exact Finset.coe_injective (ha.symm.trans hb)
      rw [tsum_eq_single A (fun B hB => ite_eq_right (fun hh => hB (huniq B hh).symm))]
      have hcard : (1 : ℝ≥0∞) ≤ (A 0).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, hA.1.2⟩
      have hvol : volume A ≤ ∏ i, row p i (ω (some i)) := by
        apply Finset.prod_le_prod
        intro i _
        have hs' := Set.encard_le_encard (hs A p hA i)
        have hp : ((A i).card : ℝ≥0∞) ^ a i ≤
            ((cluster (ω (some i)) (aux9Incoming p i)).encard : ℝ≥0∞) ^ a i :=
          pow_le_pow_left' (by exact_mod_cast hs') _
        induction i using Fin.lastCases with
        | last => simpa only [row, Fin.lastCases_last, aux9Row] using hp
        | cast j =>
          have hmem := hs A p hA j.castSucc (hA.2 j).1
          simpa only [row, Fin.lastCases_castSucc, aux9Row, ite_eq_left hmem] using hp
      rw [ite_eq_left hA, div_eq_mul_inv]
      exact (mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr hcard)).trans
        (mul_le_mul_right hvol _)
    · have hz (A : Tuple (n + 1)) : w A p = 0 := ite_eq_right fun hA => h ⟨A, hA⟩
      simp [hz]
  have hfin : raw test ≠ ⊤ := (hraw_le.trans_lt (aux9_alt_integral_finite L β n a hL hβ)).ne
  have hcut_le : raw (withCutoff L β g a γ test) ≤ raw test := by
    unfold raw exposureSum
    refine lintegral_mono fun ω => tsum_le_tsum fun A => ?_
    split_ifs
    · gcongr
      unfold labelledWeight
      refine tsum_le_tsum fun p => tsum_le_tsum fun v => ?_
      apply mul_le_mul_right
      simp only [withCutoff, test, mul_one]
      unfold cutoffWeight
      apply Finset.prod_le_one
      intro i _
      split_ifs <;> simp
    · exact le_rfl
  change (raw (withCutoff L β g a γ test)).toReal / _ ≤ (raw test).toReal / _
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hcut_le) hu

end Auxiliary2670
end Z6

end
