module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.CovarianceSign
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

/-! # Internal-bond opening bound: auxiliary lemmas 6 -/

@[expose] public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem offDeficit_zero_of_mem (L : ℕ) (β : ℝ≥0) {U : Finset Site} {x y : Site}
    (h : x ∈ U ∨ y ∈ U) : offDeficit L β U 1 1 x y = 0 := by
  rw [Auxiliary271.offDeficit_eq, Auxiliary271.Dis_eq]
  rcases h with h | h
  · rw [offMoment_of_mem L β h one_ne_zero]
    simp [clusterOff_of_mem h]
  · rw [offMoment_of_mem L β h one_ne_zero]
    simp [clusterOff_of_mem h]

/-- Interaction at a displaced origin is summable over the lattice. -/
theorem summable_int (L : ℕ) (b : Site) :
    Summable (fun i : Site => interaction L (i - b)) :=
  (Equiv.subRight b).summable_iff.mpr (Bridge.summable_interaction L)

/-- The real exterior deficit test with endpoint sites `b`, `c`. -/
noncomputable def psiR (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ :=
  ∑' (i : {i : Site // i ∉ F}) (j : {j : Site // j ∉ F}),
    interaction L ((i : Site) - b) * interaction L ((j : Site) - c) * offDeficit L β F 1 1 i j

/-- The extended exterior deficit test with endpoint sites `b`, `c`. -/
noncomputable def psiE (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' (i : {i : Site // i ∉ F}) (j : {j : Site // j ∉ F}),
    ENNReal.ofReal (interaction L ((i : Site) - b) * interaction L ((j : Site) - c) *
      offDeficit L β F 1 1 i j)

theorem ofReal_double_tsum {ι : Type*} (f : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ f i j)
    (hs : Summable (fun p : ι × ι => f p.1 p.2)) :
    ENNReal.ofReal (∑' i, ∑' j, f i j) = ∑' i, ∑' j, ENNReal.ofReal (f i j) := by
  have hrow : ∀ i, Summable (f i) := fun i => hs.prod_factor i
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => tsum_nonneg (h0 i)) hs.prod]
  exact tsum_congr fun i => ENNReal.ofReal_tsum_of_nonneg (h0 i) (hrow i)

theorem deficit_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (x y : Site) :
    offDeficit L β F 1 1 x y ≤ (volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal :=
  Auxiliary271.offDeficit_le hβ F 1 1 le_rfl le_rfl x y

theorem psi_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (b c : Site) :
    Summable (fun p : {i : Site // i ∉ F} × {j : Site // j ∉ F} =>
      interaction L ((p.1 : Site) - b) * interaction L ((p.2 : Site) - c) *
        offDeficit L β F 1 1 p.1 p.2) := by
  have h1 : Summable (fun i : {i : Site // i ∉ F} => interaction L ((i : Site) - b)) :=
    (summable_int L b).subtype _
  have h2 : Summable (fun j : {j : Site // j ∉ F} => interaction L ((j : Site) - c)) :=
    (summable_int L c).subtype _
  have h3 := Summable.mul_of_nonneg h1 h2 (fun _ => Bridge.interaction_nonneg L _)
    (fun _ => Bridge.interaction_nonneg L _)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _)) (Auxiliary47.offDeficit_nonneg hβ F 1 1 le_rfl le_rfl _ _))
    (fun p => ?_) (h3.mul_right ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal))
  exact mul_le_mul_of_nonneg_left (deficit_le hβ F _ _)
    (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))

theorem psiE_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (b c : Site) : psiE L β F b c = ENNReal.ofReal (psiR L β F b c) := by
  unfold psiE psiR
  exact (ofReal_double_tsum
    (fun (i : {i : Site // i ∉ F}) (j : {j : Site // j ∉ F}) =>
      interaction L ((i : Site) - b) * interaction L ((j : Site) - c) * offDeficit L β F 1 1 i j)
    (fun i j => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _)) (Auxiliary47.offDeficit_nonneg hβ F 1 1 le_rfl le_rfl _ _))
    (psi_summable hβ F b c)).symm

theorem summable_aw (L : ℕ) (A : Finset Site) : Summable (attachWeight L A) := by
  unfold attachWeight
  exact summable_sum fun a _ => summable_int L a

theorem pairTerm_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) :
    Summable (fun p : Site × Site =>
      attachWeight L A p.1 * attachWeight L B p.2 * offDeficit L β (A ∪ B) 1 1 p.1 p.2) := by
  have h3 := Summable.mul_of_nonneg (summable_aw L A) (summable_aw L B)
    (attachWeight_nonneg L A) (attachWeight_nonneg L B)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (attachWeight_nonneg L A _)
    (attachWeight_nonneg L B _)) (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _))
    (fun p => ?_) (h3.mul_right ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal))
  exact mul_le_mul_of_nonneg_left (deficit_le hβ _ _ _)
    (mul_nonneg (attachWeight_nonneg L A _) (attachWeight_nonneg L B _))

theorem tsum_finsum_comm {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    ∑' k, ∑ i ∈ s, f i k = ∑ i ∈ s, ∑' k, f i k :=
  Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

theorem sum_psi {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    ∑ b ∈ A, ∑ c ∈ B, psiE L β (A ∪ B) b c =
      ENNReal.ofReal (∑' x : Site, ∑' y : Site,
        attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 1 x y) := by
  have h0 : ∀ x y : Site, 0 ≤ attachWeight L A x * attachWeight L B y *
      offDeficit L β (A ∪ B) 1 1 x y := fun x y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A _) (attachWeight_nonneg L B _))
      (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _)
  rw [ofReal_double_tsum _ h0 (pairTerm_summable hβ A B)]
  set U := A ∪ B
  -- restrict to the complement of `U`
  have hx : ∀ x : Site, x ∈ U → ∀ y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = 0 := fun x hx y => by
    rw [offDeficit_zero_of_mem L β (Or.inl hx)]; simp
  have hy : ∀ x y : Site, y ∈ U → ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = 0 := fun x y hy => by
    rw [offDeficit_zero_of_mem L β (Or.inr hy)]; simp
  have hrow : ∀ x : Site, (∑' y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y)) = ∑' y : {y : Site // y ∉ U}, ENNReal.ofReal
        (attachWeight L A x * attachWeight L B y * offDeficit L β U 1 1 x y) := fun x =>
    (tsum_subtype_eq_of_support_subset (s := {y : Site | y ∉ U}) (fun y hyy => by
      by_contra h; exact hyy (hy x y (not_not.1 h)))).symm
  simp_rw [hrow]
  rw [← tsum_subtype_eq_of_support_subset (s := {x : Site | x ∉ U}) (f := fun x =>
    ∑' y : {y : Site // y ∉ U}, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y)) (fun x hxx => by
    by_contra h
    exact hxx (by simp [hx x (not_not.1 h)]))]
  have hterm : ∀ x y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = ∑ b ∈ A, ∑ c ∈ B, ENNReal.ofReal
        (interaction L (x - b) * interaction L (y - c) * offDeficit L β U 1 1 x y) := by
    intro x y
    have hq := Auxiliary47.offDeficit_nonneg hβ U 1 1 le_rfl le_rfl x y
    have : attachWeight L A x * attachWeight L B y * offDeficit L β U 1 1 x y =
        ∑ b ∈ A, ∑ c ∈ B, interaction L (x - b) * interaction L (y - c) *
          offDeficit L β U 1 1 x y := by
      simp only [attachWeight, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [this, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun c _ => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _)
        (Bridge.interaction_nonneg L _)) hq
    · exact fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg
        (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)) hq
  unfold psiE
  have hR : (∑' (x : ↑{x : Site | x ∉ U}) (y : {y : Site // y ∉ U}),
      ENNReal.ofReal (attachWeight L A ↑x * attachWeight L B ↑y * offDeficit L β U 1 1 ↑x ↑y)) =
      ∑' (x : {x : Site // x ∉ U}) (y : {y : Site // y ∉ U}), ∑ b ∈ A, ∑ c ∈ B,
        ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) *
          offDeficit L β U 1 1 x y) := by
    simp_rw [hterm]
    rfl
  rw [hR]
  simp_rw [tsum_finsum_comm]

theorem ofReal_clockDeficit_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) = psiE L β F b c := by
  rw [psiE_eq hβ]
  rfl

theorem regroup_real {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hL : 1 ≤ L) (A B : Finset Site) (hA : 0 < A.card) (hB : 0 < B.card) :
    ∑ b ∈ A, ∑ c ∈ B, ENNReal.ofReal (clockDeficit L β (A ∪ B) 1 1 b c) =
      ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞) *
        ENNReal.ofReal (clockPairDeficit L β 1 A B) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  simp_rw [ofReal_clockDeficit_eq hβ]
  rw [sum_psi hβ]
  have hden : 0 < (flowG L β * chiReal L β) ^ 2 * A.card * B.card *
      zetaReal L β ^ (((1 : ℕ+) : ℕ) - 1) := by
    simp only [PNat.one_coe, Nat.sub_self, pow_zero, mul_one]
    have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA
    have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB
    positivity
  have hS : (∑' x : Site, ∑' y : Site,
        attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 1 x y) =
      ((flowG L β * chiReal L β) ^ 2 * A.card * B.card) * clockPairDeficit L β 1 A B := by
    unfold clockPairDeficit
    simp only [PNat.one_coe, Nat.sub_self, pow_zero, mul_one] at hden ⊢
    rw [mul_div_cancel₀ _ hden.ne']
  rw [hS, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Grouping a sum over sites by the clusters they lie in. -/
theorem tsum_group_clusters (ω : Bond → Bool) (A : Set Site) (hA : A ∈ clusters ω)
    (H : Set Site → Site → ℝ≥0∞) :
    ∑' c, (if c ∉ A then H (cluster ω c) c else 0) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        ∑' c, if c ∈ B.1 then H B.1 c else 0 := by
  rw [tsum_comm]
  refine tsum_congr fun c => ?_
  obtain ⟨x, rfl⟩ := hA
  by_cases hc : c ∈ cluster ω x
  · rw [ite_neg' (not_not.2 hc)]
    have hz : ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
        (if c ∈ B.1 then H B.1 c else 0) = 0 := fun B => by
      by_cases hcB : c ∈ B.1
      swap
      · exact ite_neg' hcB
      exfalso
      obtain ⟨y, hy⟩ := B.2.1
      have h1 : cluster ω c = B.1 := by rw [← hy]; rw [← hy] at hcB; exact cluster_eq_of_mem hcB
      exact B.2.2 (h1.symm.trans (cluster_eq_of_mem hc))
    rw [tsum_congr hz, tsum_zero]
  · rw [ite_pos' hc]
    have hmem : (⟨cluster ω c, ⟨c, rfl⟩, fun h => hc (h ▸ mem_cluster_self ω c)⟩ :
        {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x}) ∈ Set.univ := trivial
    rw [tsum_eq_single ⟨cluster ω c, ⟨c, rfl⟩, fun h => hc (h ▸ mem_cluster_self ω c)⟩]
    · exact (ite_pos' (mem_cluster_self ω c)).symm
    · intro B hB
      by_cases hcB : c ∈ B.1
      · exfalso
        apply hB
        apply Subtype.ext
        obtain ⟨y, hy⟩ := B.2.1
        show B.1 = cluster ω c
        rw [← hy]; rw [← hy] at hcB
        exact (cluster_eq_of_mem hcB).symm
      · exact ite_neg' hcB

end Auxiliary631
end Z6
