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
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux6

/-!
# Internal-bond opening bound: auxiliary lemmas 7

Regrouping the merged-pair weight by clusters, and its covariance and measurability.
-/

@[expose] public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem group_term {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (AF BF : Finset Site) (hA : 0 < AF.card) (hB : 0 < BF.card) :
    ∑' c, (if c ∈ (BF : Set Site) then ∑ b ∈ AF, mergeRate L (AF : Set Site) (BF : Set Site) ^ 2 *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c)
          ((AF : Set Site) ∪ (BF : Set Site))) else 0) =
      mergeRate L (AF : Set Site) (BF : Set Site) ^ 2 *
        ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) * ((AF : Set Site).encard : ℝ≥0∞) *
        ((BF : Set Site).encard : ℝ≥0∞) *
        ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) (BF : Set Site))
          (AF : Set Site)) := by
  rw [tsum_eq_sum (s := BF) (fun c hc => ite_neg' (by simpa using hc))]
  have hu : (AF : Set Site) ∪ (BF : Set Site) = ((AF ∪ BF : Finset Site) : Set Site) :=
    (Finset.coe_union AF BF).symm
  have h1 : ∀ c ∈ BF, (if c ∈ (BF : Set Site) then ∑ b ∈ AF,
      mergeRate L (AF : Set Site) (BF : Set Site) ^ 2 *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c)
          ((AF : Set Site) ∪ (BF : Set Site))) else 0) =
      ∑ b ∈ AF, mergeRate L (AF : Set Site) (BF : Set Site) ^ 2 *
        ENNReal.ofReal (clockDeficit L β (AF ∪ BF) 1 1 b c) := by
    intro c hc
    rw [ite_pos' (Finset.mem_coe.2 hc), hu]
    simp only [finLift_coe]
  rw [Finset.sum_congr rfl h1]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, regroup_real hβ hL AF BF hA hB]
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
  simp only [finLift_coe, ENat.toENNReal_coe]
  ring

theorem group_term_set {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (A B : Set Site) (hAf : A.Finite) (hBf : B.Finite) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∑' c, (if c ∈ B then ∑ b ∈ hAf.toFinset, mergeRate L A B ^ 2 *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (A ∪ B)) else 0) =
      mergeRate L A B ^ 2 * ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) * (A.encard : ℝ≥0∞) *
        (B.encard : ℝ≥0∞) *
        ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A) := by
  obtain ⟨AF, rfl⟩ := hAf.exists_finset_coe
  obtain ⟨BF, rfl⟩ := hBf.exists_finset_coe
  have e1 : hAf.toFinset = AF := Finset.coe_injective hAf.coe_toFinset
  rw [e1]
  convert group_term hβ hL AF BF (Finset.card_pos.2 (Finset.coe_nonempty.1 hA))
    (Finset.card_pos.2 (Finset.coe_nonempty.1 hB)) using 3
  congr

theorem Zp_sum_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (ω : Bond → Bool) (hfin : ∀ x, (cluster ω x).Finite) :
    ∑' b, (if b ∈ cluster ω 0 then Zp L β ω b else 0) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B.1 ^ 2 * ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) *
          ((cluster ω 0).encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) *
          ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B.1)
            (cluster ω 0)) := by
  have hAf := hfin 0
  rw [tsum_eq_sum (s := hAf.toFinset) (fun b hb => ite_neg' (by simpa using hb))]
  rw [Finset.sum_congr rfl (fun b hb => ite_pos' (show b ∈ cluster ω 0 by simpa using hb))]
  have h2 : ∀ b ∈ hAf.toFinset, Zp L β ω b = ∑' c, if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 * ENNReal.ofReal
        (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω 0 ∪ cluster ω c)) else 0 := by
    intro b hb
    have hb' : b ∈ cluster ω 0 := by simpa using hb
    have hcl : cluster ω b = cluster ω 0 := cluster_eq_of_mem hb'
    unfold Zp
    simp only [hcl]
  rw [Finset.sum_congr rfl h2, ← tsum_finsum_comm]
  have h3 : ∀ c, ∑ b ∈ hAf.toFinset, (if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 * ENNReal.ofReal
        (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω 0 ∪ cluster ω c)) else 0) =
      if c ∉ cluster ω 0 then (fun (B : Set Site) (c : Site) => ∑ b ∈ hAf.toFinset,
        mergeRate L (cluster ω 0) B ^ 2 * ENNReal.ofReal
          (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω 0 ∪ B))) (cluster ω c) c
        else 0 := by
    intro c
    by_cases hc : c ∉ cluster ω 0
    · simp only [ite_pos' hc]
    · simp only [ite_neg' hc, Finset.sum_const_zero]
  rw [tsum_congr h3]
  refine Eq.trans (tsum_group_clusters ω (cluster ω 0) ⟨0, rfl⟩ (fun (B : Set Site) (c : Site) =>
    ∑ b ∈ hAf.toFinset, mergeRate L (cluster ω 0) B ^ 2 * ENNReal.ofReal
      (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω 0 ∪ B)))) ?_
  refine tsum_congr fun B => ?_
  obtain ⟨y, hy⟩ := B.2.1
  have hBf : B.1.Finite := hy ▸ hfin y
  have hBne : B.1.Nonempty := ⟨y, hy ▸ mem_cluster_self ω y⟩
  have := group_term_set hβ hL (cluster ω 0) B.1 hAf hBf ⟨0, mem_cluster_self ω 0⟩ hBne
  exact this

theorem measurable_mergeRate' (L : ℕ) :
    Measurable fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2 := by
  have h : (fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2) =
      fun p => ∑' a : Fin 6 → ℤ, ∑' b : Fin 6 → ℤ,
        if a ∈ p.1 then (if b ∈ p.2 then ENNReal.ofReal (interaction L (b - a)) else 0) else 0 := by
    funext p
    unfold mergeRate
    rw [tsum_subtype p.1 fun a => ∑' b : p.2, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ p.1
    · simp only [Set.indicator_apply, ha, ↓reduceIte]
      rw [tsum_subtype p.2 fun b => ENNReal.ofReal (interaction L (b - a))]
      simp [Set.indicator_apply]
    · simp [ha]
  rw [h]
  refine Measurable.tsum fun a => Measurable.tsum fun b => ?_
  refine Measurable.ite ((measurableSet_mem a).preimage measurable_fst) ?_ measurable_const
  exact Measurable.ite ((measurableSet_mem b).preimage measurable_snd) measurable_const
    measurable_const

theorem measurable_ofReal_finLift (G : Finset Site → ℝ) :
    Measurable fun K : Set Site => ENNReal.ofReal (finLift G K) := by
  have : ∀ K : Set Site, ENNReal.ofReal (finLift G K) =
      finLift (fun F => ENNReal.ofReal (G F)) K := by
    intro K
    by_cases hK : K.Finite <;> simp [finLift, hK]
  simp_rw [this]
  exact measurable_finLift _

theorem measurable_Zp (L : ℕ) (β : ℝ≥0) (b : Site) : Measurable fun ω => Zp L β ω b := by
  unfold Zp
  refine Measurable.tsum fun c => Measurable.ite (measurableSet_mem_cluster_at c b).compl ?_
    measurable_const
  have h1 : Measurable fun ω : Bond → Bool =>
      mergeRate L (cluster ω b) (cluster ω c) :=
    (measurable_mergeRate' L).comp ((Bridge.measurable_cluster b).prodMk (Bridge.measurable_cluster c))
  have h2 : Measurable fun ω : Bond → Bool => ENNReal.ofReal
      (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b ∪ cluster ω c)) :=
    (measurable_ofReal_finLift _).comp ((Bridge.measurable_cluster b).union
      (Bridge.measurable_cluster c))
  exact (h1.pow_const 2).mul h2

theorem Zp_shift (L : ℕ) (β : ℝ≥0) (a : Site) (ω : Bond → Bool) (b : Site) :
    Zp L β (shiftConfig a ω) (b + a) = Zp L β ω b := by
  unfold Zp
  have h1 := (Equiv.addRight a).tsum_eq (fun c' => if c' ∉ cluster (shiftConfig a ω) (b + a) then
    mergeRate L (cluster (shiftConfig a ω) (b + a)) (cluster (shiftConfig a ω) c') ^ 2 *
      ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 (b + a) c')
        (cluster (shiftConfig a ω) (b + a) ∪ cluster (shiftConfig a ω) c')) else 0)
  rw [← h1]
  refine tsum_congr fun c => ?_
  have hmem : c + a ∈ cluster (shiftConfig a ω) (b + a) ↔ c ∈ cluster ω b :=
    add_mem_cluster_shiftConfig_iff a ω b c
  simp only [Equiv.coe_addRight]
  by_cases hc : c ∈ cluster ω b
  · have h1' := hmem.2 hc
    simp only [h1', hc, not_true_eq_false, ↓reduceIte]
  · have hn : c + a ∉ cluster (shiftConfig a ω) (b + a) := fun h => hc (hmem.1 h)
    simp only [hn, hc, not_false_eq_true, ↓reduceIte]
    rw [cluster_shiftConfig, cluster_shiftConfig, ← Set.image_union, Auxiliary45.mergeRate_shift]
    congr 2
    exact finLift_image a _ _ (fun F => clockDeficit_translate L β F b c a) _

end Auxiliary631
end Z6
