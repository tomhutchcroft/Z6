module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables
import PercLib.Probability.MassTransport

/-!
# Rank-one identifications of the losses

loss:rank-one-identities
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary555

/-- The two-cluster tuples through `A` are the other clusters `B`. -/
private noncomputable def pairEquiv (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) (hA : A ∈ clusters ω) :
    {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A} ≃ cycleTuples 2 ω A where
  toFun B := ⟨![A, B.1], by
    refine ⟨fun j => ?_, ?_, rfl⟩
    · fin_cases j <;> simp [hA, B.2.1]
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
        first | exact absurd h B.2.2 | exact absurd h.symm B.2.2⟩
  invFun t := ⟨t.1 1, (t.2.1 1), fun h => by
    have := t.2.2.1 (show t.1 1 = t.1 0 by rw [h, t.2.2.2])
    exact absurd this (by decide)⟩
  left_inv B := by ext; simp
  right_inv t := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact t.2.2.2.symm
    · rfl

private theorem cycleSum_two (L : ℕ) (β : ℝ≥0) (a : Fin 2 → ℕ) :
    cycleSum L β 2 a = rootBracket L β fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B * mergeRate L B A *
          (A.encard : ℝ≥0∞) ^ a 0 * (B.1.encard : ℝ≥0∞) ^ a 1 := by
  unfold cycleSum rootBracket
  refine lintegral_congr fun ω => ?_
  have hA : cluster ω 0 ∈ clusters ω := ⟨0, rfl⟩
  beta_reduce
  congr 1
  refine ((pairEquiv ω _ hA).tsum_eq (fun t : cycleTuples 2 ω (cluster ω 0) =>
    cycleWeight L (t : Fin 2 → Set (Fin 6 → ℤ)) *
      ∏ j, (((t : Fin 2 → Set (Fin 6 → ℤ)) j).encard : ℝ≥0∞) ^ a j)).symm.trans ?_
  refine tsum_congr fun B => ?_
  simp [cycleWeight, pairEquiv, Fin.prod_univ_two, mul_assoc]

private theorem lossP_eq (L : ℕ) (β : ℝ≥0) :
    lossP L β = cycleSum L β 2 (markVector [0, 1]) := by
  rw [cycleSum_two]
  unfold lossP
  congr 1
  funext ω A
  refine tsum_congr fun B => ?_
  rw [Auxiliary45.mergeRate_symm L B A]
  simp [markVector, pow_two]
  ring

private theorem lossP2_eq (L : ℕ) (β : ℝ≥0) :
    lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]) := by
  rw [cycleSum_two]
  unfold lossP2
  congr 1
  funext ω A
  refine tsum_congr fun B => ?_
  rw [Auxiliary45.mergeRate_symm L B A]
  simp [markVector, pow_two]
  ring

private theorem tsum_interaction_le_one (L : ℕ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L b) ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

private theorem tsum_interaction_sub_le_one (L : ℕ) (a : Fin 6 → ℤ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L (b - a)) ≤ 1 :=
  ((Equiv.subRight a).tsum_eq (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L b))).trans_le
    (tsum_interaction_le_one L)

private theorem mergeRate_le_encard (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  calc mergeRate L A B ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        refine le_trans ?_ (tsum_interaction_sub_le_one L a)
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
    _ = _ := by simp

private noncomputable def gAt (L : ℕ) (ω : Bond → Bool) (y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal (interaction L (b - y)) * ((cluster ω b).encard : ℝ≥0∞)

private theorem tsum_mergeRate_cluster (L : ℕ) (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) :
    ∑' y, mergeRate L A (cluster ω y) = ∑' a : A, gAt L ω a := by
  unfold mergeRate gAt
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  have : ∀ y, ∑' b : cluster ω y, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)) =
      ∑' b, (cluster ω y).indicator (fun b => ENNReal.ofReal (interaction L (b - a))) b := fun y =>
    tsum_subtype (cluster ω y) (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
  simp_rw [this]
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  have h : ∀ y, (b ∈ cluster ω y) = (y ∈ cluster ω b) := fun y => propext (mem_cluster_comm ω y b)
  simp only [Set.indicator, h]
  have := tsum_subtype (cluster ω b) (fun _ => ENNReal.ofReal (interaction L (b - a)))
  simp only [Set.indicator] at this
  rw [← this, ENNReal.tsum_set_const, mul_comm]

private theorem measurable_encard_at (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

private theorem measurable_gAt (L : ℕ) (y : Fin 6 → ℤ) : Measurable fun ω => gAt L ω y :=
  Measurable.tsum fun b => measurable_const.mul (measurable_encard_at b)

private noncomputable def tAt (L p : ℕ) (ω : Bond → Bool) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ((cluster ω x).encard : ℝ≥0∞) ^ p * (if y ∈ cluster ω x then gAt L ω y else 0)

private theorem transport_gAt (L : ℕ) (β : ℝ≥0) (p : ℕ) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a
        ∂percolationMeasure L β =
      ∫⁻ ω, gAt L ω 0 * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1) ∂percolationMeasure L β := by
  have hinv : ∀ ω z x y, tAt L p (shiftConfig z ω) (z + x) (z + y) = tAt L p ω x y := by
    intro ω z x y
    have hi := add_left_injective z
    have hg : gAt L (shiftConfig z ω) (y + z) = gAt L ω y := by
      unfold gAt
      rw [← (Equiv.addRight z).tsum_eq]
      refine tsum_congr fun b => ?_
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, cluster_shiftConfig,
        hi.encard_image]
    simp only [tAt, add_comm z, cluster_shiftConfig, hi.encard_image, hi.mem_set_image, hg]
  have h := PercLib.Probability.lintegral_mass_transport_add (fun z ω => shiftConfig z ω)
    (fun z => measurePreserving_shiftConfig L β z) (tAt L p)
    (fun x y => (measurable_encard_at x).pow_const p |>.mul
      (Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem _)) (measurable_gAt L y)
        measurable_const)) hinv
  have hout : ∀ ω, ∑' y, tAt L p ω 0 y =
      ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a := by
    intro ω
    simp only [tAt, ENNReal.tsum_mul_left]
    congr 1
    have := tsum_subtype (cluster ω 0) (gAt L ω)
    simp only [Set.indicator] at this
    exact this.symm
  have hin : ∀ ω, ∑' x, tAt L p ω x 0 = gAt L ω 0 * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1) := by
    intro ω
    have : ∀ x, tAt L p ω x 0 = (cluster ω 0).indicator
        (fun _ => ((cluster ω 0).encard : ℝ≥0∞) ^ p * gAt L ω 0) x := by
      intro x
      by_cases hx : x ∈ cluster ω 0
      · have hx' : 0 ∈ cluster ω x := (mem_cluster_comm ω 0 x).1 hx
        simp [tAt, hx, cluster_eq_of_mem hx, mem_cluster_self]
      · have hx' : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω 0 x).2 h)
        simp [tAt, hx, hx']
    simp_rw [this]
    rw [← tsum_subtype (cluster ω 0) (fun _ => ((cluster ω 0).encard : ℝ≥0∞) ^ p * gAt L ω 0),
      ENNReal.tsum_set_const]
    ring
  simp only [hout, hin] at h
  exact h

private theorem young_enn (x y : ℝ≥0∞) (p : ℕ) : x * y ^ (p + 1) ≤ x ^ (p + 2) + y ^ (p + 2) := by
  rcases le_total x y with h | h
  · exact le_add_left (calc x * y ^ (p + 1) ≤ y * y ^ (p + 1) := by gcongr
      _ = y ^ (p + 2) := by ring)
  · exact le_add_right (calc x * y ^ (p + 1) ≤ x * x ^ (p + 1) := by gcongr
      _ = x ^ (p + 2) := by ring)

private theorem rowSum_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * (((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) B.1)
        ∂percolationMeasure L β < ⊤ := by
  have hm : volumeMoment L β (p + 2) < ⊤ := volumeMoment_lt_top hβ _
  have hb : ∀ b, ∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1)
      ∂percolationMeasure L β ≤ 2 * volumeMoment L β (p + 2) := by
    intro b
    calc _ ≤ ∫⁻ ω, (((cluster ω b).encard : ℝ≥0∞) ^ (p + 2) +
          ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 2)) ∂percolationMeasure L β :=
          lintegral_mono fun ω => young_enn _ _ p
      _ = _ := by
        rw [lintegral_add_left ((measurable_encard_at b).pow_const _)]
        have h := lintegral_cluster_add L β 0 b (fun C => (C.encard : ℝ≥0∞) ^ (p + 2))
        simp only [zero_add, (add_left_injective b).encard_image] at h
        rw [h, two_mul]
        rfl
  calc _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a
        ∂percolationMeasure L β := by
        refine lintegral_mono fun ω => ?_
        rw [← tsum_mergeRate_cluster, ← ENNReal.tsum_mul_left]
        calc _ = ∑' y, if cluster ω y = cluster ω 0 then 0 else
              ((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) (cluster ω y) :=
              (Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0) (fun B =>
                ((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) B)).symm
          _ ≤ _ := by
            refine tsum_le_tsum fun y => ?_
            split_ifs <;> first | exact bot_le | exact le_rfl
    _ = ∫⁻ ω, ∑' b, ENNReal.ofReal (interaction L (b - 0)) *
          (((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1))
        ∂percolationMeasure L β := by
        rw [transport_gAt]
        refine lintegral_congr fun ω => ?_
        simp only [gAt, ← ENNReal.tsum_mul_right, mul_assoc]
    _ = ∑' b, ENNReal.ofReal (interaction L (b - 0)) *
          ∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1)
            ∂percolationMeasure L β := by
        have hmeas : ∀ b, AEMeasurable (fun ω : Bond → Bool =>
            ENNReal.ofReal (interaction L (b - 0)) * (((cluster ω b).encard : ℝ≥0∞) *
              ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1))) (percolationMeasure L β) := fun b =>
          (measurable_const.mul ((measurable_encard_at b).mul
            ((measurable_encard_at 0).pow_const _))).aemeasurable
        rw [lintegral_tsum hmeas]
        exact tsum_congr fun b => lintegral_const_mul _
          ((measurable_encard_at b).mul ((measurable_encard_at 0).pow_const _))
    _ ≤ ∑' b, ENNReal.ofReal (interaction L (b - 0)) * (2 * volumeMoment L β (p + 2)) :=
        tsum_le_tsum fun b => by gcongr; exact hb b
    _ ≤ 1 * (2 * volumeMoment L β (p + 2)) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (tsum_interaction_sub_le_one L 0) _
    _ < ⊤ := by
        rw [one_mul]
        exact ENNReal.mul_lt_top (by simp) hm

private theorem lossP_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP L β < ⊤ := by
  have h := Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun A B => mergeRate L A B)
  have e : lossP L β = rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * mergeRate L A B.1) := by
    unfold lossP
    congr 1
    funext ω A
    exact tsum_congr fun B => by simp only [pow_two, mul_assoc]
  rw [e, ← h]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (rowSum_lt_top hβ 1)
  refine tsum_le_tsum fun B => ?_
  calc _ = (B.1.encard : ℝ≥0∞) * (mergeRate L (cluster ω 0) B.1 * mergeRate L (cluster ω 0) B.1) := by ring
    _ ≤ _ := by
      rw [pow_one]
      gcongr
      exact mergeRate_le_encard L _ _

private theorem lossP2_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP2 L β < ⊤ := by
  have h := Auxiliary45.lintegral_pair_row_eq_rootBracket hβ
    (fun A B => (A.encard : ℝ≥0∞) * mergeRate L A B)
  have e : lossP2 L β = rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) *
          ((A.encard : ℝ≥0∞) * mergeRate L A B.1)) := by
    unfold lossP2
    congr 1
    funext ω A
    exact tsum_congr fun B => by ring
  rw [e, ← h]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (rowSum_lt_top hβ 2)
  refine tsum_le_tsum fun B => ?_
  have hW := mergeRate_le_encard L (cluster ω 0) B.1
  calc _ = (B.1.encard : ℝ≥0∞) * (((cluster ω 0).encard : ℝ≥0∞) *
        (mergeRate L (cluster ω 0) B.1 * mergeRate L (cluster ω 0) B.1)) := by ring
    _ ≤ (B.1.encard : ℝ≥0∞) * (((cluster ω 0).encard : ℝ≥0∞) *
        (((cluster ω 0).encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1)) := by gcongr
    _ = _ := by ring

private theorem finLift_nonneg {g : Finset (Fin 6 → ℤ) → ℝ} (hg : ∀ A, 0 ≤ g A) (K : Set (Fin 6 → ℤ)) :
    0 ≤ finLift g K := by
  unfold finLift
  split_ifs
  exacts [hg _, le_rfl]

private theorem finLift_add (g h : Finset (Fin 6 → ℤ) → ℝ) (K : Set (Fin 6 → ℤ)) :
    finLift (fun A => g A + h A) K = finLift g K + finLift h K := by
  unfold finLift
  split_ifs <;> simp

private theorem aesm_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {g : Finset (Fin 6 → ℤ) → ℝ} (hg : ∀ A, 0 ≤ g A) :
    AEStronglyMeasurable (fun ω => finLift g (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  have h := (aemeasurable_comp_cluster' hβ (fun K => ENNReal.ofReal (finLift g K))).ennreal_toReal
  have h' : AEMeasurable (fun ω => finLift g (cluster ω 0)) (percolationMeasure L β) :=
    h.congr (ae_of_all _ fun ω => ENNReal.toReal_ofReal (finLift_nonneg hg _))
  exact (h'.div measurable_encard_cluster.ennreal_toReal.aemeasurable).aestronglyMeasurable

private theorem integrable_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {g : Finset (Fin 6 → ℤ) → ℝ} (c : ℝ) (hc : 0 ≤ c) (hg : ∀ A, 0 ≤ g A)
    (hgc : ∀ A : Finset (Fin 6 → ℤ), g A ≤ c * (A.card : ℝ) ^ 3) :
    Integrable (fun ω => finLift g (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) := by
  have hi : Integrable (fun ω => c * (((cluster ω 0).encard : ℝ≥0∞).toReal) ^ 2)
      (percolationMeasure L β) := by
    refine Integrable.const_mul ?_ c
    have := integrable_toReal_of_lintegral_ne_top (μ := percolationMeasure L β)
      (f := fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
      (measurable_encard_cluster.pow_const 2).aemeasurable (lintegral_encard_pow_lt_top hβ 2).ne
    simpa [ENNReal.toReal_pow] using this
  refine hi.mono' (aesm_fin hβ hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (finLift_nonneg hg _) ENNReal.toReal_nonneg)]
  by_cases hf : (cluster ω 0).Finite
  · have hcard : (((cluster ω 0).encard : ℝ≥0∞).toReal) = (hf.toFinset.card : ℝ) := by
      simp [hf.encard_eq_coe_toFinset_card]
    have hpos : (0 : ℝ) < hf.toFinset.card := by
      exact_mod_cast Finset.card_pos.2 ⟨0, by simpa using mem_cluster_self ω 0⟩
    rw [hcard, div_le_iff₀ hpos]
    simp only [finLift, hf, dite_true]
    calc _ ≤ c * (hf.toFinset.card : ℝ) ^ 3 := hgc _
      _ = _ := by ring
  · simp [finLift, hf]
    positivity

private theorem offDeficit_eq_zero {L : ℕ} {β : ℝ≥0} {U : Finset (Fin 6 → ℤ)} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) {u v : Fin 6 → ℤ} (h : u ∈ U ∨ v ∈ U) :
    offDeficit L β U k l u v = 0 := by
  unfold offDeficit
  rcases h with h | h
  · simp [offMoment_of_mem L β h hk, clusterOff_of_mem h, hk]
  · simp [offMoment_of_mem L β h hl, clusterOff_of_mem h, hl]

private theorem offMoment_le_vol (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) {k : ℕ} (hk : k ≠ 0)
    (x : Fin 6 → ℤ) : offMoment L β A k x ≤ volumeMoment L β k := by
  by_cases hx : x ∈ A
  · simp [offMoment_of_mem L β hx hk]
  · exact Auxiliary49.offMoment_le_volumeMoment L β A k x hx

private theorem bd_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    0 ≤ boundaryDeficit L β A k l :=
  Auxiliary47.boundaryDeficit_nonneg_of_off L β
    (fun U k l hk hl x y => Auxiliary47.offDeficit_nonneg hβ U k l hk hl x y) A k l hk hl

private theorem bd_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) :
    boundaryDeficit L β A k l ≤
      (A.card : ℝ) ^ 2 * ((volumeMoment L β k).toReal * (volumeMoment L β l).toReal) := by
  let S := Auxiliary47.attachCandidatesOff L A
  set c := (volumeMoment L β k).toReal * (volumeMoment L β l).toReal with hc
  have hq : ∀ x y, offDeficit L β A k l x y ≤ c := fun x y =>
    (sub_le_self _ ENNReal.toReal_nonneg).trans (mul_le_mul
      (ENNReal.toReal_mono (volumeMoment_lt_top hβ k).ne (offMoment_le_vol L β A hk x))
      (ENNReal.toReal_mono (volumeMoment_lt_top hβ l).ne (offMoment_le_vol L β A hl y))
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hw : ∑ x ∈ S, attachWeight L A x ≤ A.card := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [attachWeight, interaction]
    · exact Auxiliary47.attachWeight_sum_le_card hL A
  have hw0 : 0 ≤ ∑ x ∈ S, attachWeight L A x := Finset.sum_nonneg fun x _ => attachWeight_nonneg L A x
  have hc0 : 0 ≤ c := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hred : boundaryDeficit L β A k l = ∑ x ∈ S, ∑ y ∈ S,
      attachWeight L A x * attachWeight L A y * offDeficit L β A k l x y := by
    unfold boundaryDeficit
    exact Auxiliary47.double_tsum_eq_finite S _
      (fun x hx y => by simp [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx])
      (fun y hy x => by simp [Auxiliary47.attachWeight_zero_of_notMem_off L A y hy])
  rw [hred]
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, attachWeight L A x * attachWeight L A y * c :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hq x y)
            (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
    _ = (∑ x ∈ S, attachWeight L A x) ^ 2 * c := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr

private theorem sq_le_cube (n : ℕ) : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact pow_le_pow_right₀ (by exact_mod_cast h) (by norm_num)

private theorem integrable_marked {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1)
      (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 2) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  have h0 : ∀ k l : ℕ, 0 ≤ (volumeMoment L β k).toReal * (volumeMoment L β l).toReal := fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨integrable_fin hβ ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal)
    (h0 1 1) (fun A => mul_nonneg (Nat.cast_nonneg _) (bd_nonneg hβ A 1 1 le_rfl le_rfl))
    fun A => ?_, integrable_fin hβ ((volumeMoment L β 1).toReal * (volumeMoment L β 2).toReal)
    (h0 1 2) (fun A => bd_nonneg hβ A 1 2 le_rfl (by norm_num)) fun A => ?_⟩
  · calc _ ≤ (A.card : ℝ) * ((A.card : ℝ) ^ 2 * _) := by
          gcongr; exact bd_le hβ A one_ne_zero one_ne_zero
      _ = _ := by ring
  · exact (bd_le hβ A one_ne_zero two_ne_zero).trans (by
      have := h0 1 2; nlinarith [sq_le_cube A.card])

private theorem pathSum_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℕ)
    (g : (Fin 1 → Finset (Fin 6 → ℤ)) → E) (ω : Bond → Bool) :
    F16.pathSum L 1 g ω (cluster ω 0) = finLift (fun A => g fun _ => A) (cluster ω 0) := by
  unfold F16.pathSum finLift
  by_cases hf : (cluster ω 0).Finite
  · simp only [hf, dite_true]
    rw [tsum_eq_single ⟨fun _ => hf.toFinset, ⟨fun _ => ⟨0, hf.coe_toFinset.symm⟩, fun _ _ _ => Subsingleton.elim _ _,
      by simp⟩⟩]
    · simp [pathWeight_one]
    · rintro ⟨A, hA⟩ hne
      have : A = fun _ => hf.toFinset := funext fun j => by
        rw [Subsingleton.elim j 0]; exact Finset.coe_injective hA.2.2
      exact absurd (Subtype.ext this) hne
  · simp [hf]

private theorem pathEnd_eq {L : ℕ} {β : ℝ≥0} (A : Finset (Fin 6 → ℤ)) (p q : ℕ+) :
    pathEndDeficit L β A A A p q = boundaryDeficit L β A p q := by
  unfold pathEndDeficit boundaryDeficit
  have hz : ∀ u v, u ∈ A ∨ v ∈ A →
      attachWeight L A u * attachWeight L A v * offDeficit L β A p q u v = 0 := fun u v h => by
    rw [offDeficit_eq_zero p.ne_zero q.ne_zero h, mul_zero]
  have h1 : ∀ u, ∑' v, attachWeight L A u * attachWeight L A v * offDeficit L β A p q u v =
      ∑' v : {v // v ∉ A}, attachWeight L A u * attachWeight L A v * offDeficit L β A p q u v :=
    fun u => (tsum_subtype_eq_of_support_subset (s := {v | v ∉ A}) fun v hv => by
      by_contra h; exact hv (hz u v (Or.inr (not_not.1 h)))).symm
  simp_rw [h1]
  exact (tsum_subtype_eq_of_support_subset (s := {u | u ∉ A}) fun u hu => by
    by_contra h
    exact hu (by simp [hz u _ (Or.inl (not_not.1 h))])).symm

private theorem marked_second {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clusterAverageReal L β (finLift fun A =>
      (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2) =
      markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1 := by
  unfold markedPathDeficit secondMomentPathDeficit rootBracketReal clusterAverageReal
  simp_rw [pathSum_one]
  simp only [pathUnion, Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion,
    pathEnd_eq, PNat.val_ofNat]
  rw [← integral_add (integrable_marked hβ).1 (integrable_marked hβ).2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [finLift_add, add_div]

private theorem tsum_sub_eq {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (A : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → M) (h : ∀ x ∈ A, f x = 0) :
    ∑' x : {x : Fin 6 → ℤ // x ∉ A}, f x = ∑' x, f x :=
  tsum_subtype_eq_of_support_subset (s := {x | x ∉ A}) fun x hx => by
    by_contra h'; exact hx (h x (not_not.1 h'))

private theorem vd_eq_zero {L : ℕ} {β : ℝ≥0} {A : Finset (Fin 6 → ℤ)} {x y : Fin 6 → ℤ}
    (h : x ∈ A ∨ y ∈ A) (x' y' : Fin 6 → ℤ) : vertexDeficit L β A x x' y y' = 0 := by
  unfold vertexDeficit twoPointOff
  rcases h with h | h <;> simp [clusterOff_of_mem h]

private theorem norm_phase (k : EuclideanSpace ℝ (Fin 6)) (w : Fin 6 → ℤ) :
    ‖F16.latticePhase k w‖ = 1 := by
  simp [F16.latticePhase]

private def shear : ((Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ ((Fin 6 → ℤ) × (Fin 6 → ℤ)) where
  toFun p := (p.2, p.2 + p.1)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private noncomputable def qd (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (d : Fin 6 → ℤ) : ℝ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
    attachWeight L A x * attachWeight L A y * ∑' u, vertexDeficit L β A x u y (u + d)

private theorem phase_inner {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (k : EuclideanSpace ℝ (Fin 6)) (u v : Fin 6 → ℤ) :
    ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β A u z v y : ℂ) =
      ∑' d, F16.latticePhase k d * ((∑' z, vertexDeficit L β A u z v (z + d) : ℝ) : ℂ) := by
  have hs := (Auxiliary47.offDeficit_one_eq_tsum_vertex hβ A u v).1
  have hF : Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      F16.latticePhase k (p.2 - p.1) * (vertexDeficit L β A u p.1 v p.2 : ℂ)) :=
    Summable.of_norm_bounded hs fun p => by
      rw [norm_mul, norm_phase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg L β A u p.1 v p.2)]
  calc _ = ∑' p, _ := hF.tsum_prod.symm
    _ = ∑' q, _ := (shear.tsum_eq _).symm
    _ = ∑' d, ∑' z, _ := ((shear.summable_iff.2 hF).tsum_prod)
    _ = _ := tsum_congr fun d => by
      simp only [Function.comp, shear, Equiv.coe_fn_mk, add_sub_cancel_left, tsum_mul_left,
        Complex.ofReal_tsum]

private theorem phasedEnd_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (k : EuclideanSpace ℝ (Fin 6)) :
    phasedPathEndDeficit L β A A A k =
      ∑' d, (qd L β A d : ℂ) * F16.latticePhase k d := by
  set S := Auxiliary47.attachCandidates L A
  set R : (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ := fun u v d =>
    ∑' z, vertexDeficit L β A u z v (z + d) with hR
  have hRs : ∀ u v, Summable (R u v) := fun u v => Auxiliary47.summable_displacement_section hβ A u v
  have hR0 : ∀ u v d, (u ∈ A ∨ v ∈ A) → R u v d = 0 := fun u v d h => by
    simp [hR, vd_eq_zero h]
  have hw : ∀ x ∉ S, attachWeight L A x = 0 := fun x hx => Auxiliary47.attachWeight_zero_of_notMem L A x hx
  have hq : ∀ d, qd L β A d =
      ∑ x ∈ S, ∑ y ∈ S, attachWeight L A x * attachWeight L A y * R x y d := by
    intro d
    calc qd L β A d = ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
          attachWeight L A x * attachWeight L A y * R x y d := rfl
      _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y, attachWeight L A x * attachWeight L A y * R x y d :=
        tsum_congr fun x => tsum_sub_eq A (fun y => attachWeight L A x * attachWeight L A y * R x y d)
          (fun y hy => by simp [hR0 x y d (Or.inr hy)])
      _ = ∑' x, ∑' y, attachWeight L A x * attachWeight L A y * R x y d :=
        tsum_sub_eq A (fun x => ∑' y, attachWeight L A x * attachWeight L A y * R x y d)
          (fun x hx => by simp [hR0 x _ d (Or.inl hx)])
      _ = _ := Auxiliary47.double_tsum_eq_finite S _ (fun x hx y => by simp [hw x hx])
          (fun y hy x => by simp [hw y hy])
  have hsum : ∀ x y, Summable (fun d => ((attachWeight L A x * attachWeight L A y * R x y d : ℝ) : ℂ) *
      F16.latticePhase k d) := fun x y => Summable.of_norm_bounded
    (((hRs x y).norm).mul_left (|attachWeight L A x * attachWeight L A y|)) fun d => by
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, norm_mul, Real.norm_eq_abs]
  unfold phasedPathEndDeficit
  simp_rw [phase_inner hβ A k]
  simp_rw [hq, Complex.ofReal_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun x _ => summable_sum fun y _ => hsum x y]
  rw [tsum_eq_sum (s := S) fun u hu => by simp [hw u hu]]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Summable.tsum_finsetSum fun y _ => hsum u y,
    tsum_eq_sum (s := S) fun v hv => by simp [hw v hv]]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun d => ?_
  simp only [hR, Complex.ofReal_mul, Complex.ofReal_tsum]
  ring

private theorem qd_nonneg (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (d : Fin 6 → ℤ) :
    0 ≤ qd L β A d :=
  tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
    (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
    (tsum_nonneg fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u + d))

private theorem qd_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) :
    Summable (qd L β A) ∧ ∑' d, qd L β A d = boundaryDeficit L β A 1 1 :=
  Auxiliary47.qDispAt_eq_boundaryDeficit hβ A

private theorem bd11_cube {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) : boundaryDeficit L β A 1 1 ≤
      ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal) * (A.card : ℝ) ^ 3 :=
  (bd_le hβ A one_ne_zero one_ne_zero).trans (by
    have := mul_nonneg (ENNReal.toReal_nonneg (a := volumeMoment L β 1))
      (ENNReal.toReal_nonneg (a := volumeMoment L β 1))
    nlinarith [sq_le_cube A.card])

private theorem lossQDisp_eq (L : ℕ) (β : ℝ≥0) (d : Fin 6 → ℤ) :
    lossQDisp L β d = clusterAverageReal L β (finLift fun A => qd L β A d) := by
  unfold lossQDisp qd
  congr 1
  funext K
  unfold finLift
  split_ifs with hK
  · simp_rw [Auxiliary47.displacement_term_eq_vertexDeficit]
  · rfl

private theorem phasedPath_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hQ : Summable (lossQDisp L β)) (k : EuclideanSpace ℝ (Fin 6)) :
    phasedPathDeficit L β 1 k = ∑' d, (lossQDisp L β d : ℂ) * F16.latticePhase k d := by
  let q : (Fin 6 → ℤ) → (Bond → Bool) → ℝ := fun d ω =>
    finLift (fun A => qd L β A d) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
  have hq0 : ∀ d ω, 0 ≤ q d ω := fun d ω =>
    div_nonneg (finLift_nonneg (fun A => qd_nonneg L β A d) _) ENNReal.toReal_nonneg
  have hqi : ∀ d, Integrable (q d) (percolationMeasure L β) := fun d =>
    integrable_fin hβ _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun A => qd_nonneg L β A d) fun A => ((qd_sum hβ A).1.le_tsum d
        (fun j _ => qd_nonneg L β A j)).trans (by
          rw [(qd_sum hβ A).2]; exact bd11_cube hβ A)
  let F : (Fin 6 → ℤ) → (Bond → Bool) → ℂ := fun d ω => (q d ω : ℂ) * F16.latticePhase k d
  have hnorm : ∀ d ω, ‖F d ω‖ = q d ω := fun d ω => by
    simp [F, norm_phase, Real.norm_of_nonneg (hq0 d ω)]
  have hsum : Summable fun d => ∫ ω, ‖F d ω‖ ∂percolationMeasure L β := by
    simp_rw [hnorm]
    exact hQ.congr fun d => by rw [lossQDisp_eq]; rfl
  have h := integral_tsum_of_summable_integral_norm (fun d => (hqi d).ofReal.mul_const
    (F16.latticePhase k d)) hsum
  unfold phasedPathDeficit rootBracketComplex
  simp_rw [pathSum_one]
  simp only [pathUnion, Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion]
  have hpt : ∀ ω, finLift (fun A => phasedPathEndDeficit L β A A A k) (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = ∑' d, F d ω := by
    intro ω
    by_cases hf : (cluster ω 0).Finite
    · simp only [finLift, hf, dite_true, phasedEnd_eq hβ, F, q, ← tsum_div_const]
      refine tsum_congr fun d => ?_
      simp only [Complex.ofReal_div]
      ring
    · simp [finLift, hf, F, q]
  simp_rw [hpt]
  refine Eq.trans h.symm ?_
  refine tsum_congr fun d => ?_
  rw [integral_mul_const, integral_ofReal, lossQDisp_eq]
  rfl

private theorem fiber_sum {ι : Type*} (w : ι → ℝ≥0∞) (hw : ∑' i, w i ≠ ⊤) (d : ι → Fin 6 → ℤ)
    (c : (Fin 6 → ℤ) → ℂ) (hc : ∀ z, ‖c z‖ ≤ 1) :
    Summable (fun i => ((w i).toReal : ℂ) * c (d i)) ∧
    ∑' z, (((∑' i, if d i = z then w i else 0).toReal : ℝ) : ℂ) * c z =
      ∑' i, ((w i).toReal : ℂ) * c (d i) := by
  have hwi : ∀ i, w i ≠ ⊤ := fun i => ne_top_of_le_ne_top hw (le_tsum w i)
  have hs : Summable fun i => ((w i).toReal : ℂ) * c (d i) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hw) fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hc _)
  refine ⟨hs, ?_⟩
  have hsum : Summable fun p : (Σ z, {i // d i = z}) => ((w (Equiv.sigmaFiberEquiv d p)).toReal : ℂ) *
      c (d (Equiv.sigmaFiberEquiv d p)) := (Equiv.sigmaFiberEquiv d).summable_iff.2 hs
  rw [← (Equiv.sigmaFiberEquiv d).tsum_eq (fun i => ((w i).toReal : ℂ) * c (d i)), hsum.tsum_sigma]
  refine tsum_congr fun z => ?_
  have h1 : (∑' i, if d i = z then w i else 0) = ∑' i : {i // d i = z}, w i := by
    have := tsum_subtype {i | d i = z} w
    simp only [Set.indicator] at this
    convert this.symm using 2
    funext i
    simp
  rw [h1, ENNReal.tsum_toReal_eq fun i => hwi _, Complex.ofReal_tsum, ← tsum_mul_right]
  exact tsum_congr fun i => by simp [Equiv.sigmaFiberEquiv, i.2]

private noncomputable def pRow (L : ℕ) (z : Fin 6 → ℤ) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    mergeRate L (cluster ω 0) B.1 ^ 2 * ∑' u : cluster ω 0, ∑' v : B.1,
      if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0

private abbrev PairIdx (ω : Bond → Bool) :=
  Σ B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0}, (cluster ω 0) × B.1

private theorem pRow_phase (L : ℕ) (ω : Bond → Bool) (k : EuclideanSpace ℝ (Fin 6))
    (hw : ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      mergeRate L (cluster ω 0) B.1 ^ 2 * ((cluster ω 0).encard * (B.1.encard : ℝ≥0∞)) ≠ ⊤) :
    ∑' t : cycleTuples 2 ω (cluster ω 0), ((cycleWeight L (t : Fin 2 → Set (Fin 6 → ℤ))).toReal : ℂ) *
      ∑' x : (t : Fin 2 → Set (Fin 6 → ℤ)) 0, ∑' y : (t : Fin 2 → Set (Fin 6 → ℤ)) 1,
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid ((y : Fin 6 → ℤ) - x)) : ℝ)) =
    ∑' z, ((pRow L z ω).toReal : ℂ) * F16.latticePhase k z := by
  let w : PairIdx ω → ℝ≥0∞ := fun i => mergeRate L (cluster ω 0) i.1.1 ^ 2
  let d : PairIdx ω → Fin 6 → ℤ := fun i => (i.2.2 : Fin 6 → ℤ) - i.2.1
  have hw' : ∑' i, w i ≠ ⊤ := by
    convert hw using 1
    rw [tsum_sigma']
    refine tsum_congr fun B => ?_
    rw [tsum_prod']
    simp only [w, ENNReal.tsum_set_const]
    ring
  have e1 : ∀ z, pRow L z ω = ∑' i, if d i = z then w i else 0 := by
    intro z
    rw [tsum_sigma']
    refine tsum_congr fun B => ?_
    rw [tsum_prod']
    simp only [w, d]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun v => by split_ifs <;> simp
  simp_rw [e1]
  rw [(fiber_sum w hw' d _ fun z => (norm_phase k z).le).2]
  have hs := (fiber_sum w hw' d _ fun z => (norm_phase k z).le).1
  have hA : cluster ω 0 ∈ clusters ω := ⟨0, rfl⟩
  refine ((pairEquiv ω _ hA).tsum_eq (fun t : cycleTuples 2 ω (cluster ω 0) =>
    ((cycleWeight L (t : Fin 2 → Set (Fin 6 → ℤ))).toReal : ℂ) *
      ∑' x : (t : Fin 2 → Set (Fin 6 → ℤ)) 0, ∑' y : (t : Fin 2 → Set (Fin 6 → ℤ)) 1,
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid ((y : Fin 6 → ℤ) - x)) : ℝ)))).symm.trans ?_
  rw [hs.tsum_sigma]
  refine tsum_congr fun B => ?_
  rw [(hs.sigma_factor B).tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have h0 : finRotate 2 0 = 1 := rfl
  have h1 : finRotate 2 1 = 0 := rfl
  simp only [w, d, pairEquiv, cycleWeight, Fin.prod_univ_two, Equiv.coe_fn_mk, h0, h1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Auxiliary45.mergeRate_symm L B.1 (cluster ω 0), ← pow_two]
  rfl

private theorem fourier_P {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) :
    ∑' z, ((lossPDisp L β z).toReal : ℂ) * F16.latticePhase k z = phasedCycleSum L β 2 1 k := by
  have hP := Auxiliary47.lossPDisp_mass hβ
  have hPt := lossP_lt_top hβ
  have hrow : ∀ z, AEMeasurable (fun ω => pRow L z ω / ((cluster ω 0).encard : ℝ≥0∞))
      (percolationMeasure L β) := fun z =>
    (Auxiliary45.aemeasurable_pair_row hβ (fun A B => mergeRate L A B ^ 2 *
      ∑' u : A, ∑' v : B, if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0)).div
      measurable_encard_cluster.aemeasurable
  have hfin : ∀ z, ∫⁻ ω, pRow L z ω / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ :=
    fun z => ((le_tsum (lossPDisp L β) z).trans_lt (hP ▸ hPt)).ne
  let F : (Fin 6 → ℤ) → (Bond → Bool) → ℂ := fun z ω =>
    (((pRow L z ω / ((cluster ω 0).encard : ℝ≥0∞)).toReal : ℝ) : ℂ) * F16.latticePhase k z
  have hint : ∀ z, Integrable (F z) (percolationMeasure L β) := fun z =>
    (integrable_toReal_of_lintegral_ne_top (hrow z) (hfin z)).ofReal.mul_const _
  have hint' : ∀ z, ∫ ω, (pRow L z ω / ((cluster ω 0).encard : ℝ≥0∞)).toReal
      ∂percolationMeasure L β = (lossPDisp L β z).toReal := fun z =>
    integral_toReal (hrow z) (ae_lt_top' (hrow z) (hfin z))
  have hsum : Summable fun z => ∫ ω, ‖F z ω‖ ∂percolationMeasure L β := by
    simp only [F, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      hint']
    exact ENNReal.summable_toReal (hP ▸ hPt.ne)
  have h := integral_tsum_of_summable_integral_norm hint hsum
  have hX := ae_lt_top' ((Auxiliary45.aemeasurable_pair_row hβ (fun A B =>
    (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B ^ 2)).div
    measurable_encard_cluster.aemeasurable) hPt.ne
  unfold phasedCycleSum rootBracketComplex
  have hae : ∀ᵐ ω ∂percolationMeasure L β, (∑' t : cycleTuples 2 ω (cluster ω 0),
      ((cycleWeight L (t : Fin 2 → Set (Fin 6 → ℤ))).toReal : ℂ) *
      ∑' x : (t : Fin 2 → Set (Fin 6 → ℤ)) 0, ∑' y : (t : Fin 2 → Set (Fin 6 → ℤ)) 1,
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid ((y : Fin 6 → ℤ) - x)) : ℝ))) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = ∑' z, F z ω := by
    filter_upwards [hX, ae_encard_cluster_ne_top hβ] with ω h1 h2
    have h0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have hXt := ENNReal.mul_lt_top (by simpa only [Pi.div_apply] using h1) (lt_top_iff_ne_top.2 h2)
    rw [ENNReal.div_mul_cancel h0 h2] at hXt
    have hw : (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B.1 ^ 2 * ((cluster ω 0).encard * (B.1.encard : ℝ≥0∞))) ≠ ⊤ :=
      ne_of_eq_of_ne (tsum_congr fun B => by ring) hXt.ne
    rw [pRow_phase L ω k hw, ← tsum_div_const]
    refine tsum_congr fun z => ?_
    simp only [F, ENNReal.toReal_div, Complex.ofReal_div]
    ring
  rw [integral_congr_ae hae]
  refine Eq.trans ?_ h
  refine tsum_congr fun z => ?_
  simp only [F]
  rw [integral_mul_const]
  congr 1
  exact ((integral_ofReal (𝕜 := ℂ)).trans (congrArg _ (hint' z))).symm

private theorem hQ_all {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h : lossQDisp 0 β = 0 := funext fun z => by
      simp [lossQDisp, attachWeight, interaction, clusterAverageReal, finLift]
    have h' : lossQ 0 β = 0 := by
      simp [lossQ, boundaryDeficit, attachWeight, interaction, clusterAverageReal, finLift]
    simp only [h, h', Pi.zero_apply, tsum_zero, and_true]
    exact summable_zero
  · exact Auxiliary47.lossQDisp_summable_and_mass hL hβ

private theorem summable_phase {f : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f)
    (k : EuclideanSpace ℝ (Fin 6)) : Summable fun z => (f z : ℂ) * F16.latticePhase k z :=
  Summable.of_norm_bounded hf fun z => by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 z)]

end Auxiliary555

theorem rank_one_path_deficit_loss_identities
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) :
    let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2
    let transform := fun z => (lossRDisp L β z : ℂ) * F16.latticePhase k z
    lossP L β = cycleSum L β 2 (markVector [0, 1]) ∧ lossP L β < ⊤ ∧
    lossQ L β = pathDeficit L β 1 ∧
    lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]) ∧ lossP2 L β < ⊤ ∧
    Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clusterAverageReal L β f = markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1 ∧
    Summable transform ∧
    (∑' z, transform z) = phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k := by
  intro f transform
  have hQ := Auxiliary555.hQ_all hβ
  have hP := Auxiliary47.lossPDisp_mass hβ
  have hPt := Auxiliary555.lossP_lt_top hβ
  have hPs : Summable fun z => (lossPDisp L β z).toReal := ENNReal.summable_toReal (hP ▸ hPt.ne)
  have hP0 : ∀ z, 0 ≤ (lossPDisp L β z).toReal := fun z => ENNReal.toReal_nonneg
  have hQ0 := Auxiliary47.lossQDisp_nonneg L β
  have hs1 := Auxiliary555.summable_phase hP0 hPs k
  have hs2 := Auxiliary555.summable_phase hQ0 hQ.1 k
  have hs : Summable transform := by
    convert hs1.add (hs2.mul_left 2) using 2 with z
    simp only [transform, lossRDisp]; push_cast; ring
  refine ⟨Auxiliary555.lossP_eq L β, hPt, ?_, Auxiliary555.lossP2_eq L β, Auxiliary555.lossP2_lt_top hβ, ?_,
    Auxiliary555.marked_second hβ, hs, ?_⟩
  · have h1 : ∀ d, F16.latticePhase 0 d = 1 := fun d => by simp [F16.latticePhase]
    unfold pathDeficit
    simp_rw [Auxiliary555.phasedPath_one hβ hQ.1 0, h1, mul_one]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re, hQ.2]
  · exact ((Auxiliary555.integrable_marked hβ).1.add (Auxiliary555.integrable_marked hβ).2).congr
      (ae_of_all _ fun ω => by simp only [f, Pi.add_apply, Auxiliary555.finLift_add, add_div])
  · rw [← Auxiliary555.fourier_P hβ k, Auxiliary555.phasedPath_one hβ hQ.1 k, ← tsum_mul_left,
      ← hs1.tsum_add (hs2.mul_left 2)]
    refine tsum_congr fun z => ?_
    simp only [transform, lossRDisp]; push_cast; ring

end Z6

end
