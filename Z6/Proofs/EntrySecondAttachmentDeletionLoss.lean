module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.RootedLaw

/-! # Lost-volume bound for the second attachment moment -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace EntrySecondDeletion

theorem off_le (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    offMoment L β A 2 x ≤ volumeMoment L β 2 := by
  by_cases hx : x ∈ A
  · rw [offMoment_of_mem L β hx (by norm_num)]; exact bot_le
  simp only [offMoment, clusterOff_of_notMem hx, volumeMoment]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change ((cluster (closeAt A ω) x).encard : ℝ≥0∞) ^ 2 ≤
        ((cluster ω x).encard : ℝ≥0∞) ^ 2
      gcongr
      intro y hy
      exact isUpperSet_connection x y (Auxiliary13.closeAt_le A ω) hy
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x
        (fun s => ((s.encard : ℝ≥0∞) ^ 2))
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

theorem off_empty (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    offMoment L β ∅ 2 x = volumeMoment L β 2 := by
  have hc : ∀ ω : Bond → Bool, closeAt (∅ : Finset (Fin 6 → ℤ)) ω = ω := by
    intro ω; funext e; simp [closeAt]
  simp only [offMoment, clusterOff_of_notMem (Finset.notMem_empty x), hc, volumeMoment]
  have h := lintegral_cluster_add L β 0 x
    (fun s => ((s.encard : ℝ≥0∞) ^ 2))
  simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

theorem hrow (L : ℕ) (hL : 1 ≤ L) (a : Fin 6 → ℤ) :
    ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
  calc
    _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
      (Equiv.subRight a).tsum_eq _
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) hL]
      simp

theorem attach_eq (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    attachMoment L β A 2 =
      ∑ a ∈ A, ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) * offMoment L β A 2 x := by
  unfold attachMoment
  have hsupp : Function.support (fun x : Fin 6 → ℤ =>
      ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x) ⊆ {x | x ∉ A} := by
    intro x hx hxA
    exact hx (by simp [offMoment_of_mem L β hxA (by norm_num : (2 : ℕ) ≠ 0)])
  refine (tsum_subtype_eq_of_support_subset (f := fun x : Fin 6 → ℤ =>
    ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x) hsupp).trans ?_
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem marked_symm (L : ℕ) (β : ℝ≥0) (a b : Fin 6 → ℤ) :
    volumeMarkedTwoPoint L β (a - b) = volumeMarkedTwoPoint L β (b - a) := by
  rw [← Auxiliary474.lintegral_marked_at L β b a, ← Auxiliary474.lintegral_marked_at L β a b]
  have hset : {η : Bond → Bool | a ∈ cluster η b} = {η | b ∈ cluster η a} := by
    ext η; exact mem_cluster_comm η b a
  rw [hset]
  refine setLIntegral_congr_fun ?_ ?_
  · exact Auxiliary474.measurableSet_mem_cluster_at a b
  · intro η hη
    have hη' : b ∈ cluster η a := hη
    show ((cluster η b).encard : ℝ≥0∞) = ((cluster η a).encard : ℝ≥0∞)
    rw [cluster_eq_of_mem hη']

end EntrySecondDeletion

theorem entry_second_attachment_deletion_loss {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) :
    let χ := susceptibility L β
    let m₂ := volumeMoment L β 2
    let J := fun z => ENNReal.ofReal (interaction L z)
    let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ twoPoint L β) z +
      χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
    let S₂ := attachMoment L β A 2
    m₂ < ⊤ ∧ S₂ ≤ (A.card : ℝ≥0∞) * m₂ ∧
      (A.card : ℝ≥0∞) * m₂ - S₂ ≤ pairEnergySum k₂ A := by
  intro χ m₂ J k₂ S₂
  have hcard : (A.card : ℝ≥0∞) * m₂ = ∑ a ∈ A, ∑' x : Fin 6 → ℤ, J (x - a) * m₂ := by
    simp only [J, ENNReal.tsum_mul_right, EntrySecondDeletion.hrow L hL, one_mul,
      Finset.sum_const, nsmul_eq_mul]
  refine ⟨volumeMoment_lt_top hβ 2, ?_, ?_⟩
  · show attachMoment L β A 2 ≤ _
    rw [hcard, EntrySecondDeletion.attach_eq]
    refine Finset.sum_le_sum fun a _ => tsum_le_tsum fun x => ?_
    exact mul_le_mul_right (EntrySecondDeletion.off_le L β A x) _
  · -- upper bound
    have hker : ∀ a w : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, J (x - a) *
        (twoPoint L β (w - x) * m₂ + 2 * (χ * volumeMarkedTwoPoint L β (w - x))) ≤ k₂ (w - a) := by
      intro a w
      have e1 : ∀ f : (Fin 6 → ℤ) → ℝ≥0∞, (J ⋆ᵣ₊ f) (w - a) =
          ∑' x : Fin 6 → ℤ, J (x - a) * f (w - x) := by
        intro f
        rw [Auxiliary474.addConv_eq_tsum, ← (Equiv.addRight a).tsum_eq
          (fun x : Fin 6 → ℤ => J (x - a) * f (w - x))]
        refine tsum_congr fun y => ?_
        show J y * f (w - a - y) = J (y + a - a) * f (w - (y + a))
        rw [add_sub_cancel_right]
        congr 2
        abel
      have hT : ∑' x : Fin 6 → ℤ, J (x - a) * (twoPoint L β (w - x) * m₂) =
          m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a) := by
        rw [e1, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
      have hH : ∑' x : Fin 6 → ℤ, J (x - a) * (χ * volumeMarkedTwoPoint L β (w - x)) =
          χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a) := by
        rw [e1, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
      calc _ = ∑' x : Fin 6 → ℤ, (J (x - a) * (twoPoint L β (w - x) * m₂) +
            2 * (J (x - a) * (χ * volumeMarkedTwoPoint L β (w - x)))) :=
            tsum_congr fun x => by ring
        _ = m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a) +
            2 * (χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a)) := by
            rw [tsum_add, hT, ENNReal.tsum_mul_left, hH]
        _ ≤ k₂ (w - a) := by
            show _ ≤ 2 * (m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a) +
              χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a))
            have hX : m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a) ≤
                2 * (m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a)) := by
              rw [two_mul]; exact le_self_add
            calc _ ≤ 2 * (m₂ * (J ⋆ᵣ₊ twoPoint L β) (w - a)) +
                  2 * (χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a)) := by gcongr
              _ = _ := by rw [mul_add]
    have hpt : ∀ a x : Fin 6 → ℤ, J (x - a) * m₂ ≤ J (x - a) *
        (offMoment L β A 2 x + ∑ w ∈ A, (twoPoint L β (w - x) * m₂ +
          2 * (χ * volumeMarkedTwoPoint L β (w - x)))) := by
      intro a x
      refine mul_le_mul_right ?_ _
      have h := Auxiliary474.moment_two_step L β ∅ A x
      rw [EntrySecondDeletion.off_empty, Finset.empty_union] at h
      refine h.trans ?_
      gcongr with w hw
      rw [EntrySecondDeletion.marked_symm L β x w]
    rw [tsub_le_iff_left]
    show _ ≤ attachMoment L β A 2 + _
    rw [hcard, EntrySecondDeletion.attach_eq]
    calc ∑ a ∈ A, ∑' x : Fin 6 → ℤ, J (x - a) * m₂
        ≤ ∑ a ∈ A, ∑' x : Fin 6 → ℤ, J (x - a) *
          (offMoment L β A 2 x + ∑ w ∈ A, (twoPoint L β (w - x) * m₂ +
            2 * (χ * volumeMarkedTwoPoint L β (w - x)))) :=
          Finset.sum_le_sum fun a _ => tsum_le_tsum fun x => hpt a x
      _ = ∑ a ∈ A, ∑' x : Fin 6 → ℤ, J (x - a) * offMoment L β A 2 x +
          ∑ a ∈ A, ∑ w ∈ A, ∑' x : Fin 6 → ℤ, J (x - a) *
            (twoPoint L β (w - x) * m₂ + 2 * (χ * volumeMarkedTwoPoint L β (w - x))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hx : ∀ x : Fin 6 → ℤ, J (x - a) * (offMoment L β A 2 x +
              ∑ w ∈ A, (twoPoint L β (w - x) * m₂ +
                2 * (χ * volumeMarkedTwoPoint L β (w - x)))) =
              J (x - a) * offMoment L β A 2 x + ∑ w ∈ A, J (x - a) *
                (twoPoint L β (w - x) * m₂ + 2 * (χ * volumeMarkedTwoPoint L β (w - x))) :=
            fun x => by rw [mul_add, Finset.mul_sum]
          simp_rw [hx]
          rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          unfold pairEnergySum
          exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ => hker a w
