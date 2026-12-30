module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4

/-!
# The two-contact rerooting identity for a general translation-covariant test

Conditioning on the collapsed cluster `F` (independence of the exterior from the bonds meeting
`F`), then the mass transport exchanging the two clusters of an ordered pair.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary538

theorem hh_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) :
    hh L β F b c = ∫⁻ ω, gg F (fun A => wt L A b c) ω ∂percolationMeasure L β := by
  unfold hh
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_cluster_finite hβ] with ω hω
  exact sum_clustersOff_eq_gg F (fun A => wt L A b c) ω
    (fun y => (hω y).subset (cluster_closeAt_subset F ω y))

theorem sum_ne_eq {L : ℕ}
    (Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool))
    {Fs : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (hc : cluster ω 0 = (Fs : Set (Fin 6 → ℤ))) (hfin : ∀ y, (cluster ω y).Finite) :
    (∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ (Fs : Set (Fin 6 → ℤ))},
        GG L Φ int ω A.1 (Fs : Set (Fin 6 → ℤ))) =
      ∑ b ∈ Fs, ∑ c ∈ Fs, gg Fs (fun A => wt L A b c) ω * Φ (int Fs ω) Fs b c := by
  have hsum : ∀ b c : Fin 6 → ℤ,
      (∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ (Fs : Set (Fin 6 → ℤ))},
        wt L A.1 b c) = gg Fs (fun A => wt L A b c) ω := by
    intro b c
    rw [← sum_clustersOff_eq_gg Fs _ ω
      (fun y => (hfin y).subset (cluster_closeAt_subset Fs ω y))]
    exact tsum_congr_set_coe (fun A => wt L A b c) (clusters_ne_eq_clustersOff hc)
  simp only [GG, finLift_coe]
  rw [Summable.tsum_finsetSum (fun b _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum (fun c _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.tsum_mul_right, hsum]

/-- Conditioning on the cluster: for one finite set, both indicator integrals agree. -/
theorem indicator_integral_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool))
    (hΦm : ∀ (F : Finset (Fin 6 → ℤ)) b c, Measurable fun ω => Φ (int F ω) F b c)
    (hΦopen : ∀ (F : Finset (Fin 6 → ℤ)) b c ω,
      Φ (int F (openAt F ω)) F b c = Φ (int F ω) F b c)
    (Fs : Finset (Fin 6 → ℤ)) :
    ∫⁻ ω, {ω' : Bond → Bool | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))}.indicator
        (fun ω' => (∑ b ∈ Fs, ∑ c ∈ Fs, hh L β Fs b c * Φ (int Fs ω') Fs b c) /
          (Fs.card : ℝ≥0∞)) ω ∂percolationMeasure L β =
      ∫⁻ ω, {ω' : Bond → Bool | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))}.indicator
        (fun ω' => (∑ b ∈ Fs, ∑ c ∈ Fs,
          Φ (int Fs ω') Fs b c * gg Fs (fun A => wt L A b c) ω') /
          (Fs.card : ℝ≥0∞)) ω ∂percolationMeasure L β := by
  classical
  set S : Set (Bond → Bool) := {ω' | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))} with hSdef
  have hS : MeasurableSet S := measurableSet_cluster_eq 0 _
  set f : (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun b c =>
    S.indicator (fun ω' => Φ (int Fs ω') Fs b c) with hf
  have hfm : ∀ b c, Measurable (f b c) := fun b c => (hΦm Fs b c).indicator hS
  have hSopen : ∀ ω, ω ∈ S ↔ openAt Fs ω ∈ S := by
    intro ω
    have hag : ∀ e, meets Fs e → ω e = openAt Fs ω e := fun e he => by
      simp only [openAt, he, ite_true]
    constructor
    · exact fun h => cluster_eq_of_agree hag h
    · exact fun h => cluster_eq_of_agree (fun e he => (hag e he).symm) h
  have hfopen : ∀ b c ω, f b c ω = f b c (openAt Fs ω) := by
    intro b c ω
    simp only [hf, Set.indicator_apply, hSopen ω]
    split_ifs <;> simp [hΦopen]
  have hg := fun b c => measurable_gg Fs (measurable_wt L b c)
  have hP1 : ∀ ω, S.indicator (fun ω' => (∑ b ∈ Fs, ∑ c ∈ Fs, hh L β Fs b c * Φ (int Fs ω') Fs b c) /
      (Fs.card : ℝ≥0∞)) ω =
      (∑ b ∈ Fs, ∑ c ∈ Fs, hh L β Fs b c * f b c ω) / (Fs.card : ℝ≥0∞) := by
    intro ω
    by_cases hω : ω ∈ S <;> simp [hf, hω]
  have hP2 : ∀ ω, S.indicator (fun ω' => (∑ b ∈ Fs, ∑ c ∈ Fs,
      Φ (int Fs ω') Fs b c * gg Fs (fun A => wt L A b c) ω') / (Fs.card : ℝ≥0∞)) ω =
      (∑ b ∈ Fs, ∑ c ∈ Fs, f b c ω * gg Fs (fun A => wt L A b c) ω) / (Fs.card : ℝ≥0∞) := by
    intro ω
    by_cases hω : ω ∈ S <;> simp [hf, hω]
  simp only [hP1, hP2]
  simp only [div_eq_mul_inv]
  have n1 : ∀ b, Measurable fun ω => ∑ c ∈ Fs, hh L β Fs b c * f b c ω := fun b =>
    Finset.measurable_sum _ fun c _ => (hfm b c).const_mul _
  have n2 : ∀ b, Measurable fun ω => ∑ c ∈ Fs, f b c ω * gg Fs (fun A => wt L A b c) ω :=
    fun b => Finset.measurable_sum _ fun c _ => (hfm b c).mul (hg b c)
  have m1 : Measurable fun ω => ∑ b ∈ Fs, ∑ c ∈ Fs, hh L β Fs b c * f b c ω :=
    Finset.measurable_sum _ fun b _ => n1 b
  have m2 : Measurable fun ω => ∑ b ∈ Fs, ∑ c ∈ Fs, f b c ω * gg Fs (fun A => wt L A b c) ω :=
    Finset.measurable_sum _ fun b _ => n2 b
  rw [lintegral_mul_const _ m1, lintegral_mul_const _ m2]
  congr 1
  rw [lintegral_finsetSum Fs fun b _ => n1 b, lintegral_finsetSum Fs fun b _ => n2 b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum Fs fun c _ => (hfm b c).const_mul _]
  rw [lintegral_finsetSum Fs (f := fun c ω => f b c ω * gg Fs (fun A => wt L A b c) ω)
    fun c _ => (hfm b c).mul (hg b c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_const_mul _ (hfm b c),
    lintegral_mul_separated L β Fs (hfm b c) (hg b c) (hfopen b c)
      (fun ω => (gg_closeAt Fs _ ω).symm), ← hh_eq hβ Fs b c, mul_comm]

theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β)
    (Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool))
    (hΦm : ∀ (F : Finset (Fin 6 → ℤ)) b c, Measurable fun ω => Φ (int F ω) F b c)
    (hΦopen : ∀ (F : Finset (Fin 6 → ℤ)) b c ω,
      Φ (int F (openAt F ω)) F b c = Φ (int F ω) F b c)
    (hcov : ∀ (z : Fin 6 → ℤ) (ω : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ),
      Φ (int (F.map (Equiv.addLeft z).toEmbedding : Finset (Fin 6 → ℤ)) (shiftConfig z ω))
        (F.map (Equiv.addLeft z).toEmbedding) (z + b) (z + c) = Φ (int F ω) F b c) :
    rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, hh L β F b c * Φ (int F ω) F b c) =
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
          ∑' (_ : A) (_ : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              (ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F.val) *
                finLift (fun S => Φ (int F.val ω) S (y 0).val (y 1).val) F.val)) := by
  classical
  have hm := fun A B => measurable_GG (L := L) hΦm A B
  have hmt := pair_mt (L := L) (β := β) hβ (GG L Φ int) (fun z ω A B => GG_shift hcov z ω A B) hm
  have hII : ∀ᵐ ω ∂percolationMeasure L β,
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ cluster ω 0},
          ∑' (_ : cluster ω 0) (_ : F.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              (ENNReal.ofReal (normalizedVolume L β (cluster ω 0) / normalizedVolume L β F.val) *
                finLift (fun S => Φ (int F.val ω) S (y 0).val (y 1).val) F.val)) /
          ((cluster ω 0).encard : ℝ≥0∞) =
        (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ cluster ω 0},
          GG L Φ int ω (cluster ω 0) F.1) / ((cluster ω 0).encard : ℝ≥0∞) := by
    filter_upwards [ae_all_cluster_finite hβ] with ω hω
    congr 1
    refine tsum_congr fun F => ?_
    obtain ⟨x, hx⟩ := F.2.1
    have hFne : F.1.Nonempty := ⟨x, hx ▸ mem_cluster_self ω x⟩
    exact term_eq L β hζ Φ int ω (cluster ω 0) (hω 0) ⟨0, mem_cluster_self ω 0⟩ F.1
      (hx ▸ hω x) hFne
  unfold rootBracket
  rw [lintegral_congr_ae hII, hmt]
  have hcard : ∀ Fs : Finset (Fin 6 → ℤ),
      (((Fs : Set (Fin 6 → ℤ)).encard : ℕ∞) : ℝ≥0∞) = (Fs.card : ℝ≥0∞) := by
    intro Fs
    rw [Set.encard_coe_eq_coe_finsetCard]
    rfl
  let P1 : Finset (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun Fs ω =>
    (∑ b ∈ Fs, ∑ c ∈ Fs, hh L β Fs b c * Φ (int Fs ω) Fs b c) / (Fs.card : ℝ≥0∞)
  let P2 : Finset (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun Fs ω =>
    (∑ b ∈ Fs, ∑ c ∈ Fs, Φ (int Fs ω) Fs b c * gg Fs (fun A => wt L A b c) ω) /
      (Fs.card : ℝ≥0∞)
  have hP1m : ∀ Fs, Measurable (P1 Fs) := fun Fs =>
    (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
      measurable_const.mul (hΦm Fs b c)).div_const _
  have hP2m : ∀ Fs, Measurable (P2 Fs) := fun Fs =>
    (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
      (hΦm Fs b c).mul (measurable_gg Fs (measurable_wt L b c))).div_const _
  have e1 := ae_eq_tsum_indicator_of_finite hβ
    (fun ω A => finLift (fun F : Finset (Fin 6 → ℤ) =>
        ∑ b ∈ F, ∑ c ∈ F, hh L β F b c * Φ (int F ω) F b c) A / (A.encard : ℝ≥0∞)) P1
    (fun ω Fs _ _ => by
      simp only [finLift_coe, hcard, P1])
  have e2 := ae_eq_tsum_indicator_of_finite hβ
    (fun ω A => (∑' A' : {A' : Set (Fin 6 → ℤ) // A' ∈ clusters ω ∧ A' ≠ A},
        GG L Φ int ω A'.1 A) / (A.encard : ℝ≥0∞)) P2
    (fun ω Fs hc hfin => by
      simp only [hcard, P2]
      rw [sum_ne_eq Φ int hc hfin]
      congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_comm _ _)
  have hind : ∀ (P : Finset (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞), (∀ Fs, Measurable (P Fs)) →
      ∫⁻ ω, ∑' Fs : Finset (Fin 6 → ℤ),
        {ω' : Bond → Bool | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))}.indicator (P Fs) ω
          ∂percolationMeasure L β =
      ∑' Fs : Finset (Fin 6 → ℤ), ∫⁻ ω,
        {ω' : Bond → Bool | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))}.indicator (P Fs) ω
          ∂percolationMeasure L β := fun P hP =>
    lintegral_tsum fun Fs => ((hP Fs).indicator (measurableSet_cluster_eq 0 _)).aemeasurable
  rw [lintegral_congr_ae e1, hind P1 hP1m, lintegral_congr_ae e2, hind P2 hP2m]
  exact tsum_congr fun Fs => indicator_integral_eq hβ Φ int hΦm hΦopen Fs

end Z6.Auxiliary538

end
