module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Probability of the spatial-moment bad event

The two endpoints have the same marginal by mass transport, so a union bound controls the
probability that either seed exceeds the second-moment threshold.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary60 (Site pairEval pairLift)

open Set in
private theorem shift_seed (z : Site) (A : Finset Site) (q r : Bond → Bool) :
    seedConfig (A.map (Equiv.addRight z).toEmbedding) (shiftConfig z q) (shiftConfig z r) =
      shiftConfig z (seedConfig A q r) := by
  classical
  let Az := A.map (Equiv.addRight z).toEmbedding
  have hh (y : Site) : y + z ∈ Az ↔ y ∈ A := by simp [Az]
  ext e
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
  have he (y : Site) : y + z ∈ (bondTranslate z e).1 ↔ y ∈ e.1 := by
    change y + z ∈ e.1.map (· + z) ↔ _
    simp [Sym2.mem_map]
  have h₁ : (∃ a ∈ Az, a ∈ (bondTranslate z e).1) ↔ ∃ a ∈ A, a ∈ e.1 := by
    constructor
    · rintro ⟨v, hv, hv'⟩
      obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective v
      exact ⟨v, (hh v).mp hv, (he v).mp hv'⟩
    · rintro ⟨v, hv, hv'⟩
      exact ⟨v + z, (hh v).mpr hv, (he v).mpr hv'⟩
  have h₂ : (∀ x ∈ (bondTranslate z e).1, x ∈ Az) ↔ ∀ x ∈ e.1, x ∈ A := by
    constructor
    · intro h v hv
      exact (hh v).mp (h _ ((he v).mpr hv))
    · intro h v hv
      obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective v
      exact (hh v).mpr (h _ ((he v).mp hv))
  rw [shiftConfig_apply_bondTranslate]
  dsimp only [Az] at h₁ h₂
  simp only [seedConfig, shiftConfig_apply_bondTranslate, h₁, h₂]

open Set in
private theorem join_shift (L : ℕ) (b c : ℝ≥0) (z : Site) (A : Finset Site) (v : Site) :
    futureJoinProb L b c (A.map (Equiv.addRight z).toEmbedding) (v + z) =
      futureJoinProb L b c A v := by
  classical
  let Az := A.map (Equiv.addRight z).toEmbedding
  let ν := (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let S := {q : Auxiliary60.Sample | ∃ a ∈ Az, v + z ∈ cluster (seedConfig Az q.1 q.2) a}
  have hm : MeasurableSet S := by
    simp only [S, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
      (Measurable.setOf ((measurable_set_mem (v + z)).comp
        ((Bridge.measurable_cluster a).comp (Auxiliary59.measurable_seedConfig Az))))
  have hpres := (measurePreserving_shiftConfig L c z).prod
    (measurePreserving_shiftConfig L (c - b) z)
  change ν S = _
  rw [← hpres.measure_preimage hm.nullMeasurableSet]
  unfold futureJoinProb
  congr 1
  ext q
  change (∃ a ∈ Az, v + z ∈ cluster
    (seedConfig Az (shiftConfig z q.1) (shiftConfig z q.2)) a) ↔ _
  simp only [Az, shift_seed, Finset.mem_map, Equiv.toEmbedding_apply,
    show ∀ x : Site, Equiv.addRight z x = x + z from fun _ => rfl,
    exists_exists_and_eq_and, add_mem_cluster_shiftConfig_iff, mem_ofPred_eq]

private theorem radialMoment_shift (L : ℕ) (s t : ℝ≥0) (p : ℕ) (z : Site) (A : Finset Site) :
    seedRadialMoment L s t p (A.map (Equiv.addRight z).toEmbedding) =
      seedRadialMoment L s t p A := by
  classical
  simp only [seedRadialMoment, seedSpatialMoment, Finset.card_map, Finset.sum_map,
    Equiv.toEmbedding_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  refine ((Equiv.addRight z).tsum_eq (fun v => ENNReal.ofReal
    (‖latticeEuclid (v - (u + z))‖ ^ p) * futureJoinProb L s t
      (A.map (Equiv.addRight z).toEmbedding) v)).symm.trans ?_
  apply tsum_congr
  intro v
  change ENNReal.ofReal (‖latticeEuclid ((v + z) - (u + z))‖ ^ p) * _ = _
  rw [add_sub_add_right_eq_sub]
  exact congrArg (_ * ·) (join_shift L s t z A v)

private theorem pairLift_zero_infinite (f : Finset Site → Finset Site → ℝ≥0∞)
    (A B : Set Site) (h : ¬ A.Finite ∨ ¬ B.Finite) : pairLift f A B = 0 := by
  rcases h with hA | hB
  · simp [pairLift, finLift, hA]
  · by_cases hA : A.Finite <;> simp [pairLift, finLift, hA, hB]

private theorem row_eq_cluster_sum (L : ℕ) (F : Set Site → Set Site → ℝ≥0∞)
    (ω : Bond → Bool) :
    Auxiliary276.Rrow L F ω = ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1 := by
  rw [Auxiliary276.Rrow_eq_tsum, Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * F (cluster ω 0) B)]
  exact tsum_congr fun B => (mul_assoc _ _ _).symm

/-- The finite-endpoint restriction permits cancellation in the root bracket at any intensity. -/
private theorem pairEval_eq_row {L : ℕ} {s : ℝ≥0}
    (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B, ¬ A.Finite → F A B = 0) :
    pairEval L s F = (∫⁻ ω, Auxiliary276.Rrow L F ω ∂percolationMeasure L s) /
      ENNReal.ofReal (flowG L s * chiReal L s ^ 2) := by
  unfold pairEval rootBracket
  congr 1
  apply lintegral_congr
  intro ω
  let A := cluster ω 0
  change (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
    (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * F A B.1) /
      (A.encard : ℝ≥0∞) = Auxiliary276.Rrow L F ω
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, row_eq_cluster_sum]
  refine tsum_congr fun B => ?_
  change _ = (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * F A B.1
  by_cases hA : A.Finite
  · have hnz : (A.encard : ℝ≥0∞) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have hfin : (A.encard : ℝ≥0∞) ≠ ⊤ := by
      exact_mod_cast (Set.encard_ne_top_iff.mpr hA)
    calc
      _ = (A.encard : ℝ≥0∞) * (A.encard : ℝ≥0∞)⁻¹ *
          ((B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * F A B.1) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hnz hfin, one_mul]
  · simp [hF A B.1 hA]

private theorem pairEval_union_bound {L : ℕ} {s : ℝ≥0}
    (f g : Finset Site → Finset Site → ℝ≥0∞)
    (hf : ∀ z A B, f (A.map (Equiv.addRight z).toEmbedding)
      (B.map (Equiv.addRight z).toEmbedding) = f A B)
    (hg : ∀ A B, g A B ≤ f A B + f B A) :
    pairEval L s (pairLift g) ≤ pairEval L s (pairLift f) + pairEval L s (pairLift f) := by
  classical
  let F := pairLift f
  let G := pairLift g
  have hF (A B : Set Site) (h : ¬ A.Finite ∨ ¬ B.Finite) : F A B = 0 :=
    pairLift_zero_infinite f A B h
  have hG (A B : Set Site) (h : ¬ A.Finite ∨ ¬ B.Finite) : G A B = 0 :=
    pairLift_zero_infinite g A B h
  have hinv (z : Site) (A B : Set Site) :
      F ((· + z) '' A) ((· + z) '' B) = F A B := by
    by_cases hA : A.Finite
    · by_cases hB : B.Finite
      · rw [← hA.coe_toFinset, ← hB.coe_toFinset]
        change F ((Equiv.addRight z).toEmbedding '' _) ((Equiv.addRight z).toEmbedding '' _) = _
        simp only [← Finset.coe_map, F, finLift_coe, hf]
      · have hB' : ¬ ((· + z) '' B).Finite := fun h =>
          hB (h.of_finite_image (add_left_injective z).injOn)
        rw [hF _ _ (Or.inr hB'), hF _ _ (Or.inr hB)]
    · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
        hA (h.of_finite_image (add_left_injective z).injOn)
      rw [hF _ _ (Or.inl hA'), hF _ _ (Or.inl hA)]
  have hFG (A B : Set Site) : G A B ≤ F A B + F B A := by
    by_cases hA : A.Finite <;> by_cases hB : B.Finite
    · simpa only [G, F, pairLift, finLift, dite_eq_left hA, dite_eq_left hB] using
        hg hA.toFinset hB.toFinset
    · rw [hG _ _ (Or.inr hB)]
      exact zero_le
    · rw [hG _ _ (Or.inl hA)]
      exact zero_le
    · rw [hG _ _ (Or.inl hA)]
      exact zero_le
  change pairEval L s G ≤ pairEval L s F + pairEval L s F
  rw [pairEval_eq_row G (fun A B h => hG A B (Or.inl h)),
    pairEval_eq_row F (fun A B h => hF A B (Or.inl h)), ← ENNReal.add_div]
  apply ENNReal.div_le_div_right
  nth_rw 1 [Auxiliary276.lintegral_Rrow_swap L s F hinv hF]
  rw [← lintegral_add_right' _ (Auxiliary276.measurable_Rrow L F hF).aemeasurable]
  apply lintegral_mono
  intro ω
  simp only [row_eq_cluster_sum]
  rw [← tsum_add]
  apply tsum_le_tsum
  intro B
  dsimp only
  rw [← mul_add, add_comm (F B.1 (cluster ω 0))]
  exact mul_le_mul_right (hFG _ _) _

set_option linter.unusedVariables false in
/-- The stopping estimate supplies the order-24 moment bound used by the conditional concentration
estimate. Pair symmetry and a union bound give the two-endpoint estimate. -/
theorem spatial_moments_bad_event_prob_of_inputs
    (h_conditional_second_concentration :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2) ∧
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A' then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)))
    (h_spatial_moments_stopping_setup :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (N : ℕ) (hN : 1 ≤ N) (H : ℝ) (hH : 1 ≤ H)
        (hY : twoPointMoment L β (2 * N) ≤ H * corrLength L β ^ (2 * N)),
        (∀ j : ℕ, j ≤ N →
          twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j)) ∧
        (12 ≤ N → twoPointMoment L β 24 ≤ H * corrLength L β ^ 24))
    (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if ¬(seedRadialMoment L βs βt 2 A' ≤ 2 ∧ seedRadialMoment L βs βt 2 B' ≤ 2) then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)) := by
  obtain ⟨_, hConcentration⟩ := h_conditional_second_concentration δ M c₀ K K' hc₀ hc₀1
  intro H hH
  obtain ⟨CH, L₀, hBound⟩ := hConcentration H hH
  refine ⟨2 * CH, L₀, ?_⟩
  intro L hL T hHistory βt hCritical hEntry hStop βs hTime hMoment
  have h24 := (h_spatial_moments_stopping_setup L βt hCritical N (by omega) H hH hMoment).2 hN
  have hMarginal := (hBound L hL T hHistory βt hCritical hEntry hStop βs hTime h24).2
  let f (A _B : Finset Site) : ℝ≥0∞ :=
    if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0
  let g (A B : Finset Site) : ℝ≥0∞ :=
    if ¬(seedRadialMoment L βs βt 2 A ≤ 2 ∧ seedRadialMoment L βs βt 2 B ≤ 2) then 1 else 0
  have hf (z : Site) (A B : Finset Site) :
      f (A.map (Equiv.addRight z).toEmbedding) (B.map (Equiv.addRight z).toEmbedding) = f A B := by
    simp only [f, radialMoment_shift]
  have hg (A B : Finset Site) : g A B ≤ f A B + f B A := by
    by_cases hA : seedRadialMoment L βs βt 2 A ≤ 2 <;>
      by_cases hB : seedRadialMoment L βs βt 2 B ≤ 2 <;>
      simp [g, f, hA, hB, not_lt_of_ge, lt_of_not_ge]
  change pairEval L βs (pairLift f) ≤ _ at hMarginal
  change pairEval L βs (pairLift g) ≤ _
  refine (pairEval_union_bound f g hf hg).trans ((add_le_add hMarginal hMarginal).trans_eq ?_)
  rw [← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    mul_assoc]

end Z6
