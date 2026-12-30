module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-! # Crude spatial sigma-moment recursion -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary60 (Site pairEval pairLift)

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
  simp only [Az, shift_seed, Finset.mem_map, Equiv.toEmbedding_apply, show ∀ x : Site, Equiv.addRight z x = x + z from fun _ => rfl,
    exists_exists_and_eq_and, add_mem_cluster_shiftConfig_iff, mem_ofPred_eq]

private theorem spatialMoment_shift (L : ℕ) (b t : ℝ≥0) (p : ℕ) (z : Site) (A : Finset Site) :
    seedSpatialMoment L b t p (A.map (Equiv.addRight z).toEmbedding) =
      seedSpatialMoment L b t p A := by
  classical
  simp only [seedSpatialMoment, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  refine ((Equiv.addRight z).tsum_eq (fun v => ENNReal.ofReal
    (‖latticeEuclid (v - (u + z))‖ ^ p) * futureJoinProb L b t
      (A.map (Equiv.addRight z).toEmbedding) v)).symm.trans ?_
  apply tsum_congr
  intro v
  change ENNReal.ofReal (‖latticeEuclid ((v + z) - (u + z))‖ ^ p) * _ = _
  rw [add_sub_add_right_eq_sub]
  exact congrArg (_ * ·) (join_shift L b t z A v)

private theorem pairEval_add {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → Set Site → ℝ≥0∞) :
    pairEval L b (fun A B => F A B + G A B) = pairEval L b F + pairEval L b G := by
  unfold pairEval
  simp only [mul_add]
  rw [← ENNReal.add_div]
  congr 1
  exact Auxiliary45.rootBracket_pair_add hb
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)

private theorem pairEval_swap {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ z A B, F ((· + z) '' A) ((· + z) '' B) = F A B)
    (hzero : ∀ A B, ¬A.Finite ∨ ¬B.Finite → F A B = 0) :
    pairEval L b F = pairEval L b (fun A B => F B A) := by
  unfold pairEval
  congr 1
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hb F,
    ← Auxiliary45.lintegral_pair_row_eq_rootBracket hb (fun A B => F B A)]
  have h := Auxiliary45.pair_mass_transport (fun A B => mergeRate L A B * F A B)
    (fun z A B => by rw [Auxiliary45.mergeRate_shift, hF])
    (fun x y => Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if A = B then 0 else mergeRate L A B * F A B)
      (fun A B hA => by simp [hzero A B (Or.inl hA)])
      (fun A B hB => by simp [hzero A B (Or.inr hB)]) x y) L b
  simp only [mul_assoc]
  refine h.trans (lintegral_congr fun ω => tsum_congr fun B => ?_)
  rw [Auxiliary45.mergeRate_symm]

private theorem pure_pair_sum {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (t : ℝ≥0) (p : ℕ) :
    let H := seedSpatialMoment L s t
    pairEval L s (pairLift (fun A B => H p A * H 0 B + H 0 A * H p B)) =
      2 * pairEval L s (pairLift (fun A B => H p A * H 0 B)) := by
  classical
  intro H
  let F (A B : Set Site) := finLift (H p) A * finLift (H 0) B
  have hprod : pairLift (fun A B => H p A * H 0 B) = F := by
    funext A B
    by_cases hA : A.Finite <;> by_cases hB : B.Finite <;>
      simp [F, pairLift, finLift, hA, hB]
  have hsum : pairLift (fun A B => H p A * H 0 B + H 0 A * H p B) =
      (fun A B => F A B + F B A) := by
    funext A B
    by_cases hA : A.Finite <;> by_cases hB : B.Finite <;>
      simp [F, pairLift, finLift, hA, hB, mul_comm]
  have hinv : ∀ z A B, F ((· + z) '' A) ((· + z) '' B) = F A B := by
    intro z A B
    simp only [F, H, Auxiliary60.lift_shift _ (spatialMoment_shift L s t _) z]
  have hz : ∀ A B : Set Site, ¬A.Finite ∨ ¬B.Finite → F A B = 0 := by
    rintro A B (h | h) <;> simp [F, finLift, h]
  rw [hprod, hsum, pairEval_add hs, ← pairEval_swap hs F hinv hz, two_mul]

private theorem pairEval_lift_add {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (F J : Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => F A B + J A B)) =
      pairEval L s (pairLift F) + pairEval L s (pairLift J) := by
  rw [← pairEval_add hs]
  congr 1
  funext A B
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB]

private theorem pairEval_lift_mul (L : ℕ) (s : ℝ≥0) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (F : Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => a * F A B)) = a * pairEval L s (pairLift F) := by
  have hlift : pairLift (fun A B => a * F A B) = fun A B => a * pairLift F A B := by
    funext A B
    by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB]
  rw [hlift]
  unfold pairEval rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' a _ ha]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun B => by dsimp only; ac_rfl

private theorem pairEval_lift_sum {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (I : Finset ℕ)
    (F : ℕ → Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => ∑ k ∈ I, F k A B)) =
      ∑ k ∈ I, pairEval L s (pairLift (F k)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [pairEval, rootBracket, pairLift, finLift]
  | @insert k I hk ih =>
    simp only [Finset.sum_insert hk]
    rw [pairEval_lift_add hs, ih]

private theorem moment_nonneg (L : ℕ) (b : ℝ≥0) (p : ℕ) : 0 ≤ twoPointMoment L b p :=
  tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L b z)

private theorem scale_gains {d g G : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hg : 0 < g) (hG : g * d ^ (0.287 : ℝ) ≤ G) :
    Real.sqrt d / G ≤ g⁻¹ ∧ d / G ^ 2 ≤ (g⁻¹) ^ 2 := by
  have hu : 0 < d ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hd _
  have hG₀ : 0 < G := (mul_pos hg hu).trans_le hG
  have hs : Real.sqrt d ≤ d ^ (0.287 : ℝ) := by
    apply (Real.sqrt_le_left hu.le).2
    rw [← Real.rpow_natCast (d ^ (0.287 : ℝ)), ← Real.rpow_mul hd.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (show (0.287 : ℝ) * (2 : ℕ) ≤ 1 by norm_num)
  have hroot : Real.sqrt d / G ≤ g⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hG₀ hg, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hs hg.le).trans hG
  exact ⟨hroot, by
    simpa only [div_pow, Real.sq_sqrt hd.le] using
      pow_le_pow_left₀ (show 0 ≤ Real.sqrt d / G by positivity) hroot 2⟩

private theorem mixed_scalar {k l n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : k + l = n)
    {d g G Gt X D ti tj si sj ms : ℝ} (hd : 0 < d) (hg : 0 < g)
    (hG : 0 < G) (hGt : 0 < Gt) (hratio : Gt ≤ 2 * G)
    (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hroot : Real.sqrt d / G ≤ g⁻¹) (hgain : d / G ^ 2 ≤ (g⁻¹) ^ 2)
    (hti₀ : 0 ≤ ti) (htj₀ : 0 ≤ tj) (_hsi₀ : 0 ≤ si) (hsj₀ : 0 ≤ sj)
    (hti : ti ≤ D * (X ^ k / G ^ (k - 1))) (htj : tj ≤ D * (X ^ l / G ^ (l - 1)))
    (hsi : si ≤ D * d * (X ^ k / G ^ (k - 1)))
    (hsj : sj ≤ D * d * (X ^ l / G ^ (l - 1))) :
    (1 + Real.sqrt d / G) / G * ti * tj + (si * tj + ti * sj + ms) / G ^ 3 ≤
      ((1 + g⁻¹ + 2 * (g⁻¹) ^ 2) * D ^ 2 * 2 ^ (n - 1)) *
        (X ^ n / Gt ^ (n - 1)) + ms / G ^ 3 := by
  let A := X ^ k / G ^ (k - 1)
  let B := X ^ l / G ^ (l - 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A * B / G = X ^ n / G ^ (n - 1) := by
    dsimp [A, B]
    rw [div_mul_div_comm, ← pow_add, hn, div_div, ← pow_add, ← pow_succ]
    rw [show k - 1 + (l - 1) + 1 = n - 1 by omega]
  have hs : X ^ n / G ^ (n - 1) ≤ 2 ^ (n - 1) * (X ^ n / Gt ^ (n - 1)) := by
    calc
      _ = (2 * G) ^ (n - 1) * X ^ n / (2 * G) ^ (n - 1) / G ^ (n - 1) := by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by positivity : 2 * G ≠ 0))]
      _ = 2 ^ (n - 1) * (X ^ n / (2 * G) ^ (n - 1)) := by
        rw [mul_pow]
        field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ (1 + g⁻¹) / G * (D * A) * (D * B) +
        (D * d * A * (D * B) + D * A * (D * d * B) + ms) / G ^ 3 := by
      gcongr
    _ = (1 + g⁻¹ + 2 * (d / G ^ 2)) * D ^ 2 * (A * B / G) + ms / G ^ 3 := by
      field_simp
      ring
    _ ≤ (1 + g⁻¹ + 2 * (g⁻¹) ^ 2) * D ^ 2 * (A * B / G) + ms / G ^ 3 := by gcongr
    _ ≤ _ := by
      rw [hAB, mul_assoc ((1 + g⁻¹ + 2 * (g⁻¹) ^ 2) * D ^ 2)]
      gcongr

set_option linter.unusedVariables false in
/-- **Recursive bound on `M_(2n)^σ`.** Under SH, for `n ≥ 2`, given the crude bounds for the orders `m
< n` on the stopped history (induction hypothesis, constants `C'`), there is `C_n` with, at `t` in
the stopped history, `d = λ(t)`, `s = t - log(1/d)`: `M_(2n)^σ(t) ≤ (9/4) M_(2n)(t) + C_n
ξ(t)^(2n) G(t)^(1-n) + C_n G(s)⁻³ M_(2n)(s)`. -/
theorem crude_spatial_sigma_recursion_of_inputs
    (h_crude_spatial_three_term : ∀ (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 < α)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ Cα : ℝ,
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        ENNReal.ofReal (sigmaMoment L βt (2 * n)) ≤
            ENNReal.ofReal (flowG L βs / flowG L βt) *
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                      (1 + ENNReal.ofReal α) *
              (seedSpatialMoment L βs βt (2 * n) A' * seedSpatialMoment L βs βt 0 B' +
                seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * n) B') +
            ENNReal.ofReal Cα *
              (seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n))) +
              ∑ k ∈ Finset.Icc 1 (n - 1),
                seedSpatialMoment L βs βt (2 * k) A' * seedSpatialMoment L βs βt (2 * n - 2 * k) B')) (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ∧
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n)))) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
            ENNReal.ofReal (C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3))
    (h_spatial_pure_pair_bound : ∀ (p : ℕ) (hp : 2 ≤ p) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A' *
            seedSpatialMoment L βs βt 0 B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt p + C * ((1 + (κ * Real.log (1 / flowLambda L βt))) * Real.sqrt (flowLambda L βt / flowG L βs ^ 3) * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 3)) ∧
        ENNReal.ofReal (twoPointMoment L βt p - C * ((1 + (κ * Real.log (1 / flowLambda L βt))) * Real.sqrt (flowLambda L βt / flowG L βs ^ 3) * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 3)) ≤
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A' *
            seedSpatialMoment L βs βt 0 B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)))
    (h_spatial_mixed_pair_bound : ∀ (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt i A' *
            seedSpatialMoment L βs βt j B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * ((1 + Real.sqrt (flowLambda L βt) / flowG L βs) / flowG L βs * twoPointMoment L βt i * twoPointMoment L βt j +
            (twoPointMoment L βs i * twoPointMoment L βt j + twoPointMoment L βt i * twoPointMoment L βs j + twoPointMoment L βs (i + j)) /
              flowG L βs ^ 3)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (n : ℕ) (hn : 2 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        sigmaMoment L βt (2 * n) ≤ 9 / 4 * twoPointMoment L βt (2 * n) +
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) +
          C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3 := by
  classical
  obtain ⟨A, B, nB, hB⟩ := h_crude_spatial_three_term n hn (1 / 32) (by norm_num)
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨P₀, nP, hP₀⟩ := h_spatial_pure_pair_bound (2 * n) (by omega) 1 (Or.inl rfl)
    δ M c₀ K K' hc₀ hc₀1
  let I := Finset.Icc 1 (n - 1)
  have indices (k : I) : 1 ≤ k.val ∧ k.val < n ∧ 1 ≤ n - k.val ∧ n - k.val < n := by
    have hk := Finset.mem_Icc.mp k.property
    omega
  have hmixed (k : I) := h_spatial_mixed_pair_bound (2 * k.val) (2 * (n - k.val))
    (by have := (indices k).1; omega) (by have := (indices k).2.2.1; omega)
    δ M c₀ K K' hc₀ hc₀1
  choose cMix lMix hMix using hmixed
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, nW, hW⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀1
  let P := |P₀| + 1
  let g := c / 2
  let q : ℝ := 33 / 32
  let orderConst (m : ℕ) := max |C' m| (|K m| * 2 ^ (m - 1))
  let D₀ := ∑ m ∈ Finset.range n, orderConst m
  let D := 2 ^ n * D₀
  let coefficient (k : ℕ) := if hk : k ∈ I then |cMix ⟨k, hk⟩| else 0
  let F := ∑ k ∈ I, coefficient k
  let U := (1 + g⁻¹ + 2 * (g⁻¹) ^ 2) * D ^ 2 * 2 ^ (n - 1)
  let C := q * (q * (2 * P) + |A| * (|B| + F) + |A| * F * U)
  have hP : 0 < P := by dsimp [P]; positivity
  have hP₀P : P₀ ≤ P := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hg : 0 < g := half_pos hc
  have hq : 0 ≤ q := by norm_num [q]
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun m _ => (abs_nonneg (C' m)).trans (le_max_left ..)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcoef (k : ℕ) : 0 ≤ coefficient k := by dsimp [coefficient]; split <;> positivity
  have hF : 0 ≤ F := Finset.sum_nonneg fun k _ => hcoef k
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨η, hη, hsmall⟩ := Auxiliary71.small_errors (W := 1) (Cw := 16 * Cw) (P := 2 * P)
    zero_le_one hc (by positivity)
  obtain ⟨nη, hlarge⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  refine ⟨C, max (max (max nB nP) (I.attach.sup lMix)) (max nW (max nη 1)), ?_⟩
  intro L hL T history ih t ht ht₀ htT s hs
  obtain ⟨_, win, data⟩ := hW L (by omega) T history
  let d := flowLambda L t
  let h := Real.log (1 / d)
  let G := flowG L s
  let Gt := flowG L t
  let X := xiSqReal L t
  let Y := xiSqReal L s
  let S := X ^ n / Gt ^ (n - 1)
  let Del := twoPointMoment L s (2 * n) / G ^ 3
  let mt := twoPointMoment L t (2 * n)
  have hentry := hlarge L (by omega)
  have hhalf : 0 < entryS0 L / 2 := (div_pos hCt hη).trans_le hentry
  have hthalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hhalf, ht₀]
  have tdata := data t ht hthalf htT
  have htpos : 0 < (t : ℝ) := by linarith only [tdata.1]
  have hd : 0 < d := flowLambda_pos (by omega) htpos (by simpa using ht)
  have hdη : d ≤ η := by
    apply (mul_le_mul_iff_right₀ (div_pos hCt hη)).mp
    rw [div_mul_cancel₀ _ hη.ne']
    exact (le_div_iff₀ hd).mp ((hentry.trans hthalf).trans tdata.2.2.1)
  obtain ⟨hdsmall, herr, herrPure⟩ := hsmall d ⟨hd, hdη⟩
  have herr' : Cw * d * h ≤ 1 / 32 := by
    change 16 * Cw * d * h ≤ 1 / 2 at herr
    linarith only [herr]
  have hd₁ : d < 1 := hdsmall.trans (by norm_num)
  have hh : 0 < h := Real.log_pos ((lt_div_iff₀ hd).mpr (by simpa using hd₁))
  change flowTime L s = flowTime L t - h at hs
  obtain ⟨_, _, _, compare, b, _, hbhalf, hbtime⟩ := win t ht ht₀ htT
  have hshalf : entryS0 L / 2 ≤ flowTime L s := by rwa [hs, ← one_mul h, ← hbtime]
  have hst : s < t := by
    by_contra! hts
    have hfin : susceptibility L s ≠ ⊤ := by
      intro htop
      rw [flowTime, chiReal_coe, htop, ENNReal.toReal_top, Real.log_zero] at hshalf
      exact hhalf.not_ge hshalf
    have hχ := chiReal_pos (show ENNReal.ofReal (t : ℝ) < criticalIntensity L by simpa using ht)
    have hmono : flowTime L t ≤ flowTime L s := Real.log_le_log hχ
      (by simpa only [chiReal_coe] using ENNReal.toReal_mono hfin (susceptibility_mono L hts))
    linarith only [hmono, hs, hh]
  have hsub := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hsT : flowTime L s ≤ T := by linarith only [hs, htT, hh]
  have sdata := data s hsub hshalf hsT
  have hgap : flowTime L t - flowTime L s = h := by linarith only [hs]
  have hclose : flowTime L t - flowTime L s ≤ 1 * Real.log (1 / flowLambda L t) := by
    rw [one_mul, hgap]
  obtain ⟨_, hGratio, hXratio, _⟩ := compare s hst.le hclose
  rw [hgap] at hXratio
  have hGt : 0 < Gt := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le tdata.2.2.2.1
  have hratioUpper : G / Gt ≤ q := by
    have h := (abs_le.mp (hGratio.trans herr')).2
    linarith only [h, show q = 33 / 32 from rfl]
  have hratioLower : 1 / 2 ≤ G / Gt := by
    have h := (abs_le.mp (hGratio.trans herr')).1
    linarith only [h]
  have hGtG : Gt ≤ 2 * G := by
    have h := (le_div_iff₀ hGt).mp hratioLower
    linarith only [h]
  have hGGt : G ≤ 2 * Gt := by
    have h := (div_le_iff₀ hGt).mp hratioUpper
    dsimp [q] at h
    linarith only [h, hGt]
  have hGlow : g * d ^ (0.287 : ℝ) ≤ G := by
    have h := (le_div_iff₀ hGt).mp hratioLower
    change c / 2 * d ^ (0.287 : ℝ) ≤ G
    have htLower : c * d ^ (0.287 : ℝ) ≤ Gt := tdata.2.2.2.1
    linarith only [h, htLower]
  have hG : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hGlow
  have hGtwo : G ≤ 2 := Auxiliary92.window_G_upper hsub sdata.1 sdata.2.2.2.2.1
  have hX : 0 < X := by
    dsimp [X]
    rw [← corrLength_sq]
    exact sq_pos_of_pos (Auxiliary92.corrLength_pos (by omega) htpos ht)
  have hY : 0 ≤ Y := xiSqReal_nonneg L s
  have hexp : Real.exp (-h) = d := by
    dsimp [h]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hd]
  have hXY : Y ≤ 2 * X * d := by
    have hbound := (abs_le.mp (hXratio.trans herr')).2
    have hle : Y / (X * Real.exp (-h)) ≤ 2 := by linarith only [hbound]
    rw [hexp, div_le_iff₀ (mul_pos hX hd)] at hle
    linarith only [hle]
  have hpow (b : ℝ≥0) (m : ℕ) : corrLength L b ^ (2 * m) = xiSqReal L b ^ m := by
    rw [pow_mul, corrLength_sq]
  have hmt := moment_nonneg L t (2 * n)
  have hDel : 0 ≤ Del := div_nonneg (moment_nonneg L s _) (by positivity)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have horder (m : ℕ) (hmn : m < n) : orderConst m ≤ D₀ :=
    Finset.single_le_sum (f := orderConst) (fun j _ => (abs_nonneg (C' j)).trans (le_max_left ..))
      (Finset.mem_range.mpr hmn)
  have hIH (m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (b : ℝ≥0)
      (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : entryS0 L ≤ flowTime L b)
      (hbT : flowTime L b ≤ T) (hGb : 0 < flowG L b) :
      twoPointMoment L b (2 * m) ≤ D₀ * xiSqReal L b ^ m / flowG L b ^ (m - 1) := by
    have hσ := Auxiliary92.sigmaMoment_nonneg L b (2 * m) hGb.le
    apply (le_add_of_nonneg_right hσ).trans
    have h := ih m hm hmn b hb hb₀ hbT
    rw [hpow] at h
    have hC : C' m ≤ D₀ :=
      (le_abs_self _).trans ((le_max_left ..).trans (horder m hmn))
    exact h.trans (by gcongr; exact pow_nonneg (xiSqReal_nonneg L b) _)
  -- Normalize both lower-order bounds using the earlier value of G.
  have htLower (m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
      twoPointMoment L t (2 * m) ≤ D * (X ^ m / G ^ (m - 1)) := by
    have hGhalf : G / 2 ≤ Gt := by linarith only [hGGt]
    calc
      _ ≤ D₀ * X ^ m / Gt ^ (m - 1) := hIH m hm hmn t ht ht₀ htT hGt
      _ ≤ D₀ * X ^ m / (G / 2) ^ (m - 1) := by gcongr
      _ = 2 ^ (m - 1) * D₀ * (X ^ m / G ^ (m - 1)) := by rw [div_pow, div_div_eq_mul_div]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hD₀
  have hsLower (m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
      twoPointMoment L s (2 * m) ≤ D * d * (X ^ m / G ^ (m - 1)) := by
    have hsBase : twoPointMoment L s (2 * m) ≤ D₀ * Y ^ m / G ^ (m - 1) := by
      rcases le_total (entryS0 L) (flowTime L s) with hsPost | hsEntry
      · exact hIH m hm hmn s hsub hsPost hsT hG
      · have hinit := (history.2 s hsub hshalf hsEntry).2.2.2.2.2.2.1 m
        rw [hpow] at hinit
        apply (le_div_iff₀ (pow_pos hG _)).mpr
        calc
          _ ≤ (|K m| * Y ^ m) * 2 ^ (m - 1) := by
            gcongr
            exact hinit.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hY _))
          _ = (|K m| * 2 ^ (m - 1)) * Y ^ m := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_max_right ..).trans (horder m hmn)) (pow_nonneg hY _)
    have hdm : d ^ m ≤ d := by
      simpa only [pow_one] using pow_le_pow_of_le_one hd.le hd₁.le hm
    calc
      _ ≤ D₀ * Y ^ m / G ^ (m - 1) := hsBase
      _ ≤ D₀ * (2 * X * d) ^ m / G ^ (m - 1) := by gcongr
      _ = (2 ^ m * D₀) * d ^ m * (X ^ m / G ^ (m - 1)) := by simp only [mul_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hD₀) hdm (by positivity) hD
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  let H := seedSpatialMoment L s t
  let pure (A B : Finset Site) := H (2 * n) A * H 0 B + H 0 A * H (2 * n) B
  let earlier (A B : Finset Site) :=
    H 0 A * H 0 B * (((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))⁻¹ *
      ∑ u ∈ A, ∑ v ∈ B, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n)))
  let mixed (k : ℕ) (A B : Finset Site) := H (2 * k) A * H (2 * n - 2 * k) B
  let E (F : Finset Site → Finset Site → ℝ≥0∞) := pairEval L s (pairLift F)
  have hPure : E pure ≤ ENNReal.ofReal (2 * q * mt + 2 * P * Del) := by
    change pairEval L s (pairLift pure) ≤ _
    rw [pure_pair_sum hsub t (2 * n)]
    let err := (1 + h) * Real.sqrt (d / G ^ 3)
    have herr₀ : 0 ≤ err := by dsimp [err]; positivity
    have herr₁ : P * err ≤ 1 / 32 := by
      have hbound := herrPure G hGlow
      simp only [one_mul] at hbound
      change 2 * P * (1 + h) * Real.sqrt (d / G ^ 3) ≤ 1 / 16 at hbound
      dsimp [err]
      linarith only [hbound]
    have hstime : flowTime L s = flowTime L t - (1 : ℕ) * Real.log (1 / flowLambda L t) := by
      simpa only [Nat.cast_one, one_mul] using hs
    have hp := (hP₀ L (by omega) T history t ht ht₀ htT s hstime).1
    simp only [Nat.cast_one, one_mul] at hp
    change E (fun A B => H (2 * n) A * H 0 B) ≤ ENNReal.ofReal (mt + P₀ * (err * mt + Del)) at hp
    have hp' : E (fun A B => H (2 * n) A * H 0 B) ≤ ENNReal.ofReal (q * mt + P * Del) := by
      apply hp.trans (ENNReal.ofReal_le_ofReal ?_)
      have h₁ := mul_le_mul_of_nonneg_right hP₀P (show 0 ≤ err * mt + Del by positivity)
      have h₂ := mul_le_mul_of_nonneg_right herr₁ hmt
      dsimp [q]
      nlinarith only [h₁, h₂]
    refine (mul_le_mul' le_rfl hp').trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hthree := hB L (by omega) T history s t hst ht hshalf ht₀ htT
  have hEarly : E earlier ≤ ENNReal.ofReal (|B| * Del) := by
    refine hthree.2.trans (ENNReal.ofReal_le_ofReal ?_)
    change B * twoPointMoment L s (2 * n) / G ^ 3 ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hDel
  obtain ⟨hroot, hgain⟩ := scale_gains hd hd₁.le hg hGlow
  have hMixed (k : ℕ) (hk : k ∈ I) : E (mixed k) ≤ ENNReal.ofReal (coefficient k * (U * S + Del)) := by
    let j : I := ⟨k, hk⟩
    obtain ⟨hk₁, hkn, hj₁, hjn⟩ := indices j
    dsimp [j] at hk₁ hkn hj₁ hjn
    have hsum : k + (n - k) = n := by omega
    have hsubidx : 2 * n - 2 * k = 2 * (n - k) := by omega
    have haddidx : 2 * k + 2 * (n - k) = 2 * n := by omega
    have hl : lMix j ≤ I.attach.sup lMix := Finset.le_sup (Finset.mem_attach I j)
    have hlL : I.attach.sup lMix ≤ L := (le_max_right (max nB nP) _).trans
      ((le_max_left _ _).trans hL)
    have hraw := hMix j L (hl.trans hlL) T history t ht ht₀ htT s hs
    dsimp [j] at hraw
    rw [haddidx] at hraw
    let ti := twoPointMoment L t (2 * k)
    let tj := twoPointMoment L t (2 * (n - k))
    let si := twoPointMoment L s (2 * k)
    let sj := twoPointMoment L s (2 * (n - k))
    let rhs := (1 + Real.sqrt d / G) / G * ti * tj +
      (si * tj + ti * sj + twoPointMoment L s (2 * n)) / G ^ 3
    have hrhs : 0 ≤ rhs := by
      dsimp [rhs]
      have hti : 0 ≤ ti := moment_nonneg L t _
      have htj : 0 ≤ tj := moment_nonneg L t _
      have hsi : 0 ≤ si := moment_nonneg L s _
      have hsj : 0 ≤ sj := moment_nonneg L s _
      exact add_nonneg (by positivity)
        (div_nonneg (add_nonneg (by positivity) (moment_nonneg L s _)) (by positivity))
    change E (fun A B => H (2 * k) A * H (2 * (n - k)) B) ≤ ENNReal.ofReal (cMix j * rhs) at hraw
    change E (fun A B => H (2 * k) A * H (2 * n - 2 * k) B) ≤ _
    rw [hsubidx]
    refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show coefficient k = |cMix j| by simp [coefficient, hk, j]]
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) hrhs).trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mixed_scalar hk₁ hj₁ hsum hd hg hG hGt hGtG hX.le hD hroot hgain
      (moment_nonneg L t _) (moment_nonneg L t _) (moment_nonneg L s _) (moment_nonneg L s _)
      (htLower k hk₁ hkn) (htLower (n - k) hj₁ hjn)
      (hsLower k hk₁ hkn) (hsLower (n - k) hj₁ hjn)
  have hMixedSum : (∑ k ∈ I, E (mixed k)) ≤ ENNReal.ofReal (F * (U * S + Del)) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hcoef k; positivity)]
    exact Finset.sum_le_sum hMixed
  have hq' : 1 + ENNReal.ofReal (1 / 32) = ENNReal.ofReal q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
    congr 1
    norm_num [q]
  -- Split the pair integral before converting the bounds back to real moments.
  have hdom := hthree.1
  change ENNReal.ofReal (sigmaMoment L t (2 * n)) ≤ ENNReal.ofReal (G / Gt) *
    E (fun A' B' => (1 + ENNReal.ofReal (1 / 32)) * pure A' B' +
      ENNReal.ofReal A * (earlier A' B' + ∑ k ∈ I, mixed k A' B')) at hdom
  simp only [E, hq', pairEval_lift_add hsub, pairEval_lift_mul L s ENNReal.ofReal_ne_top,
    pairEval_lift_sum hsub] at hdom
  have hdom' := hdom.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal hratioUpper) (add_le_add (mul_le_mul' le_rfl hPure)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self A)) (add_le_add hEarly hMixedSum))))
  have hreal : sigmaMoment L t (2 * n) ≤
      q * (q * (2 * q * mt + 2 * P * Del) + |A| * (|B| * Del + F * (U * S + Del))) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg B) hDel) (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg A), ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq] at hdom'
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ q * (q * (2 * q * mt + 2 * P * Del) + |A| * (|B| * Del + F * (U * S + Del))))] using
        (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hdom'
  rw [hpow]
  change sigmaMoment L t (2 * n) ≤ 9 / 4 * mt + C * X ^ n / Gt ^ (n - 1) +
    C * twoPointMoment L s (2 * n) / G ^ 3
  rw [mul_div_assoc C, mul_div_assoc C]
  change sigmaMoment L t (2 * n) ≤ 9 / 4 * mt + C * S + C * Del
  apply hreal.trans
  calc
    _ = (2 * q ^ 3) * mt + (q * (|A| * F * U)) * S +
        (q * (q * (2 * P) + |A| * (|B| + F))) * Del := by ring
    _ ≤ _ := by
      apply add_le_add (add_le_add _ _) _
      · exact mul_le_mul_of_nonneg_right (by norm_num [q]) hmt
      · apply mul_le_mul_of_nonneg_right _ hS
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hq
      · apply mul_le_mul_of_nonneg_right _ hDel
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hq

end Z6
