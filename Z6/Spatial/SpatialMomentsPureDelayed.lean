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

/-! # Pure and earlier-displacement terms for the spatial moments -/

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

/-- The residual coupling power after using the growth estimate pays for the delayed denominator. -/
private theorem coupling_power {N : ℕ} (hN : 2 ≤ N) {g d G : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hd₁ : d ≤ 1) (hG : g * d ^ (0.287 : ℝ) ≤ G) :
    d ^ N / G ^ (N + 2) ≤ 1 / g ^ (N + 2) := by
  let u := d ^ (0.287 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hd _
  have hu₁ : u ≤ 1 := Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hG₀ : 0 < G := (mul_pos hg hu).trans_le hG
  have hd₃ : d ≤ u ^ 3 := by
    rw [← Real.rpow_natCast u, ← Real.rpow_mul hd.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (show (0.287 : ℝ) * (3 : ℕ) ≤ 1 by norm_num)
  have hpow : d ^ N ≤ u ^ (N + 2) := calc
    d ^ N ≤ (u ^ 3) ^ N := pow_le_pow_left₀ hd.le hd₃ _
    _ = u ^ (3 * N) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_of_le_one hu.le hu₁ (by omega)
  rw [div_le_div_iff₀ (pow_pos hG₀ _) (pow_pos hg _), one_mul, mul_comm]
  calc
    g ^ (N + 2) * d ^ N ≤ g ^ (N + 2) * u ^ (N + 2) := by gcongr
    _ = (g * u) ^ (N + 2) := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hg.le hu.le) hG _

private theorem delayed_bound {N : ℕ} (hN : 2 ≤ N) {D g G d X Y m : ℝ}
    (hD : 0 ≤ D) (hg : 0 < g) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : g * d ^ (0.287 : ℝ) ≤ G) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X ≤ 2 * Y * d ^ 2)
    (hm : m ≤ D * X ^ N / G ^ (N - 1)) :
    m / G ^ 3 ≤ (D * 2 ^ N / g ^ (N + 2)) * d ^ N * Y ^ N := by
  have hG₀ : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hsum : N - 1 + 3 = N + 2 := by omega
  calc
    _ ≤ D * X ^ N / G ^ (N - 1) / G ^ 3 := by gcongr
    _ = D * X ^ N / G ^ (N + 2) := by rw [div_div, ← pow_add, hsum]
    _ ≤ D * (2 * Y * d ^ 2) ^ N / G ^ (N + 2) := by gcongr
    _ = (D * 2 ^ N * Y ^ N * d ^ N) * (d ^ N / G ^ (N + 2)) := by
      rw [mul_pow, mul_pow, sq, mul_pow]
      ring
    _ ≤ (D * 2 ^ N * Y ^ N * d ^ N) * (1 / g ^ (N + 2)) :=
      mul_le_mul_of_nonneg_left (coupling_power hN hg hd hd₁ hG) (by positivity)
    _ = _ := by ring

private theorem pure_scalar_bound {C P ε k mt ms G : ℝ}
    (hmt : 0 ≤ mt) (hms : 0 ≤ ms) (hG : 0 < G)
    (herr : P * k ≤ ε) (hC : 2 * P ≤ C)
    {a : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (mt + P * (k * mt + ms / G ^ 3))) :
    2 * a ≤ ENNReal.ofReal (2 * (1 + ε) * mt + C * ms / G ^ 3) := by
  calc
    2 * a ≤ 2 * ENNReal.ofReal (mt + P * (k * mt + ms / G ^ 3)) := by gcongr
    _ = ENNReal.ofReal (2 * (mt + P * (k * mt + ms / G ^ 3))) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h₁ := mul_le_mul_of_nonneg_right herr hmt
      have h₂ := mul_le_mul_of_nonneg_right hC (show 0 ≤ ms / G ^ 3 by positivity)
      calc
        _ = 2 * mt + 2 * (P * k * mt) + (2 * P) * (ms / G ^ 3) := by ring
        _ ≤ 2 * mt + 2 * (ε * mt) + C * (ms / G ^ 3) :=
          add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) _) h₂
        _ = _ := by ring

set_option linter.unusedVariables false in
/-- **Pure and earlier-displacement terms at order `2N`.** Under SH, for `N ≥ 2` there is `C_N` such
that for every `ε > 0`, for `L` large: at `t` in the stopped history, `d = λ(t)`, `s = t - 2
log(1/d)`, `G = G(s)`, the two pure terms contribute `𝔼_(p,s)[H_(2N)(A) H_0(B) + H_0(A) H_(2N)(B)] ≤
2(1 + ε) M_(2N)(t) + C_N G⁻³ M_(2N)(s)` (the paper's `2(1+o(1))`), the earlier-displacement term has
the same delayed bound, and `G⁻³ M_(2N)(s) ≤ C_N d^N ξ(t)^(2N)`. The paper applies the window
estimates of base:crude-spatial with `s = t - 2 log(1/d)` without restating them. -/
theorem spatial_moments_pure_delayed_of_inputs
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
    (h_crude_spatial_moment_bound : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1))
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
    (N : ℕ) (hN : 2 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A' * seedSpatialMoment L βs βt 0 B' +
              seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * N) B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (2 * (1 + ε) * twoPointMoment L βt (2 * N) + C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * N)))) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        twoPointMoment L βs (2 * N) / flowG L βs ^ 3 ≤ C * flowLambda L βt ^ N * corrLength L βt ^ (2 * N) := by
  obtain ⟨_, B, nB, hB⟩ := h_crude_spatial_three_term N hN 1 zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨A, nA, hA⟩ := h_spatial_pure_pair_bound (2 * N) (by omega) 2 (Or.inr rfl)
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨J, nJ, hJ⟩ := h_crude_spatial_moment_bound N (by omega) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, nW, hW⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  let P := |A| + 1
  let D := max |J| (|K N| * 2 ^ (N - 1))
  let g := c / 2
  let C := max (2 * P) (max B (D * 2 ^ N / g ^ (N + 2)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hAP : A ≤ P := (le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)
  have hD : 0 ≤ D := (abs_nonneg J).trans (le_max_left ..)
  have hg : 0 < g := half_pos hc
  refine ⟨C, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := Auxiliary71.small_errors (W := 2) (Cw := Cw)
    (by norm_num) hc (div_pos hP hε)
  obtain ⟨nη, hlarge⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  refine ⟨max (max (max nB nA) (max nJ nW)) (max nη 1), ?_⟩
  intro L hL T history t ht ht₀ htT s hs
  obtain ⟨_, win, data⟩ := hW L (by omega) T history
  let d := flowLambda L t
  let h := 2 * Real.log (1 / d)
  let G := flowG L s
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
  have hd₁ : d < 1 := hdsmall.trans (by norm_num)
  have hh : 0 < h := mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hd).mpr (by simpa using hd₁)))
  change flowTime L s = flowTime L t - h at hs
  obtain ⟨_, _, _, compare, b, _, hbhalf, hbtime⟩ := win t ht ht₀ htT
  have hshalf : entryS0 L / 2 ≤ flowTime L s := by rwa [hs, ← hbtime]
  have hst : s < t := by
    by_contra! hts
    have hfin : susceptibility L s ≠ ⊤ := by
      intro htop
      rw [flowTime, chiReal_coe, htop, ENNReal.toReal_top, Real.log_zero] at hshalf
      exact hhalf.not_ge hshalf
    have hχt := chiReal_pos (show ENNReal.ofReal (t : ℝ) < criticalIntensity L by simpa using ht)
    have hmono : flowTime L t ≤ flowTime L s := Real.log_le_log hχt
      (by simpa only [chiReal_coe] using ENNReal.toReal_mono hfin (susceptibility_mono L hts))
    linarith only [hmono, hs, hh]
  have hsub := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hsT : flowTime L s ≤ T := by linarith only [hs, htT, hh]
  have sdata := data s hsub hshalf hsT
  have hgap : flowTime L t - flowTime L s = h := by linarith only [hs]
  obtain ⟨_, hGratio, hXratio, _⟩ := compare s hst.le hgap.le
  rw [hgap] at hXratio
  have hGt : 0 < flowG L t :=
    (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le tdata.2.2.2.1
  have hGlow : g * d ^ (0.287 : ℝ) ≤ G := by
    have hratio := (abs_le.mp (hGratio.trans herr)).1
    have hlo : 1 / 2 ≤ flowG L s / flowG L t := by linarith only [hratio]
    have hle := (le_div_iff₀ hGt).mp hlo
    dsimp [g, G]
    linarith only [hle, tdata.2.2.2.1]
  have hGpos : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hGlow
  have hGtwo : G ≤ 2 := Auxiliary92.window_G_upper hsub sdata.1 sdata.2.2.2.2.1
  have hXpos : 0 < xiSqReal L t := by
    rw [← corrLength_sq]
    exact sq_pos_of_pos (Auxiliary92.corrLength_pos (by omega) htpos ht)
  have hexp : Real.exp (-h) = d ^ 2 := by
    dsimp [h]
    rw [one_div, Real.log_inv, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log hd, sq]
  have hX : xiSqReal L s ≤ 2 * xiSqReal L t * d ^ 2 := by
    have hratio := (abs_le.mp (hXratio.trans herr)).2
    have hle : xiSqReal L s / (xiSqReal L t * Real.exp (-h)) ≤ 2 := by linarith only [hratio]
    rw [hexp, div_le_iff₀ (by positivity)] at hle
    linarith only [hle]
  have hpow (x : ℝ≥0) : corrLength L x ^ (2 * N) = xiSqReal L x ^ N := by
    rw [pow_mul, corrLength_sq]
  let ms := twoPointMoment L s (2 * N)
  let mt := twoPointMoment L t (2 * N)
  have hm₀ (x : ℝ≥0) : 0 ≤ twoPointMoment L x (2 * N) :=
    tsum_nonneg (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L x z))
  have hms : 0 ≤ ms := hm₀ s
  have hmt : 0 ≤ mt := hm₀ t
  have hxs := xiSqReal_nonneg L s
  have hm : ms ≤ D * xiSqReal L s ^ N / G ^ (N - 1) := by
    rcases le_total (entryS0 L) (flowTime L s) with hsPost | hsEntry
    · have hcrude := hJ L (by omega) T history s hsub hsPost hsT
      rw [hpow] at hcrude
      have hsigma := Auxiliary92.sigmaMoment_nonneg L s (2 * N) hGpos.le
      have hJD : J ≤ D := (le_abs_self J).trans (le_max_left ..)
      exact (le_add_of_nonneg_right hsigma).trans (hcrude.trans (by gcongr))
    · have hinit := (history.2 s hsub hshalf hsEntry).2.2.2.2.2.2.1 N
      rw [hpow] at hinit
      apply (le_div_iff₀ (pow_pos hGpos _)).2
      have hinit' : ms ≤ |K N| * xiSqReal L s ^ N :=
        hinit.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hxs _))
      calc
        ms * G ^ (N - 1) ≤ (|K N| * xiSqReal L s ^ N) * 2 ^ (N - 1) := by gcongr
        _ = (|K N| * 2 ^ (N - 1)) * xiSqReal L s ^ N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hxs _)
  have hdel := delayed_bound hN hD hg hd hd₁.le hGlow hxs hXpos.le hX hm
  have hscale : D * 2 ^ N / g ^ (N + 2) ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hBC : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  refine ⟨?_, ?_, ?_⟩
  · let k := (1 + h) * Real.sqrt (d / G ^ 3)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hkε : P * k ≤ ε := by
      have hsmall' := herrPure G hGlow
      change (P / ε) * (1 + h) * Real.sqrt (d / G ^ 3) ≤ 1 / 16 at hsmall'
      calc
        _ = ((P / ε) * (1 + h) * Real.sqrt (d / G ^ 3)) * ε := by
          dsimp [k]
          field_simp
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hsmall'.trans (by norm_num)) hε.le
        _ = _ := one_mul _
    let H := seedSpatialMoment L s t
    change pairEval L s (pairLift (fun A B => H (2 * N) A * H 0 B + H 0 A * H (2 * N) B)) ≤ _
    rw [pure_pair_sum hsub t (2 * N)]
    apply pure_scalar_bound hmt hms hGpos hkε (le_max_left ..)
    have htime : flowTime L s = flowTime L t - (2 : ℕ) * Real.log (1 / flowLambda L t) := by
      simpa only [Nat.cast_ofNat] using hs
    have hraw := (hA L (by omega) T history t ht ht₀ htT s htime).1
    change pairEval L s (pairLift (fun A B => H (2 * N) A * H 0 B)) ≤
      ENNReal.ofReal (mt + A * (k * mt + ms / G ^ 3)) at hraw
    exact hraw.trans (ENNReal.ofReal_le_ofReal
      (add_le_add_right (mul_le_mul_of_nonneg_right hAP (by positivity)) _))
  · have hraw := (hB L (by omega) T history s t hst ht hshalf ht₀ htT).2
    apply hraw.trans (ENNReal.ofReal_le_ofReal ?_)
    change B * ms / G ^ 3 ≤ C * ms / G ^ 3
    gcongr
  · rw [hpow]
    exact hdel.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (pow_nonneg hd.le _)) (pow_nonneg hXpos.le _))

end Z6
