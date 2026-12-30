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
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-! # Mixed spatial moments on the bad event -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary60 (Site pairEval pairLift)

private noncomputable def earlierMoment (p : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p)

private theorem earlierMoment_shift (p : ℕ) (z : Site) (A : Finset Site) :
    earlierMoment p (A.map (Equiv.addRight z).toEmbedding) = earlierMoment p A := by
  simp only [earlierMoment, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply,
    show ∀ x : Site, Equiv.addRight z x = x + z from fun _ => rfl,
    add_sub_add_right_eq_sub]

private theorem powers_mul_le_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) :
    ENNReal.ofReal (x ^ p) * ENNReal.ofReal (y ^ q) ≤
      ENNReal.ofReal (x ^ (p + q)) + ENNReal.ofReal (y ^ (p + q)) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hx _)]
  rcases le_total x y with h | h
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_add_of_nonneg_left zero_le)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hy _)
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_add_of_nonneg_right zero_le)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _)

/-- Average the inequality for two powers over the two pairs of seed vertices. -/
private theorem earlierMoment_mul_le (p q : ℕ) (A B : Finset Site) :
    earlierMoment p A * earlierMoment q B ≤
      earlierMoment (p + q) A + earlierMoment (p + q) B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [earlierMoment]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [earlierMoment]
  let r (F : Finset Site) : ℝ≥0∞ := ((F.card : ℝ≥0∞) ^ 2)⁻¹
  let d (n : ℕ) (a b : Site) := ENNReal.ofReal (‖latticeEuclid (a - b)‖ ^ n)
  let S (n : ℕ) (F : Finset Site) := ∑ a ∈ F, ∑ b ∈ F, d n a b
  have havg (F : Finset Site) (hF : F.Nonempty) :
      r F * (∑ _a ∈ F, ∑ _b ∈ F, (1 : ℝ≥0∞)) = 1 := by
    simpa [r, Finset.sum_const, nsmul_eq_mul, pow_two] using
      ENNReal.inv_mul_cancel
        (show (F.card : ℝ≥0∞) ^ 2 ≠ 0 from pow_ne_zero _ (by exact_mod_cast hF.card_ne_zero))
        (show (F.card : ℝ≥0∞) ^ 2 ≠ ⊤ from ENNReal.pow_ne_top (by simp))
  have cross (f g : Site → Site → ℝ≥0∞) :
      (∑ a ∈ A, ∑ a' ∈ A, f a a') * (∑ b ∈ B, ∑ b' ∈ B, g b b') =
        ∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B, f a a' * g b b' := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  change (r A * S p A) * (r B * S q B) ≤ r A * S (p + q) A + r B * S (p + q) B
  calc
    _ = (r A * r B) * (∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
        d p a a' * d q b b') := by
      rw [← cross]
      change (r A * S p A) * (r B * S q B) = (r A * r B) * (S p A * S q B)
      ac_rfl
    _ ≤ (r A * r B) * (∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
        (d (p + q) a a' + d (p + q) b b')) := by
      refine mul_le_mul_right (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_) _
      exact powers_mul_le_add _ _ (norm_nonneg _) (norm_nonneg _) p q
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [mul_add]
      have ha : (∑ a ∈ A, ∑ a' ∈ A, ∑ _b ∈ B, ∑ _b' ∈ B, d (p + q) a a') =
          S (p + q) A * (∑ _b ∈ B, ∑ _b' ∈ B, (1 : ℝ≥0∞)) := by
        simpa only [S, mul_one] using (cross (d (p + q)) (fun _ _ => 1)).symm
      have hb : (∑ _a ∈ A, ∑ _a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B, d (p + q) b b') =
          (∑ _a ∈ A, ∑ _a' ∈ A, (1 : ℝ≥0∞)) * S (p + q) B := by
        simpa only [S, one_mul] using (cross (fun _ _ => 1) (d (p + q))).symm
      rw [ha, hb]
      calc
        _ = (r A * S (p + q) A) * (r B * (∑ _b ∈ B, ∑ _b' ∈ B, 1)) +
            (r B * S (p + q) B) * (r A * (∑ _a ∈ A, ∑ _a' ∈ A, 1)) := by ac_rfl
        _ = _ := by rw [havg B hB, havg A hA, mul_one, mul_one]

private theorem pairEval_add {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → Set Site → ℝ≥0∞) :
    pairEval L s (fun A B => F A B + G A B) = pairEval L s F + pairEval L s G := by
  unfold pairEval
  simp only [mul_add]
  rw [← ENNReal.add_div]
  congr 1
  exact Auxiliary45.rootBracket_pair_add hs
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)

private theorem pairEval_const_mul {L : ℕ} {s : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (F : Set Site → Set Site → ℝ≥0∞) :
    pairEval L s (fun A B => c * F A B) = c * pairEval L s F := by
  unfold pairEval rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun B => by ring

private theorem pairEval_mono {L : ℕ} {s : ℝ≥0} {F G : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A B, F A B ≤ G A B) : pairEval L s F ≤ pairEval L s G := by
  unfold pairEval rootBracket
  gcongr with ω
  exact tsum_le_tsum fun B => mul_le_mul_right (h _ B) _

private theorem earlierMoment_marginals {L : ℕ} {s : ℝ≥0} (hL : 1 ≤ L)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L s)
    (hattach : ∀ A : Finset Site, A.Nonempty → attachRate L s 1 A ≤ (flowG L s)⁻¹)
    (p : ℕ)
    (hr : volumeBiased L s (finLift (earlierMoment p)) = ENNReal.ofReal (twoPointMoment L s p)) :
    let R := ENNReal.ofReal (twoPointMoment L s p / flowG L s)
    pairEval L s (fun A _ => finLift (earlierMoment p) A) ≤ R ∧
      pairEval L s (fun _ B => finLift (earlierMoment p) B) ≤ R := by
  classical
  have hD (A : Set Site) :
      ENNReal.ofReal (finLift (attachRate L s 1) A) ≤ ENNReal.ofReal (flowG L s)⁻¹ := by
    apply ENNReal.ofReal_le_ofReal
    by_cases hA : A.Finite
    · rw [finLift, dite_eq_left hA]
      rcases hA.toFinset.eq_empty_or_nonempty with h | h
      · simp [h, attachRate, inv_nonneg.mpr hG.le]
      · exact hattach _ h
    · simp [finLift, hA, inv_nonneg.mpr hG.le]
  have hscale : ENNReal.ofReal (flowG L s)⁻¹ * volumeBiased L s (finLift (earlierMoment p)) =
      ENNReal.ofReal (twoPointMoment L s p / flowG L s) := by
    rw [hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le), mul_comm, ← div_eq_mul_inv]
  exact ⟨(Auxiliary415.pair_left_le hL hs hD _).trans_eq hscale,
    (Auxiliary415.pair_right_le hL hs hD _ (Auxiliary60.lift_shift _ (earlierMoment_shift p))).trans_eq hscale⟩

/-- Keep the bad-event indicator only on the product of the two terminal moments. -/
private theorem pair_bad_product {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) {p q : ℕ}
    (U V : Finset Site → ℝ≥0∞) (bad : Finset Site → Finset Site → Prop) [DecidableRel bad]
    {c m n P R S T : ℝ≥0∞} (hc : c ≠ ⊤) (hm : m ≠ ⊤) (hn : n ≠ ⊤)
    (hU : ∀ A, U A ≤ c * (m + earlierMoment p A))
    (hV : ∀ B, V B ≤ c * (n + earlierMoment q B))
    (hP : pairEval L s (pairLift (fun A B => if bad A B then 1 else 0)) ≤ P)
    (hR : pairEval L s (fun A _ => finLift (earlierMoment p) A) ≤ R)
    (hS : pairEval L s (fun _ B => finLift (earlierMoment q) B) ≤ S)
    (hTA : pairEval L s (fun A _ => finLift (earlierMoment (p + q)) A) ≤ T)
    (hTB : pairEval L s (fun _ B => finLift (earlierMoment (p + q)) B) ≤ T) :
    pairEval L s (pairLift (fun A B => if bad A B then U A * V B else 0)) ≤
      c ^ 2 * (m * n * P + m * S + n * R + T + T) := by
  classical
  let I := pairLift (fun A B => if bad A B then 1 else 0)
  let F := finLift (earlierMoment p)
  let J := finLift (earlierMoment q)
  let W := finLift (earlierMoment (p + q))
  let upper (A B : Set Site) := c ^ 2 *
    (m * n * I A B + m * J B + n * F A + W A + W B)
  refine (pairEval_mono (G := upper) ?_).trans ?_
  · intro A B
    by_cases ha : A.Finite
    · by_cases hb : B.Finite
      · simp only [upper, I, F, J, W, pairLift, finLift, dite_eq_left ha, dite_eq_left hb]
        split_ifs
        · calc
            _ ≤ (c * (m + earlierMoment p ha.toFinset)) *
                (c * (n + earlierMoment q hb.toFinset)) := mul_le_mul' (hU _) (hV _)
            _ = c ^ 2 * (m * n + m * earlierMoment q hb.toFinset +
                n * earlierMoment p ha.toFinset +
                earlierMoment p ha.toFinset * earlierMoment q hb.toFinset) := by ring
            _ ≤ _ := by
              rw [mul_one, add_assoc (_ + _ + _)]
              exact mul_le_mul_right (add_le_add_right (earlierMoment_mul_le p q _ _) _) _
        · exact zero_le
      · simp [pairLift, finLift, ha, hb]
    · simp [pairLift, finLift, ha]
  · have hc2 : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hc
    have hmn : m * n ≠ ⊤ := ENNReal.mul_ne_top hm hn
    simp only [upper, pairEval_const_mul hc2, pairEval_add hs, pairEval_const_mul hmn,
      pairEval_const_mul hm, pairEval_const_mul hn]
    exact mul_le_mul_right (add_le_add (add_le_add
      (add_le_add (add_le_add (mul_le_mul_right hP _) (mul_le_mul_right hS _))
        (mul_le_mul_right hR _)) hTA) hTB) _

/-- The window contraction absorbs all three inverse powers outside the earlier moment. -/
private theorem delayed_moment_cost {N i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N)
    {D g G d X Y m : ℝ} (hD : 0 ≤ D) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hG : g * d ^ (0.287 : ℝ) ≤ G)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : Y ≤ 2 * X * d ^ 2)
    (hm : m ≤ D * Y ^ i / G ^ (i - 1)) :
    m / G ^ 3 ≤ (D * 2 ^ N / g ^ (N + 2)) * d * X ^ i := by
  let u := d ^ (0.287 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hd _
  have hu₁ : u ≤ 1 := Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hG₀ : 0 < G := (mul_pos hg hu).trans_le hG
  have hd₃ : d ≤ u ^ 3 := by
    rw [← Real.rpow_natCast u, ← Real.rpow_mul hd.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (show (0.287 : ℝ) * (3 : ℕ) ≤ 1 by norm_num)
  have hcoupling : d ^ (2 * i - 1) ≤ u ^ (i + 2) := calc
    _ ≤ (u ^ 3) ^ (2 * i - 1) := pow_le_pow_left₀ hd.le hd₃ _
    _ = u ^ (3 * (2 * i - 1)) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_of_le_one hu.le hu₁ (by omega)
  have hratio : d ^ (2 * i - 1) / G ^ (i + 2) ≤ 1 / g ^ (N + 2) := by
    rw [div_le_div_iff₀ (pow_pos hG₀ _) (pow_pos hg _), one_mul, mul_comm]
    calc
      g ^ (N + 2) * d ^ (2 * i - 1) ≤ g ^ (i + 2) * u ^ (i + 2) :=
        mul_le_mul (pow_le_pow_of_le_one hg.le hg₁ (by omega)) hcoupling (by positivity) (by positivity)
      _ = (g * u) ^ (i + 2) := (mul_pow ..).symm
      _ ≤ G ^ (i + 2) := pow_le_pow_left₀ (mul_nonneg hg.le hu.le) hG _
  have hGpow : i - 1 + 3 = i + 2 := by omega
  have hdpow : 2 * i - 1 + 1 = 2 * i := by omega
  calc
    _ ≤ D * Y ^ i / G ^ (i - 1) / G ^ 3 := by gcongr
    _ = D * Y ^ i / G ^ (i + 2) := by rw [div_div, ← pow_add, hGpow]
    _ ≤ D * (2 * X * d ^ 2) ^ i / G ^ (i + 2) := by gcongr
    _ = (D * 2 ^ i * d * X ^ i) * (d ^ (2 * i - 1) / G ^ (i + 2)) := by
      have hd' : d ^ (2 * i) = d ^ (2 * i - 1) * d := by
        rw [← pow_succ, hdpow]
      rw [mul_pow, mul_pow, ← pow_mul, hd']
      ring
    _ ≤ (D * 2 ^ N * d * X ^ i) * (1 / g ^ (N + 2)) := by
      apply mul_le_mul _ hratio (by positivity) (by positivity)
      have hp : (2 : ℝ) ^ i ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hiN
      gcongr
    _ = _ := by ring

private theorem mixed_scalar_bound (i k : ℕ) {C H P E G d X mi mk msum : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hG : 0 < G) (hd : 0 ≤ d) (hX : 0 ≤ X)
    (hmi : 0 ≤ mi) (hmk : 0 ≤ mk) (hmsum : 0 ≤ msum)
    (hi : mi / G ^ 3 ≤ E * d * X ^ i) (hk : mk / G ^ 3 ≤ E * d * X ^ k)
    (hsum : msum / G ^ 3 ≤ E * d * X ^ (i + k)) :
    ENNReal.ofReal (C / G) ^ 2 *
      (ENNReal.ofReal (H * X ^ i) * ENNReal.ofReal (H * X ^ k) *
        ENNReal.ofReal (P * d ^ (3 / 5 : ℝ)) +
        ENNReal.ofReal (H * X ^ i) * ENNReal.ofReal (mk / G) +
        ENNReal.ofReal (H * X ^ k) * ENNReal.ofReal (mi / G) +
        ENNReal.ofReal (msum / G) + ENNReal.ofReal (msum / G)) ≤
      ENNReal.ofReal ((C ^ 2 * H ^ 2 * P) * d ^ (3 / 5 : ℝ) * X ^ (i + k) / G ^ 2 +
        (C ^ 2 * (2 * H * E + 2 * E)) * d * X ^ (i + k)) := by
  have hrpow : 0 ≤ d ^ (3 / 5 : ℝ) := Real.rpow_nonneg hd _
  rw [← ENNReal.ofReal_pow (div_nonneg hC hG.le)]
  repeat' first
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C ^ 2 * H ^ 2 * P * d ^ (3 / 5 : ℝ) * X ^ (i + k) / G ^ 2 +
        C ^ 2 * (H * X ^ i * (mk / G ^ 3) + H * X ^ k * (mi / G ^ 3) +
          msum / G ^ 3 + msum / G ^ 3) := by
      rw [pow_add]
      ring
    _ ≤ C ^ 2 * H ^ 2 * P * d ^ (3 / 5 : ℝ) * X ^ (i + k) / G ^ 2 +
        C ^ 2 * (H * X ^ i * (E * d * X ^ k) + H * X ^ k * (E * d * X ^ i) +
          E * d * X ^ (i + k) + E * d * X ^ (i + k)) := by gcongr
    _ = _ := by rw [pow_add]; ring

set_option linter.unusedVariables false in
/-- The mixed terms on the bad event before the spatial-moment stop. -/
theorem spatial_moments_bad_event_mixed_of_inputs
    (h_spatial_moments_bad_event_prob : ∀ (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)))
    (h_spatial_seed_bound : ∀ (p : ℕ) (hp : 2 ≤ p)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt p A ≤
          ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
            (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
            ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))))
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      seedSpatialMoment L βs βt 0 A =
        susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
            ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
    volumeBiased L βs (finLift fun A =>
        ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
      ENNReal.ofReal (twoPointMoment L βs p) ∧
    volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
      ENNReal.ofReal (twoPointMoment L βt p))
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
    (h_spatial_moments_stopping_setup : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (N : ℕ) (hN : 1 ≤ N) (H : ℝ) (hH : 1 ≤ H)
    (hY : twoPointMoment L β (2 * N) ≤ H * corrLength L β ^ (2 * N)),
    (∀ j : ℕ, j ≤ N →
      twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j)) ∧
    (12 ≤ N → twoPointMoment L β 24 ≤ H * corrLength L β ^ 24))
    (h_crude_spatial_window_transport : ∀ (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
        (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    F A') (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
            volumeBiased L βs (finLift fun A =>
              ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
        volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
          ENNReal.ofReal (2 * flowLambda L βt) ∧
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
            ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A)
    (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    if ¬(seedRadialMoment L βs βt 2 A' ≤ 2 ∧ seedRadialMoment L βs βt 2 B' ≤ 2) then
                seedSpatialMoment L βs βt (2 * j) A' * seedSpatialMoment L βs βt (2 * N - 2 * j) B' else 0) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ) * corrLength L βt ^ (2 * N) / flowG L βs ^ 2 +
            CH * flowLambda L βt * corrLength L βt ^ (2 * N)) := by
  classical
  intro H hH
  obtain ⟨P, nP, prob⟩ := h_spatial_moments_bad_event_prob N hN δ M c₀ K K' hc₀ hc₀1 H hH
  choose Cs ns seed using fun i : ℕ =>
    h_spatial_seed_bound (2 * (i + 1)) (by omega) δ M c₀ K K' hc₀ hc₀1
  choose Cr nr crude using fun i : ℕ =>
    h_crude_spatial_moment_bound (i + 1) (by omega) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, nW, window⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, nR, transport⟩ := h_crude_spatial_window_transport 2 (Or.inr rfl) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨η, hη, small⟩ := Auxiliary71.small_errors (W := 2) (Cw := Cw) (by norm_num) hc zero_lt_one
  obtain ⟨nη, entryLarge⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  let C := ∑ i ∈ Finset.range N, |Cs i|
  let D := ∑ i ∈ Finset.range N, (|Cr i| + |K (i + 1)| * 2 ^ N)
  let g := min (c / 2) 1
  let E := D * 2 ^ N / g ^ (N + 2)
  let A := C ^ 2 * H ^ 2 * |P|
  let B := C ^ 2 * (2 * H * E + 2 * E)
  let CH := (N : ℝ) * (A + B)
  let cutoff := 1 + nP + nW + nR + nη + ∑ i ∈ Finset.range N, (ns i + nr i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg (Cs i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  have hg : 0 < g := lt_min (half_pos hc) zero_lt_one
  have hg₁ : g ≤ 1 := min_le_right _ _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  refine ⟨CH, cutoff, ?_⟩
  intro L hL T history t ht ht₀ htT s htime hstop
  have hcut (i : ℕ) (hi : i < N) : ns i + nr i ≤ L := by
    have hh := Finset.single_le_sum (f := fun j => ns j + nr j)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    dsimp [cutoff] at hL
    omega
  dsimp [cutoff] at hL
  obtain ⟨_, win, data⟩ := window L (by omega) T history
  let d := flowLambda L t
  let h := 2 * Real.log (1 / d)
  let G := flowG L s
  let X := xiSqReal L t
  let Y := xiSqReal L s
  have hentry := entryLarge L (by omega)
  have hhalf : 0 < entryS0 L / 2 := (div_pos hCt hη).trans_le hentry
  have hthalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hhalf, ht₀]
  have tdata := data t ht hthalf htT
  have htpos : 0 < (t : ℝ) := by linarith only [tdata.1]
  have hd : 0 < d := flowLambda_pos (by omega) htpos (by simpa using ht)
  have hdη : d ≤ η := by
    apply (mul_le_mul_iff_right₀ (div_pos hCt hη)).mp
    rw [div_mul_cancel₀ _ hη.ne']
    exact (le_div_iff₀ hd).mp ((hentry.trans hthalf).trans tdata.2.2.1)
  obtain ⟨hdsmall, herr, _⟩ := small d ⟨hd, hdη⟩
  have hd₁ : d < 1 := hdsmall.trans (by norm_num)
  have hh : 0 < h := mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ hd).mpr (by simpa using hd₁)))
  have htransport := transport L (by omega) T history t ht ht₀ htT s
    (by simpa only [Nat.cast_ofNat] using htime)
  obtain ⟨hshalf, hstle, _, _, hattach, _⟩ := htransport
  have hs : flowTime L s = flowTime L t - h := htime
  have hst : s < t := lt_of_le_of_ne hstle (by
    intro heq
    rw [heq] at hs
    linarith only [hs, hh])
  have hsub := (ENNReal.coe_le_coe.mpr hstle).trans_lt ht
  have hsT : flowTime L s ≤ T := by linarith only [hs, htT, hh]
  have sdata := data s hsub hshalf hsT
  have hgap : flowTime L t - flowTime L s = h := by linarith only [hs]
  obtain ⟨_, _, _, compare, _⟩ := win t ht ht₀ htT
  obtain ⟨_, hGratio, hXratio, _⟩ := compare s hstle hgap.le
  rw [hgap] at hXratio
  have hGt : 0 < flowG L t :=
    (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le tdata.2.2.2.1
  have hGlow : g * d ^ (0.287 : ℝ) ≤ G := by
    have hlo := (abs_le.mp (hGratio.trans herr)).1
    have hratio : 1 / 2 ≤ flowG L s / flowG L t := by linarith only [hlo]
    have hlow := (le_div_iff₀ hGt).mp hratio
    calc
      _ ≤ (c / 2) * d ^ (0.287 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hd.le _)
      _ ≤ _ := by linarith only [hlow, tdata.2.2.2.1]
  have hGpos : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hGlow
  have hGtwo : G ≤ 2 := Auxiliary92.window_G_upper hsub sdata.1 sdata.2.2.2.2.1
  have hX : 0 < X := by
    change 0 < xiSqReal L t
    rw [← corrLength_sq]
    exact sq_pos_of_pos (Auxiliary92.corrLength_pos (by omega) htpos ht)
  have hY : 0 ≤ Y := xiSqReal_nonneg L s
  have hexp : Real.exp (-h) = d ^ 2 := by
    dsimp [h]
    rw [one_div, Real.log_inv, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log hd, sq]
  have hXY : Y ≤ 2 * X * d ^ 2 := by
    have hratio := (abs_le.mp (hXratio.trans herr)).2
    have hle : Y / (X * Real.exp (-h)) ≤ 2 := by
      dsimp only [X, Y]
      linarith only [hratio]
    rw [hexp, div_le_iff₀ (by positivity)] at hle
    linarith only [hle]
  have hpow (b : ℝ≥0) (i : ℕ) : corrLength L b ^ (2 * i) = xiSqReal L b ^ i := by
    rw [pow_mul, corrLength_sq]
  let m (i : ℕ) := twoPointMoment L s (2 * i)
  have hm₀ (i : ℕ) : 0 ≤ m i :=
    tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L s z)
  have hcrude (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) : m i ≤ D * Y ^ i / G ^ (i - 1) := by
    let j := i - 1
    have hji : j + 1 = i := by dsimp [j]; omega
    have hjN : j < N := by omega
    have hjL := hcut j hjN
    have hDj : |Cr j| + |K (j + 1)| * 2 ^ N ≤ D :=
      Finset.single_le_sum (f := fun k => |Cr k| + |K (k + 1)| * 2 ^ N)
        (fun k _ => by positivity) (Finset.mem_range.mpr hjN)
    have hCrD : Cr j ≤ D := (le_abs_self _).trans ((le_add_of_nonneg_right (by positivity)).trans hDj)
    have hKD : |K i| * 2 ^ N ≤ D := by
      rw [← hji]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hDj
    rcases le_total (entryS0 L) (flowTime L s) with hpost | hinit
    · have hc' := crude j L (by omega) T history s hsub hpost hsT
      rw [hji, hpow] at hc'
      have hsigma := Auxiliary92.sigmaMoment_nonneg L s (2 * i) hGpos.le
      exact (le_add_of_nonneg_right hsigma).trans (hc'.trans (by gcongr))
    · have hinit' := (history.2 s hsub hshalf hinit).2.2.2.2.2.2.1 i
      rw [hpow] at hinit'
      apply (le_div_iff₀ (pow_pos hGpos _)).mpr
      have hinit'' : m i ≤ |K i| * Y ^ i :=
        hinit'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hY _))
      have hGpow : G ^ (i - 1) ≤ (2 : ℝ) ^ N :=
        (pow_le_pow_left₀ hGpos.le hGtwo _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      calc
        _ ≤ (|K i| * Y ^ i) * 2 ^ N := mul_le_mul hinit'' hGpow (by positivity) (by positivity)
        _ = (|K i| * 2 ^ N) * Y ^ i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKD (by positivity)
  have hcost (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) : m i / G ^ 3 ≤ E * d * X ^ i :=
    delayed_moment_cost hi hiN hD hg hg₁ hd hd₁.le hGlow hX.le hY hXY (hcrude i hi hiN)
  have hterminal (i : ℕ) (hiN : i ≤ N) : twoPointMoment L t (2 * i) ≤ H * X ^ i := by
    have hsetup := (h_spatial_moments_stopping_setup L t ht N (by omega) H hH hstop).1 i hiN
    rw [hpow] at hsetup
    have he : (i : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < N by omega))).mpr
      (by exact_mod_cast hiN)
    exact hsetup.trans (mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hH he) (by positivity))
  have hseed (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (F : Finset Site) :
      seedSpatialMoment L s t (2 * i) F ≤
        ENNReal.ofReal (C / G) * (ENNReal.ofReal (H * X ^ i) + earlierMoment (2 * i) F) := by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp [seedSpatialMoment]
    let j := i - 1
    have hji : j + 1 = i := by dsimp [j]; omega
    have hjN : j < N := by omega
    have hjL := hcut j hjN
    have hjC : Cs j ≤ C := (le_abs_self _).trans
      (Finset.single_le_sum (fun n _ => abs_nonneg (Cs n)) (Finset.mem_range.mpr hjN))
    have hraw := seed j L (by omega) T history s t hst ht hshalf htT F hF
    rw [hji] at hraw
    exact hraw.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hjC hGpos.le))
      (add_le_add_left (ENNReal.ofReal_le_ofReal (hterminal i hiN)) _))
  let bad (A B : Finset Site) :=
    ¬(seedRadialMoment L s t 2 A ≤ 2 ∧ seedRadialMoment L s t 2 B ≤ 2)
  have hprob : pairEval L s (pairLift (fun A B => if bad A B then 1 else 0)) ≤
      ENNReal.ofReal (|P| * d ^ (3 / 5 : ℝ)) :=
    (prob L (by omega) T history t ht ht₀ htT s htime hstop).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hd.le _)))
  have hmarg (i : ℕ) := earlierMoment_marginals (by omega : 1 ≤ L) hsub hGpos hattach
    (2 * i) (h_spatial_reroot L s t hst ht (2 * i)).2.1
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 (N - 1)) :
      pairEval L s (pairLift (fun A B => if bad A B then
        seedSpatialMoment L s t (2 * i) A * seedSpatialMoment L s t (2 * N - 2 * i) B else 0)) ≤
        ENNReal.ofReal (A * d ^ (3 / 5 : ℝ) * X ^ N / G ^ 2 + B * d * X ^ N) := by
    obtain ⟨hi₁, hiN⟩ := Finset.mem_Icc.mp hi
    let k := N - i
    have hk : 1 ≤ k := by omega
    have hkN : k ≤ N := by omega
    have hik : i + k = N := by omega
    have htwo : 2 * N - 2 * i = 2 * k := by omega
    have horders : 2 * i + 2 * k = 2 * N := by omega
    rw [htwo]
    refine (pair_bad_product hsub _ _ bad (T := ENNReal.ofReal (m N / G))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hseed i hi₁ (by omega)) (hseed k hk hkN) hprob
      (hmarg i).1 (hmarg k).2 ?_ ?_).trans ?_
    · rw [horders]
      exact (hmarg N).1
    · rw [horders]
      exact (hmarg N).2
    · have hmixed := mixed_scalar_bound i k hC hH₀ (abs_nonneg P) hGpos hd.le hX.le
        (hm₀ i) (hm₀ k) (hm₀ N) (hcost i hi₁ (by omega)) (hcost k hk hkN)
        (by rw [hik]; exact hcost N (by omega) le_rfl)
      rw [hik] at hmixed
      exact hmixed
  let R := A * d ^ (3 / 5 : ℝ) * X ^ N / G ^ 2 + B * d * X ^ N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcard : (Finset.Icc 1 (N - 1)).card ≤ N := by
    refine (Finset.card_le_card (t := Finset.range N) ?_).trans_eq (Finset.card_range N)
    intro i hi
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  change (∑ i ∈ Finset.Icc 1 (N - 1), pairEval L s (pairLift (fun A B =>
    if bad A B then seedSpatialMoment L s t (2 * i) A *
      seedSpatialMoment L s t (2 * N - 2 * i) B else 0))) ≤
    ENNReal.ofReal (CH * d ^ (3 / 5 : ℝ) * corrLength L t ^ (2 * N) / G ^ 2 +
      CH * d * corrLength L t ^ (2 * N))
  rw [hpow]
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 (N - 1), ENNReal.ofReal R := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Finset.Icc 1 (N - 1)).card * R) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hR), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((N : ℝ) * R) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hR)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      dsimp only [R, CH]
      calc
        _ = ((N : ℝ) * A) * d ^ (3 / 5 : ℝ) * X ^ N / G ^ 2 +
            ((N : ℝ) * B) * d * X ^ N := by ring
        _ ≤ _ := by gcongr <;> linarith only [hA, hB])

end Z6
