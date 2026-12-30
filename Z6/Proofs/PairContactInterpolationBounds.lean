module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.PairSmallClusterContactMomentAux

/-! # Pair contact interpolation -/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev PairTest := Set Site → Set Site → ℝ≥0∞

private noncomputable abbrev pair (L : ℕ) (β : ℝ≥0) (F : PairTest) : ℝ≥0∞ :=
  Auxiliary83.contactIntegral L β F / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private noncomputable abbrev contact (L : ℕ) (β : ℝ≥0) : PairTest :=
  fun A C => mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)

private noncomputable abbrev volumeMark (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

private theorem pair_mono {L : ℕ} {β : ℝ≥0} {F H : PairTest}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hle : ∀ A C, F A C ≤ H A C) : pair L β F ≤ pair L β H :=
  ENNReal.div_le_div_right (Auxiliary83.contactIntegral_mono hβ
    (ae_of_all _ fun _ _ => hle _ _)) _

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : PairTest) :
    pair L β (fun A C => F A C + H A C) = pair L β F + pair L β H := by
  unfold pair
  rw [Auxiliary83.contactIntegral_add hβ, ENNReal.add_div]

private theorem pair_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {u : ℝ≥0∞} (hu : u ≠ ⊤) (F : PairTest) :
    pair L β (fun A C => u * F A C) = u * pair L β F := by
  unfold pair
  rw [Auxiliary83.contactIntegral_mul hβ u hu, mul_div_assoc]

private theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · exact ((mul_le_mul_left h y).trans_eq (pow_two y).symm).trans le_add_self
  · exact ((mul_le_mul_right h x).trans_eq (pow_two x).symm).trans le_self_add

private theorem ofReal_rpow_nat {d : ℝ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    ENNReal.ofReal (d ^ a) ^ n = ENNReal.ofReal (d ^ (a * n)) := by
  rw [← ENNReal.rpow_natCast, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd _),
    ← Real.rpow_mul hd.le]

private theorem cutoff_pow {d : ℝ} (hd : 0 < d) {a : ℝ} {w : ℝ≥0∞}
    (hw : ENNReal.ofReal (d ^ (-a)) ≤ w) (n : ℕ) :
    1 ≤ ENNReal.ofReal (d ^ (a * n)) * w ^ n := by
  have hinv : ENNReal.ofReal (d ^ a) * ENNReal.ofReal (d ^ (-a)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ← Real.rpow_add hd,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rw [← ofReal_rpow_nat hd, ← one_pow n, ← hinv, mul_pow]
  gcongr

private theorem cutoff_product {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {ε : ℝ} {m : ℕ} (hm : 1 ≤ ε * m) (y w : ℝ≥0∞) :
    y * w ≤ ENNReal.ofReal (d ^ (-ε)) * y +
      ENNReal.ofReal d * (y ^ 2 + w ^ (2 * (m + 1))) := by
  by_cases hw : w ≤ ENNReal.ofReal (d ^ (-ε))
  · exact (calc
      y * w ≤ y * ENNReal.ofReal (d ^ (-ε)) := mul_le_mul_right hw y
      _ = ENNReal.ofReal (d ^ (-ε)) * y := mul_comm _ _).trans le_self_add
  · have hlarge := cutoff_pow hd (not_le.mp hw).le m
    have hcoef : ENNReal.ofReal (d ^ (ε * m)) ≤ ENNReal.ofReal d := by
      exact ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow_of_exponent_ge hd hd' hm).trans_eq (Real.rpow_one d))
    calc
      y * w ≤ (ENNReal.ofReal (d ^ (ε * m)) * w ^ m) * (y * w) :=
        (one_mul _).symm.trans_le (mul_le_mul_left hlarge _)
      _ = ENNReal.ofReal (d ^ (ε * m)) * (y * w ^ (m + 1)) := by
        rw [pow_succ]
        ac_rfl
      _ ≤ ENNReal.ofReal d * (y ^ 2 + w ^ (2 * (m + 1))) := by
        rw [mul_comm (2 : ℕ), pow_mul]
        exact mul_le_mul' hcoef (mul_le_sq_add_sq _ _)
      _ ≤ _ := le_add_self

private theorem pair_cutoff_product {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (Y W : PairTest)
    {d ε C B : ℝ} {m : ℕ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε)
    (hm : 1 ≤ ε * m) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h₁ : pair L β Y ≤ ENNReal.ofReal (6 * d))
    (h₂ : pair L β (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal C)
    (hW : pair L β (fun A D => W A D ^ (2 * (m + 1))) ≤ ENNReal.ofReal B) :
    pair L β (fun A D => Y A D * W A D) ≤ ENNReal.ofReal ((6 + C + B) * d ^ (1 - ε)) := by
  calc
    _ ≤ pair L β (fun A D => ENNReal.ofReal (d ^ (-ε)) * Y A D +
          ENNReal.ofReal d * (Y A D ^ 2 + W A D ^ (2 * (m + 1)))) :=
      pair_mono hβ fun A D => cutoff_product hd hd' hm (Y A D) (W A D)
    _ ≤ ENNReal.ofReal (d ^ (-ε)) * ENNReal.ofReal (6 * d) +
          ENNReal.ofReal d * (ENNReal.ofReal C + ENNReal.ofReal B) := by
      rw [pair_add hβ, pair_mul hβ ENNReal.ofReal_ne_top,
        pair_mul hβ ENNReal.ofReal_ne_top, pair_add hβ]
      exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right (add_le_add h₂ hW) _)
    _ = ENNReal.ofReal (6 * d ^ (1 - ε) + d * (C + B)) := by
      have hexp : (-ε) + 1 = 1 - ε := by ring
      have heq : d ^ (-ε) * d = d ^ (1 - ε) := by
        rw [← hexp, Real.rpow_add hd, Real.rpow_one]
      rw [← ENNReal.ofReal_add hC hB, ← ENNReal.ofReal_mul hd.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [mul_comm (6 : ℝ), ← mul_assoc, heq, mul_comm (6 : ℝ)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hdd : d ≤ d ^ (1 - ε) :=
        (Real.rpow_one d).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith))
      calc
        _ ≤ 6 * d ^ (1 - ε) + d ^ (1 - ε) * (C + B) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hdd (add_nonneg hC hB)) _
        _ = _ := by ring

private theorem cutoff_tail {d : ℝ} (hd : 0 < d) (a : ℝ) (N : ℕ)
    (y z z' : ℝ≥0∞) :
    (if ENNReal.ofReal (d ^ (-a)) < max z z' then y else 0) ≤
      ENNReal.ofReal (d ^ (a * N)) * (y ^ 2 + z ^ (2 * N) + z' ^ (2 * N)) := by
  have h (w : ℝ≥0∞) (hw : ENNReal.ofReal (d ^ (-a)) ≤ w) :
      y ≤ ENNReal.ofReal (d ^ (a * N)) * (y ^ 2 + w ^ (2 * N)) := by
    calc
      y ≤ (ENNReal.ofReal (d ^ (a * N)) * w ^ N) * y :=
        (one_mul _).symm.trans_le (mul_le_mul_left (cutoff_pow hd hw N) _)
      _ = ENNReal.ofReal (d ^ (a * N)) * (y * w ^ N) := by ac_rfl
      _ ≤ _ := by
        rw [mul_comm (2 : ℕ), pow_mul]
        exact mul_le_mul_right (mul_le_sq_add_sq _ _) _
  split_ifs with hz
  · rcases lt_max_iff.mp hz with hz | hz'
    · exact (h z hz.le).trans (mul_le_mul_right le_self_add _)
    · exact (h z' hz'.le).trans (mul_le_mul_right
        (add_le_add_left (le_self_add : y ^ 2 ≤ y ^ 2 + z ^ (2 * N)) _) _)
  · exact zero_le

private theorem pair_cutoff_tail {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d C B : ℝ} (hd : 0 < d) (a : ℝ)
    (j N : ℕ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hY : pair L β (fun A D => contact L β A D ^ (2 * j)) ≤ ENNReal.ofReal C)
    (hZ : pair L β (fun A _ => volumeMark L β A ^ (2 * N)) ≤ ENNReal.ofReal B)
    (hZ' : pair L β (fun _ D => volumeMark L β D ^ (2 * N)) ≤ ENNReal.ofReal B) :
    pair L β (fun A D => if ENNReal.ofReal (d ^ (-a)) < max (volumeMark L β A) (volumeMark L β D)
      then contact L β A D ^ j else 0) ≤ ENNReal.ofReal ((C + B + B) * d ^ (a * N)) := by
  calc
    _ ≤ pair L β (fun A D => ENNReal.ofReal (d ^ (a * N)) *
          ((contact L β A D ^ j) ^ (2 : ℕ) + volumeMark L β A ^ (2 * N) +
            volumeMark L β D ^ (2 * N))) :=
      pair_mono hβ fun A D => cutoff_tail hd a N _ _ _
    _ ≤ ENNReal.ofReal (d ^ (a * N)) * (ENNReal.ofReal C + ENNReal.ofReal B + ENNReal.ofReal B) := by
      rw [pair_mul hβ ENNReal.ofReal_ne_top, pair_add hβ, pair_add hβ]
      have hs : ∀ x : ℝ≥0∞, (x ^ j) ^ (2 : ℕ) = x ^ (2 * j) := by
        intro x
        rw [← pow_mul, Nat.mul_comm]
      simp only [hs]
      exact mul_le_mul_right (add_le_add (add_le_add hY hZ) hZ') _
    _ = _ := by
      rw [← ENNReal.ofReal_add hC hB, ← ENNReal.ofReal_add (add_nonneg hC hB) hB,
        mul_comm, ← ENNReal.ofReal_mul (add_nonneg (add_nonneg hC hB) hB)]

private theorem marginal_moment_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hη : eta1 L β ≤ 1)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hZ : volumeBiased L β (fun A => volumeMark L β A ^ (2 * n)) ≤ ENNReal.ofReal B) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) *
      volumeMark L β A ^ n) ≤ ENNReal.ofReal (4 + B) := by
  let D := finLift (attachRate L β 1)
  let V := finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))
  have hvar : volumeBiased L β V = eta1 L β := by
    simp only [eta1, hmean, V]
  have hpoint (A : Set Site) : ENNReal.ofReal (D A) ^ 2 ≤ 2 * V A + 2 := by
    by_cases hA : A.Finite
    · let F := hA.toFinset
      have hF : (F : Set Site) = A := hA.coe_toFinset
      rw [← hF]
      dsimp only [D, V]
      rw [finLift_coe, finLift_coe]
      have hD : 0 ≤ attachRate L β 1 F := by
        unfold attachRate
        exact div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (mul_nonneg hG.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_pow hD, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (attachRate L β 1 F - 2)])
    · simp [D, V, finLift, hA]
  calc
    _ ≤ volumeBiased L β (fun A => (2 * V A + 2) + volumeMark L β A ^ (2 * n)) := by
      apply Auxiliary265.volumeBiased_mono'
      intro A
      rw [Nat.mul_comm 2 n, pow_mul]
      exact (mul_le_sq_add_sq _ _).trans (add_le_add (hpoint A) le_rfl)
    _ ≤ 2 * 1 + 2 * 1 + ENNReal.ofReal B := by
      rw [Auxiliary265.volumeBiased_add' hβ, Auxiliary265.volumeBiased_add' hβ, volumeBiased_const_mul hβ]
      have htwo : volumeBiased L β (fun _ => 2) = 2 * 1 := by
        calc
          _ = volumeBiased L β (fun _ => 2 * 1) := by simp
          _ = _ := by rw [volumeBiased_const_mul hβ, Auxiliary265.volumeBiased_one hβ]
      rw [hvar, htwo]
      exact add_le_add (add_le_add (mul_le_mul_right hη _) le_rfl) hZ
    _ = _ := by
      rw [show (2 * 1 + 2 * 1 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
        ← ENNReal.ofReal_add (by norm_num) hB]

private theorem normalized_marginal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (F : PairTest) (v : ℝ≥0∞)
    (h : Auxiliary83.contactIntegral L β F = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * v) :
    pair L β F = v := by
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hden : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 := by positivity
  unfold pair
  rw [h, mul_comm, ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top]

private theorem contact_moment_bound {L : ℕ} {β : ℝ≥0}
    (hG : 0 < flowG L β) (hη : eta1 L β ≤ 1)
    {M C B : ℝ} (hB : 0 ≤ B) (hBM : flowB L β ≤ M) (j : ℕ)
    (hz : volumeBiased L β (fun A => volumeMark L β A ^ (2 * j)) ≤ ENNReal.ofReal B)
    (h : pair L β (fun A D => contact L β A D ^ j) ≤
      ENNReal.ofReal (C * flowB L β ^ j) * (1 + eta1 L β) ^ (1 / 2 : ℝ) *
        (1 + volumeBiased L β (fun A => volumeMark L β A ^ (2 * j))) ^ (1 / 2 : ℝ)) :
    pair L β (fun A D => contact L β A D ^ j) ≤ ENNReal.ofReal (max C 0 * M ^ j * 2 * (1 + B)) := by
  have hsqrt (x : ℝ≥0∞) (hx : 1 ≤ x) : x ^ (1 / 2 : ℝ) ≤ x :=
    (ENNReal.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (ENNReal.rpow_one x)
  have hB₀ : 0 ≤ flowB L β := by
    unfold flowB
    exact div_nonneg (Real.sqrt_nonneg _) hG.le
  have hC : C * flowB L β ^ j ≤ max C 0 * M ^ j :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hB₀ hBM _) (pow_nonneg hB₀ _) (le_max_right _ _)
  have hη' : (1 + eta1 L β) ^ (1 / 2 : ℝ) ≤ 2 :=
    (hsqrt _ le_self_add).trans ((add_le_add_right hη (1 : ℝ≥0∞)).trans_eq (by norm_num))
  have hz' : (1 + volumeBiased L β (fun A => volumeMark L β A ^ (2 * j))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 + B) := by
    refine (hsqrt _ le_self_add).trans ?_
    rw [ENNReal.ofReal_add (by norm_num) hB, ENNReal.ofReal_one]
    exact add_le_add_right hz _
  refine h.trans ((mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) hη') hz').trans_eq ?_)
  have hM : 0 ≤ M := hB₀.trans hBM
  have hCM : 0 ≤ max C 0 * M ^ j := mul_nonneg (le_max_right _ _) (pow_nonneg hM _)
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul hCM,
    ← ENNReal.ofReal_mul (mul_nonneg hCM (by norm_num))]

private def Stopped (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (L : ℕ) (P : ℝ≥0 → Prop) : Prop :=
  ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → P β

private noncomputable def momentOrder (ε : ℝ) : ℕ := ⌈ε⁻¹⌉₊

private theorem le_mul_momentOrder {ε : ℝ} (hε : 0 < ε) : 1 ≤ ε * momentOrder ε := by
  exact (mul_inv_cancel₀ hε.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le)

set_option linter.unusedVariables false in
/-- The truncation exponent `a` is any positive real, and `N` is a natural moment order. The third
constant is uniform in `a`. Each constant is indexed only by its displayed orders or tolerance,
before the range threshold is chosen. -/
theorem pair_contact_interpolation_bounds_of_inputs
    (h_stopped_normalized_volume_moments :
      ∀
      (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_stopped_scale_window :
      ∀
      (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_pair_normalized_contact_moment :
      ∀ (j : ℕ) (hj : 1 ≤ j)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
            pair (fun A C => Y A C ^ j) ≤
              ENNReal.ofReal (C₁ * flowB L β ^ j) *
                (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (h_moment_generator :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ k : ℕ, 1 ≤ k →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧
        volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f B) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
      ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let d := flowLambda L β
          pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
            pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
            ∀ a : ℝ, 0 < a →
              pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)) := by
  obtain ⟨c, hc, _, _, _, _, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  have hbase : ∀ᶠ L in atTop, Stopped δ M c₀ K K' L (fun β =>
      1 ≤ L ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧ 0 < flowG L β ∧
      eta1 L β ≤ 1 ∧ flowB L β ≤ M ∧
      pair L β (contact L β) ≤ ENNReal.ofReal (6 * flowLambda L β)) := by
    filter_upwards [eventually_ge_atTop Lw, eventually_ge_atTop (1 : ℕ),
      eventually_ge_atTop ⌈c₀⁻¹⌉₊] with L hLw hL hLc
    intro T H β hβ hs ht
    have ⟨hd, hd₁⟩ := Auxiliary242.lambda_le_one hL hLc H hβ hs ht
    have hhalf : entryS0 L / 2 ≤ flowTime L β := by
      linarith [Auxiliary269.one_le_entryS0 hL]
    have ⟨_, _, _, hG, _, hloss, _⟩ := (hwindow L hLw T H).2.2 β hβ hhalf ht
    have ⟨_, hfinite, heq, hle, _⟩ := hloss
    have hGpos : 0 < flowG L β := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hG
    have hb := H.1.2.2.2 (β : ℝ) β.coe_nonneg (by simpa using hβ) hhalf ht
    have hη : eta1 L β ≤ 1 := by
      have hsum : eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ)
          ≤ ENNReal.ofReal (flowLambda L β) := by simpa using hb.2.2.2.1
      have hηd := (le_self_add.trans (le_self_add.trans hsum) :
        eta1 L β ≤ ENNReal.ofReal (flowLambda L β))
      exact hηd.trans (by simpa using ENNReal.ofReal_le_ofReal hd₁)
    refine ⟨hL, hd, hd₁, hGpos, hη, hb.2.2.2.2, ?_⟩
    exact (ENNReal.ofReal_toReal hfinite.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (heq ▸ hle))
  have hvolExists (n : ℕ) : ∃ B > (0 : ℝ), ∀ᶠ L in atTop,
      Stopped δ M c₀ K K' L (fun β =>
        volumeBiased L β (fun A => volumeMark L β A ^ n) ≤ ENNReal.ofReal B) := by
    obtain ⟨B, hB, Lv, hv⟩ :=
      h_stopped_normalized_volume_moments (n + 1) δ M c₀ K K' hc₀ hc₀₁
    refine ⟨B, hB, eventually_atTop.2 ⟨Lv, ?_⟩⟩
    intro L hL T H β hβ hs ht
    obtain ⟨_, hbound, heq⟩ := hv L hL T H β hβ hs ht (n + 1) (by omega) le_rfl
    rw [Auxiliary253.volumeBiased_Z_eq hβ n]
    have h := heq.trans_le (ENNReal.ofReal_le_ofReal hbound)
    simpa only [Nat.add_sub_cancel] using h
  choose BV hBV hvol using hvolExists
  have hpairVolExists (n : ℕ) : ∃ B > (0 : ℝ), ∀ᶠ L in atTop,
      Stopped δ M c₀ K K' L (fun β =>
        pair L β (fun A _ => volumeMark L β A ^ n) ≤ ENNReal.ofReal B ∧
        pair L β (fun _ D => volumeMark L β D ^ n) ≤ ENNReal.ofReal B) := by
    refine ⟨4 + BV (2 * n), add_pos (by norm_num) (hBV _), ?_⟩
    filter_upwards [hbase, hvol (2 * n)] with L hL hvolL
    intro T H β hβ hs ht
    obtain ⟨hL, _, _, hG, hη, _, _⟩ := hL T H β hβ hs ht
    obtain ⟨_, hmean, hA, hD, _, _⟩ := h_moment_generator L hL β hβ
    let f : Set Site → ℝ≥0∞ := fun A => volumeMark L β A ^ n
    let v := volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * f A)
    have hv : v ≤ ENNReal.ofReal (4 + BV (2 * n)) :=
      marginal_moment_bound hβ hG hη hmean n (hBV _).le (hvolL T H β hβ hs ht)
    have hshift (z : Site) (A : Set Site) : f ((· + z) '' A) = f A := by
      dsimp only [f, volumeMark]
      rw [(add_left_injective z).encard_image]
    exact ⟨(normalized_marginal hβ hG (fun A _ => f A) v (hA f)).trans_le hv,
      (normalized_marginal hβ hG (fun _ D => f D) v (hD f hshift)).trans_le hv⟩
  choose CZ hCZ hpairVol using hpairVolExists
  have hpairContactExists (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ᶠ L in atTop,
      Stopped δ M c₀ K K' L (fun β =>
        pair L β (fun A D => contact L β A D ^ n) ≤ ENNReal.ofReal C) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨C, Ly, hy⟩ := h_pair_normalized_contact_moment n hn δ M c₀ K K' hδ hc₀ hc₀₁
      have hBVn := (hBV (2 * n)).le
      refine ⟨max C 0 * max M 0 ^ n * 2 * (1 + BV (2 * n)), by positivity, ?_⟩
      filter_upwards [hbase, hvol (2 * n), eventually_ge_atTop Ly] with L hL hvolL hLy
      intro T H β hβ hs ht
      obtain ⟨_, _, _, hG, hη, hBM, _⟩ := hL T H β hβ hs ht
      have hyL := hy L hLy T H β hβ hs ht
      simp only [Nat.add_sub_cancel] at hyL
      exact contact_moment_bound hG hη hBVn (hBM.trans (le_max_left _ _)) n
        (hvolL T H β hβ hs ht) hyL
    · have hn₀ : n = 0 := by omega
      subst n
      refine ⟨CZ 0, (hCZ 0).le, ?_⟩
      filter_upwards [hpairVol 0] with L hv
      intro T H β hβ hs ht
      simpa only [pow_zero] using (hv T H β hβ hs ht).1
  choose CY hCY hpairContact using hpairContactExists
  let order (r : ℕ) (ε : ℝ) := r * (2 * (momentOrder ε + 1))
  refine ⟨fun j ε => 6 + CY 2 + CY (order (j - 1) ε),
    fun r ε => 6 + CY 2 + CZ (order r ε), fun j N => CY (2 * j) + CZ (2 * N) + CZ (2 * N), ?_⟩
  intro j r N hj ε hε
  apply eventually_atTop.1
  filter_upwards [hbase, hpairContact 2, hpairContact (order (j - 1) ε), hpairVol (order r ε),
    hpairContact (2 * j), hpairVol (2 * N)] with L hL hcontact₂ hcontactHigh hvolHigh hcontactTail hvolTail
  intro T H β hβ hs ht
  obtain ⟨_, hd, hd₁, _, _, _, hfirst⟩ := hL T H β hβ hs ht
  have hm := le_mul_momentOrder hε
  have hjpow (y : ℝ≥0∞) : y * y ^ (j - 1) = y ^ j := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  refine ⟨?_, ?_, ?_⟩
  · have high : pair L β (fun A D => (contact L β A D ^ (j - 1)) ^
        (2 * (momentOrder ε + 1))) ≤ ENNReal.ofReal (CY (order (j - 1) ε)) := by
      simpa only [order, pow_mul] using hcontactHigh T H β hβ hs ht
    have h := pair_cutoff_product hβ (contact L β) (fun A D => contact L β A D ^ (j - 1))
      hd hd₁ hε hm (hCY 2) (hCY (order (j - 1) ε)) hfirst (hcontact₂ T H β hβ hs ht) high
    simp only [hjpow] at h
    exact h
  · exact pair_cutoff_product hβ (contact L β) (fun A _ => volumeMark L β A ^ r)
      hd hd₁ hε hm (hCY 2) (hCZ _).le hfirst (hcontact₂ T H β hβ hs ht)
      (by simpa only [order, pow_mul] using (hvolHigh T H β hβ hs ht).1)
  · intro a _
    have ⟨hZ, hZ'⟩ := hvolTail T H β hβ hs ht
    exact pair_cutoff_tail hβ hd a j N (hCY _) (hCZ _).le (hcontactTail T H β hβ hs ht) hZ hZ'

end Z6

end
