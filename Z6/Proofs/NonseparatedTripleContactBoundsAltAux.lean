module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Proofs.NonseparatedTripleContactBoundsAux
public import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Early pair moments for the non-separated triple contact count

Order-two and order-four pair moments from the first moment and a fixed high moment by a pointwise
cutoff interpolation, and the conversion of the normalized volume moments used by the
shortened-history contact moment.
-/

@[expose] public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2367

open Auxiliary1012

theorem cutoff_pow {d : ℝ} (hd : 0 < d) {a : ℝ} {w : ℝ≥0∞}
    (hw : ENNReal.ofReal (d ^ (-a)) ≤ w) (n : ℕ) :
    1 ≤ ENNReal.ofReal (d ^ (a * n)) * w ^ n := by
  have hinv : ENNReal.ofReal (d ^ a) * ENNReal.ofReal (d ^ (-a)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ← Real.rpow_add hd,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (d ^ a) ^ n = ENNReal.ofReal (d ^ (a * n)) := by
    rw [← ENNReal.rpow_natCast, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd _),
      ← Real.rpow_mul hd.le]
  rw [← hp, ← one_pow n, ← hinv, mul_pow]
  gcongr

theorem interp_pt {d γ : ℝ} (hd : 0 < d) (r q : ℕ) (hr : 1 ≤ r) (hrq : r ≤ q) (Y : ℝ≥0∞) :
    Y ^ r ≤ ENNReal.ofReal (d ^ (-γ)) ^ (r - 1) * Y +
      ENNReal.ofReal (d ^ (γ * ((q - r : ℕ) : ℝ))) * Y ^ q := by
  by_cases hY : Y ≤ ENNReal.ofReal (d ^ (-γ))
  · refine le_trans ?_ le_self_add
    calc Y ^ r = Y ^ (r - 1) * Y := by rw [← pow_succ, Nat.sub_add_cancel hr]
      _ ≤ _ := by gcongr
  · have h := cutoff_pow hd (not_le.mp hY).le (q - r)
    refine le_trans ?_ le_add_self
    calc Y ^ r ≤ (ENNReal.ofReal (d ^ (γ * ((q - r : ℕ) : ℝ))) * Y ^ (q - r)) * Y ^ r := by
          calc Y ^ r = 1 * Y ^ r := (one_mul _).symm
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal (d ^ (γ * ((q - r : ℕ) : ℝ))) * Y ^ q := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrq]

theorem pair_def (L : ℕ) (b : ℝ≥0) (n : ℕ) :
    pair L b n = Auxiliary83.contactIntegral L b (fun A C => (mergeRate L A C / normW L b) ^ n) /
      den L b := rfl

theorem pair_interp {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) {d γ : ℝ}
    (hd : 0 < d) (r q : ℕ) (hr : 1 ≤ r) (hrq : r ≤ q) :
    pair L b r ≤ ENNReal.ofReal (d ^ (-γ)) ^ (r - 1) * pair L b 1 +
      ENNReal.ofReal (d ^ (γ * ((q - r : ℕ) : ℝ))) * pair L b q := by
  simp only [pair_def]
  have hle := Auxiliary83.contactIntegral_mono hb
    (F := fun A C => (mergeRate L A C / normW L b) ^ r)
    (H := fun A C => ENNReal.ofReal (d ^ (-γ)) ^ (r - 1) * (mergeRate L A C / normW L b) ^ 1 +
      ENNReal.ofReal (d ^ (γ * ((q - r : ℕ) : ℝ))) * (mergeRate L A C / normW L b) ^ q)
    (ae_of_all _ fun ω B => by simpa only [pow_one] using interp_pt hd r q hr hrq _)
  rw [Auxiliary83.contactIntegral_add hb, Auxiliary83.contactIntegral_mul hb _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    Auxiliary83.contactIntegral_mul hb _ ENNReal.ofReal_ne_top] at hle
  calc _ ≤ _ := ENNReal.div_le_div_right hle _
    _ = _ := by rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]

theorem ofReal_rpow_nat {d : ℝ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    ENNReal.ofReal (d ^ a) ^ n = ENNReal.ofReal (d ^ (a * n)) := by
  rw [← ENNReal.rpow_natCast, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd _),
    ← Real.rpow_mul hd.le]

theorem pair_r {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) {d K : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hK : 0 ≤ K) (r : ℕ) (hr : 1 ≤ r) (hrq : r ≤ 1501)
    (h2 : e₁ ≤ 1 - (1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ))
    (h3 : e₁ ≤ (1 / 1500 : ℝ) * ((1501 - r : ℕ) : ℝ))
    (h1 : pair L b 1 ≤ ENNReal.ofReal (12 * d))
    (hq : pair L b 1501 ≤ ENNReal.ofReal K) :
    pair L b r ≤ ENNReal.ofReal ((12 + K) * d ^ e₁) := by
  refine (pair_interp hb (γ := 1 / 1500) hd r 1501 hr hrq).trans ?_
  rw [ofReal_rpow_nat hd]
  have hA : ENNReal.ofReal (d ^ (-(1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ))) * pair L b 1 ≤
      ENNReal.ofReal (12 * d ^ e₁) := by
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : d ^ (-(1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ)) * (12 * d) =
        12 * d ^ (1 - (1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      rw [show 1 - (1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ) =
        -(1 / 1500 : ℝ) * ((r - 1 : ℕ) : ℝ) + 1 by ring, Real.rpow_add hd, Real.rpow_one]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 h2) (by norm_num)
  have hB : ENNReal.ofReal (d ^ ((1 / 1500 : ℝ) * ((1501 - r : ℕ) : ℝ))) * pair L b 1501 ≤
      ENNReal.ofReal (K * d ^ e₁) := by
    refine (mul_le_mul_right hq _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), mul_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 h3) hK
  refine (add_le_add hA hB).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem volumeBiased_pow_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k) {K : ℝ}
    (h : (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1)) ≤ K) :
    volumeBiased L b (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (k - 1)) ≤
      ENNReal.ofReal K := by
  have hζ := Auxiliary214.zetaReal_pos' hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ' : (ENNReal.ofReal (zetaReal L b)) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hpt : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) *
      (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (k - 1) =
      ((cluster ω 0).encard : ℝ≥0∞) ^ k * ((ENNReal.ofReal (zetaReal L b)) ^ (k - 1))⁻¹ := by
    intro ω
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hk]
  have hV : volumeBiased L b (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^
      (k - 1)) = volumeMoment L b k * ((ENNReal.ofReal (zetaReal L b)) ^ (k - 1))⁻¹ /
        susceptibility L b := by
    unfold volumeBiased
    simp_rw [hpt]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hζ')]
    rfl
  rw [hV, ← Auxiliary214.ofReal_chiReal hb, ← ENNReal.ofReal_toReal (volumeMoment_lt_top hb k).ne,
    ← ENNReal.ofReal_pow hζ.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hζ _),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_div_of_pos hχ]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
  field_simp

theorem tendsto_entryS0 : Tendsto (fun L : ℕ => entryS0 L) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_log_rangeCount
  filter_upwards [tendsto_log_rangeCount.eventually_ge_atTop 0] with L hL
  rw [entryS0_eq]
  nlinarith only [sq_nonneg (Real.log (rangeCount L))]

/-- The cutoff scale `min (j₀/2) (1/(1+s₀))`. -/
noncomputable def jh (j₀ : ℝ) (L : ℕ) : ℝ := min (j₀ / 2) (1 / (1 + entryS0 L))

theorem eventually_margin {K₁ j₀ : ℝ} (hK : 0 < K₁) (hj : 0 < j₀) :
    ∀ᶠ L : ℕ in atTop, 0 < jh j₀ L ∧ jh j₀ L < j₀ ∧ 1 + entryS0 L ≤ (jh j₀ L) ^ (-1 : ℝ) ∧
      K₁ * Real.log (1 / jh j₀ L) ≤ entryS0 L / 4 := by
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_atTop_add_const_left atTop 1 tendsto_entryS0)).def
      (show 0 < 1 / (16 * K₁) by positivity)
  filter_upwards [hlog, tendsto_entryS0.eventually_ge_atTop 1,
    tendsto_entryS0.eventually_ge_atTop (8 * K₁ * Real.log (1 + 2 / j₀) + 1)] with L h1 h2 h3
  have hs : 0 < 1 + entryS0 L := by linarith
  have hjp : 0 < jh j₀ L := lt_min (by positivity) (by positivity)
  refine ⟨hjp, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · rw [Real.rpow_neg_one]
    have : jh j₀ L ≤ 1 / (1 + entryS0 L) := min_le_right _ _
    rw [le_inv_comm₀ hs hjp]
    simpa using this
  · have hinv : 1 / jh j₀ L ≤ 2 / j₀ + (1 + entryS0 L) := by
      have : jh j₀ L = min (j₀ / 2) (1 / (1 + entryS0 L)) := rfl
      rcases min_choice (j₀ / 2) (1 / (1 + entryS0 L)) with h | h
      · rw [this, h]
        have : 0 ≤ 1 + entryS0 L := hs.le
        rw [one_div_div]
        linarith
      · rw [this, h, one_div_one_div]
        have : 0 ≤ 2 / j₀ := by positivity
        linarith
    have hl : Real.log (1 / jh j₀ L) ≤ Real.log (1 + 2 / j₀) + Real.log (1 + entryS0 L) := by
      rw [← Real.log_mul (by positivity) hs.ne']
      refine Real.log_le_log (by positivity) (hinv.trans ?_)
      have : 0 ≤ 2 / j₀ * entryS0 L := by positivity
      nlinarith only [this]
    have h1' : Real.log (1 + entryS0 L) ≤ 1 / (16 * K₁) * (1 + entryS0 L) := by
      simp only [Function.comp, id] at h1
      rw [Real.norm_of_nonneg (by linarith [Real.log_nonneg (show 1 ≤ 1 + entryS0 L by linarith)]),
        Real.norm_of_nonneg hs.le] at h1
      exact h1
    have hc := Real.log_nonneg (show 1 ≤ 1 + 2 / j₀ by
      have : 0 ≤ 2 / j₀ := by positivity
      linarith)
    calc K₁ * Real.log (1 / jh j₀ L)
        ≤ K₁ * (Real.log (1 + 2 / j₀) + 1 / (16 * K₁) * (1 + entryS0 L)) :=
          mul_le_mul_of_nonneg_left (hl.trans (add_le_add_right h1' _)) hK.le
      _ = K₁ * Real.log (1 + 2 / j₀) + (1 + entryS0 L) / 16 := by field_simp
      _ ≤ entryS0 L / 4 := by
          have : K₁ * Real.log (1 + 2 / j₀) ≤ entryS0 L / 8 := by nlinarith only [h3, hK]
          linarith

theorem q_bound {P η z : ℝ≥0∞} {X X' e f : ℝ}
    (hP : P ≤ ENNReal.ofReal X * (1 + η) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ))
    (hX : X ≤ X') (hX' : 0 ≤ X') (hη : η ≤ ENNReal.ofReal e) (hz : z ≤ ENNReal.ofReal f)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    P ≤ ENNReal.ofReal (X' * (1 + e) ^ (1 / 2 : ℝ) * (1 + f) ^ (1 / 2 : ℝ)) := by
  refine hP.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hX',
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_add zero_le_one he, ENNReal.ofReal_add zero_le_one hf, ENNReal.ofReal_one]
  have h1 : (1 + η) ^ (1 / 2 : ℝ) ≤ (1 + ENNReal.ofReal e) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (add_le_add_right hη 1) (by norm_num)
  have h2 : (1 + z) ^ (1 / 2 : ℝ) ≤ (1 + ENNReal.ofReal f) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (add_le_add_right hz 1) (by norm_num)
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hX) h1) h2

end Z6.Auxiliary2367
