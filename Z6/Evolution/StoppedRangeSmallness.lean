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
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Smallness of the range-dependent errors

The bounds on reciprocal coupling and growth combine with the exponential susceptibility on the
stopped history.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The entry time absorbs any fixed power of the range, and the exponential
in time absorbs the linear term in the reciprocal-coupling estimate. -/
private theorem rangeSmallness_exp_bound {L : ℕ} (hL : 1 ≤ L) {c p t d : ℝ}
    (hc : 0 < c) (hp : 0 < p) (ht : entryS0 L / 2 ≤ t) (hd : 0 < d)
    (hrecip : d⁻¹ ≤ c⁻¹ * (rangeCount L : ℝ) + 11 * t) :
    Real.exp (-t) ≤ (c⁻¹ * Real.exp (p / 2) + 11 * p) ^ p * d ^ p := by
  have hD : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hlog : 0 ≤ Real.log (rangeCount L) := Real.log_nonneg hD
  have hlog_sq : Real.log (rangeCount L) ^ 2 ≤ 2 * t := by
    rw [entryS0_eq] at ht
    nlinarith only [ht, hlog]
  have hlog_bound : Real.log (rangeCount L) ≤ p / 2 + t / p := by
    calc
      Real.log (rangeCount L) ≤ (p / 2 * p + t) / p := by
        apply (le_div_iff₀ hp).mpr
        nlinarith only [sq_nonneg (Real.log (rangeCount L) - p), hlog_sq]
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hp.ne']
  have hD_exp : (rangeCount L : ℝ) ≤ Real.exp (p / 2) * Real.exp (t / p) := by
    rw [← Real.exp_add, ← Real.exp_log (by linarith : (0 : ℝ) < rangeCount L)]
    exact Real.exp_le_exp.mpr hlog_bound
  have ht_exp : t ≤ p * Real.exp (t / p) := by
    rw [mul_comm, ← div_le_iff₀ hp]
    linarith only [Real.add_one_le_exp (t / p)]
  let B := c⁻¹ * Real.exp (p / 2) + 11 * p
  have hB : 0 < B := by dsimp [B]; positivity
  have hscaled : d⁻¹ ≤ B * Real.exp (t / p) := calc
    d⁻¹ ≤ c⁻¹ * (rangeCount L : ℝ) + 11 * t := hrecip
    _ ≤ c⁻¹ * (Real.exp (p / 2) * Real.exp (t / p)) +
        11 * (p * Real.exp (t / p)) :=
      add_le_add (mul_le_mul_of_nonneg_left hD_exp (inv_nonneg.mpr hc.le))
        (mul_le_mul_of_nonneg_left ht_exp (by norm_num))
    _ = B * Real.exp (t / p) := by dsimp [B]; ring
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hd.le) hscaled hp.le
  rw [Real.inv_rpow hd.le, Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ hp.ne'] at hpow
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd _
  rw [inv_eq_one_div, div_le_iff₀ hdp] at hpow
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  change 1 ≤ (B ^ p * d ^ p) * Real.exp t
  simpa only [mul_assoc, mul_comm (Real.exp t) (d ^ p)] using hpow

/-- The switching factor is bounded by two once the intensity is at least one half. -/
private theorem rangeSmallness_rate_bound {j b : ℝ} (hj : 0 < j) (hb : 1 / 2 ≤ b) :
    j / (Real.exp (b * j) - 1) ≤ 2 := by
  have hgap : b * j ≤ Real.exp (b * j) - 1 := by
    linarith only [Real.add_one_le_exp (b * j)]
  have hpos : 0 < b * j := mul_pos (by linarith only [hb]) hj
  apply (div_le_iff₀ (hpos.trans_le hgap)).mpr
  have hhalf := mul_le_mul_of_nonneg_right hb hj.le
  linarith only [hgap, hhalf]

-- The switching hypothesis is not used. The proof bounds nχ directly
-- using the explicit quotient in the conclusion.
set_option linter.unusedVariables false in
/-- The shared predicate gives the scale and intensity comparisons needed to derive that bound
directly there. -/
theorem stopped_range_smallness_of_inputs
    (h_stopped_growth_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)
    (h_stopped_reciprocal_coupling :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧
              lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ)
    (h_stopped_history_availability :
      ∀ (W : ℝ) (hW : 0 ≤ W)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ Ct > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
              flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt)) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β)
    (h_switching_lemma :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let j : ℝ := entryJ L
        let aβ : ℝ := j / (Real.exp (β * j) - 1)
        (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
          ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
            ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β ∧
              ENNReal.ofReal (j ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (aβ ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
        (∀ x : Fin 6 → ℤ,
          ∫⁻ ω in {ω | x ∈ cluster ω 0},
            (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
            (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
              ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
        ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
            chiReal L β = flowG L β * chiReal L β / aβ)
    (a : ℝ) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a := by
  obtain ⟨c, hc, Lg, hgrowth⟩ := h_stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lr, hrecip⟩ := h_stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, Lh, hhistory⟩ :=
    h_stopped_history_availability 0 le_rfl δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N, hN⟩ := exists_nat_ge c₀⁻¹
  let p : ℝ := a + 0.287
  let B : ℝ := c₀⁻¹ * Real.exp (p / 2) + 11 * p
  let cG : ℝ := min c (1 / 2)
  have hp : 0 < p := by dsimp [p]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hcG : 0 < cG := lt_min hc (by norm_num)
  refine ⟨3 * (B ^ p / cG), by positivity, max (max Lg Lr) (max Lh (max 1 N)), ?_⟩
  intro L hL T history β hβ hhalf hT
  dsimp only
  have hLg : Lg ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLr : Lr ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLrest : max Lh (max 1 N) ≤ L := (le_max_right _ _).trans hL
  have hLh : Lh ≤ L := (le_max_left _ _).trans hLrest
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLrest)
  have hLN : N ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLrest)
  have hND : N ≤ rangeCount L :=
    hLN.trans ((by omega : L ≤ 2 * L).trans (two_mul_le_rangeCount L))
  have hD : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hDpos : (0 : ℝ) < rangeCount L := zero_lt_one.trans_le hD
  have hDlarge : c₀⁻¹ ≤ (rangeCount L : ℝ) := hN.trans (by exact_mod_cast hND)
  have hJ : 0 < entryJ L := entryJ_pos hL₁
  have hβhalf := ((hhistory L hLh T history).2 β hβ hhalf hT).1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hd := flowLambda_pos hL₁ (by linarith only [hβhalf]) hβ'
  have hs0 : 0 ≤ entryS0 L := sq_nonneg (entryR L)
  have ht : 0 ≤ flowTime L β := (div_nonneg hs0 (by norm_num)).trans hhalf
  have hentry_recip {b : ℝ≥0} (hlow : c₀ * entryJ L ≤ flowLambda L b) :
      (flowLambda L b)⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) := by
    have h := (inv_le_inv₀ ((mul_pos hc₀ hJ).trans_le hlow) (mul_pos hc₀ hJ)).mpr hlow
    simpa only [entryJ, mul_inv, inv_inv] using h
  have hbnds : cG * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (flowLambda L β)⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * flowTime L β := by
    by_cases he : flowTime L β ≤ entryS0 L
    · have hentry := history.2 β hβ hhalf he
      have hd₁ : flowLambda L β ≤ 1 := hentry.2.2.1.trans (by
        rw [entryJ, ← div_eq_mul_inv]
        exact (div_le_one hDpos).mpr hDlarge)
      have hp₁ := Real.rpow_le_one hd.le hd₁ (by norm_num : 0 ≤ (0.287 : ℝ))
      exact ⟨(mul_le_of_le_one_right hcG.le hp₁).trans
          ((min_le_right _ _).trans hentry.1),
        (hentry_recip hentry.2.1).trans (le_add_of_nonneg_right (by positivity))⟩
    · have hs := (le_of_not_ge he : entryS0 L ≤ flowTime L β)
      obtain ⟨b₀, hb₀low, hb₀le, hb₀time⟩ := Auxiliary269.exists_entry_time hL₁ hβ hs
      have hb₀pos : 0 ≤ b₀ := by linarith only [hb₀low]
      let β₀ := b₀.toNNReal
      have hcast : (β₀ : ℝ) = b₀ := Real.coe_toNNReal b₀ hb₀pos
      have hb₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
        (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hcast.trans_le hb₀le))).trans_lt hβ
      have hstart : flowTime L β₀ = entryS0 L := by rwa [hcast]
      have hentry := history.2 β₀ hb₀ (hstart ▸ (by linarith only [hs0] :
        entryS0 L / 2 ≤ entryS0 L)) hstart.le
      have hg := (hgrowth L hLg T history β₀ hb₀ hstart β hβ hs hT).2.2
      have hr := (hrecip L hLr T history β₀ hb₀ hstart β hβ hs hT).2
      have hδ := history.1.2.1
      have hcoef : 21 / 2 + δ ≤ 11 := by linarith only [hδ]
      refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hg, ?_⟩
      calc
        (flowLambda L β)⁻¹ ≤ (flowLambda L β₀)⁻¹ +
            (21 / 2 + δ) * (flowTime L β - entryS0 L) := hr
        _ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * (flowTime L β - entryS0 L) :=
          add_le_add (hentry_recip hentry.2.1) (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hs))
        _ ≤ _ := by linarith only [hs0]
  have hG : 0 < flowG L β :=
    (mul_pos hcG (Real.rpow_pos_of_pos hd _)).trans_le hbnds.1
  have hexp : Real.exp (-flowTime L β) ≤ B ^ p * flowLambda L β ^ p :=
    rangeSmallness_exp_bound hL₁ hc₀ hp hhalf hd hbnds.2
  have hinv : (flowG L β * chiReal L β)⁻¹ ≤ B ^ p / cG * flowLambda L β ^ a := by
    rw [← exp_flowTime hβ', mul_inv, ← Real.exp_neg, mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ hG]
    calc
      Real.exp (-flowTime L β) ≤ B ^ p * flowLambda L β ^ p := hexp
      _ = (B ^ p / cG * flowLambda L β ^ a) *
          (cG * flowLambda L β ^ (0.287 : ℝ)) := by
        dsimp [p]
        rw [Real.rpow_add hd]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbnds.1 (by positivity)
  have hrate := rangeSmallness_rate_bound hJ hβhalf
  have hJ₁ : ((rangeCount L : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hD
  rw [inv_div, div_eq_mul_inv, show ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ =
    (rangeCount L : ℝ)⁻¹ * (flowG L β * chiReal L β)⁻¹ by rw [mul_assoc, mul_inv], ← add_mul]
  calc
    _ ≤ 3 * (flowG L β * chiReal L β)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith only [hrate, hJ₁])
        (inv_nonneg.mpr (mul_pos hG (chiReal_pos hβ')).le)
    _ ≤ 3 * (B ^ p / cG * flowLambda L β ^ a) :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = _ := by ring

end Z6

end
