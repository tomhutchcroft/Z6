module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Smeared
public import Z6.TwoPoint.Contact.Mixed
public import Z6.Proofs.RankOnePathDeficitLossIdentities

/-!
# The contact square at fixed parameters
Expanding the square: the actual square is the rank-two cycle, the mixed term and the smoothed
square are frequency integrals. Source: `tp:square`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

theorem contactMult_pos {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β)
    (hξ : 0 < corrLength L β) :
    0 < contactMult L β := by
  have := chi_pos hb; have := zeta_pos hb
  unfold contactMult; positivity

theorem contactMult_mul_lambda {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β) :
    contactMult L β * flowLambda L β = continuumC4 := by
  have h1 := chi_pos hb
  have h2 := zeta_pos hb
  have h3 := corrLength_sq L β
  have h4 : 0 < xiSqReal L β := by rw [← h3]; positivity
  have h5 : corrLength L β ^ 6 = xiSqReal L β ^ 3 := by rw [← h3]; ring
  rw [contactMult, flowLambda, flowV, flowS, h5]
  field_simp

/-- The rank-two cycle as a pair integral. -/
theorem rescaledContact_square {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β)
    (hG : 0 < flowG L β) :
    ∫⁻ p : FPair, ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
      rescaledContact L β p.1 p.2 ^ 2) ∂pairMeasure L β =
    ENNReal.ofReal (contactMult L β ^ 2 / corrLength L β ^ 6 *
      (continuumC4 * normalizedCycleSum L β 2 (markVector [0, 1]))) := by
  have hχ := chi_pos hb
  have hζ := zeta_pos hb
  obtain ⟨h1, h2, -⟩ := rank_one_path_deficit_loss_identities L β hb 0
  have h3 : lossP L β = ∫⁻ p : FPair, ((p.1 : Shape).encard : ℝ≥0∞) *
      ((p.2 : Shape).encard : ℝ≥0∞) * mergeRate L (p.1 : Shape) p.2 ^ 2 ∂pairMeasure L β :=
    pairMass_eq hb fun A B : Shape => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B ^ 2
  have h4 : ∀ p : FPair, ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
      rescaledContact L β p.1 p.2 ^ 2) = ENNReal.ofReal ((contactMult L β / (zetaReal L β *
        (flowG L β * chiReal L β)))^2) * (((p.1 : Shape).encard : ℝ≥0∞) *
      ((p.2 : Shape).encard : ℝ≥0∞) * mergeRate L (p.1 : Shape) p.2 ^ 2) := by
    intro p
    have hW : mergeRate L (p.1 : Shape) p.2 = ENNReal.ofReal (contact L p.1 p.2) :=
      (ENNReal.ofReal_toReal (mergeRate_ne_top L p.1 p.2)).symm
    have hc : 0 ≤ contact L (p.1 : Shape) p.2 := ENNReal.toReal_nonneg
    rw [hW, encard_coe, encard_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [normalizedVolume, normalizedVolume, encard_coe, encard_coe, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, rescaledContact]
    field_simp
  simp_rw [h4]
  rw [lintegral_const_mul _ Measurable.of_discrete, ← h3, ← ENNReal.ofReal_toReal h2.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [normalizedCycleSum_two_marks, ← h1, ← contactMult_mul_lambda hb hξ, cycleUnitU]
  have hl : flowLambda L β ≠ 0 := by
    intro h0
    have := contactMult_mul_lambda hb hξ
    rw [h0, mul_zero, continuumC4] at this
    have : (0:ℝ) < 9 / (2 * Real.pi ^ 3) := by positivity
    linarith
  rw [contactMult]
  field_simp

/-- The contact square at fixed parameters. -/
theorem square_fixed : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, 0 < β → Subcritical L β →
    0 < corrLength L β → 0 < flowG L β → ∀ d ∈ Ioc (0 : ℝ) 1, (corrLength L β)⁻¹ ≤ d →
    contactSqErr L β d ≤
      ENNReal.ofReal (continuumC4 * normalizedCycleSum L β 2 (markVector [0, 1]) +
      (∫ w, gw d w * ‖markedKernelHat L β (tor (corrLength L β) w)‖^2 ∂gm d +
        C * (corrLength L β)⁻¹ / d^13) -
      2 * (∫ w, form L β (tor (corrLength L β) w) ∂gm d).re) := by
  obtain ⟨C, hC, hsm⟩ := smeared
  refine ⟨C, hC, fun L hL β hβ0 hb hξ hG d hd hle => ?_⟩
  have hχ := chi_pos hb
  have hζ := zeta_pos hb
  have hM := contactMult_pos hb hξ
  set M := contactMult L β with hMdef
  set ξ := corrLength L β with hξdef
  have hMeq : M = chiReal L β * ξ^6 / zetaReal L β ^ 2 := rfl
  obtain ⟨hi1, -, hi3⟩ := mixed hL hb hζ hG hd.1
  set I := (∫ w, form L β (tor ξ w) ∂gm d).re
  have hI : ∫ p : FPair, Rw L p.1 p.2 * approxContact L β d p.1 p.2 ∂pairMeasure L β =
      flowG L β * chiReal L β ^ 2 * I := by
    have := congrArg Complex.re hi3
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  let a : FPair → ℝ := fun p => normalizedVolume L β p.1 * normalizedVolume L β p.2
  have ha : ∀ p, 0 ≤ a p := fun p => mul_nonneg (vol_nonneg hζ _) (vol_nonneg hζ _)
  have hact : ∀ p : FPair, 0 ≤ rescaledContact L β p.1 p.2 := by
    intro p
    have hc : 0 ≤ contact L (p.1 : Shape) p.2 := ENNReal.toReal_nonneg
    unfold rescaledContact; positivity
  have happ : ∀ p : FPair, 0 ≤ approxContact L β d p.1 p.2 :=
    fun p => approxContact_nonneg _ _ _ _ _
  -- the mixed term
  have hmix : ∫⁻ p : FPair, ENNReal.ofReal (2 * (a p * (rescaledContact L β p.1 p.2 *
      approxContact L β d p.1 p.2))) ∂pairMeasure L β = ENNReal.ofReal (M^2 / ξ^6 * (2 * I)) := by
    have e : ∀ p : FPair, 2 * (a p * (rescaledContact L β p.1 p.2 * approxContact L β d p.1 p.2)) =
        (2 * M / (zetaReal L β ^ 2 * (flowG L β * chiReal L β))) *
          (Rw L p.1 p.2 * approxContact L β d p.1 p.2) := by
      intro p
      simp only [a, rescaledContact, Rw, sizeR, normalizedVolume, ← hMdef]
      field_simp
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi1.const_mul _) (Eventually.of_forall fun p => by
      have := Rw_nonneg L (p.1 : Shape) p.2
      have := happ p
      positivity), integral_const_mul, hI]
    congr 1
    rw [hMeq]; field_simp
  have hsum : ∫⁻ p : FPair, ENNReal.ofReal (a p * (rescaledContact L β p.1 p.2 -
      approxContact L β d p.1 p.2)^2) ∂pairMeasure L β + ENNReal.ofReal (M^2 / ξ^6 * (2 * I)) ≤
      ENNReal.ofReal (M^2 / ξ^6 * (continuumC4 * normalizedCycleSum L β 2 (markVector [0, 1]))) +
      ENNReal.ofReal (M^2 / ξ^6 * (∫ w, gw d w * ‖markedKernelHat L β (tor ξ w)‖^2 ∂gm d +
        C * ξ⁻¹ / d^13)) := by
    rw [← hmix, ← rescaledContact_square hb hξ hG, ← lintegral_add_left Measurable.of_discrete]
    have h2 := hsm L β hb hξ d hd hle
    have h3 : chiReal L β ^ 2 * ξ ^ 6 / zetaReal L β ^ 4 = M^2 / ξ^6 := by
      rw [hMeq]; field_simp
    rw [← hξdef, h3] at h2
    refine le_trans (le_of_eq ?_) (add_le_add_right h2 _)
    rw [← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun p => ?_
    have := ha p; have := hact p; have := happ p
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [a]; ring
  have hq0 : 0 ≤ ∫ w, gw d w * ‖markedKernelHat L β (tor ξ w)‖^2 ∂gm d :=
    integral_nonneg fun w => mul_nonneg (gw_pos d w).le (sq_nonneg _)
  have he0 : 0 ≤ C * ξ⁻¹ / d^13 := by have := hd.1; positivity
  have hc0 : 0 ≤ continuumC4 * normalizedCycleSum L β 2 (markVector [0, 1]) := by
    rw [normalizedCycleSum_two_marks, cycleUnitU, continuumC4, flowLambda, flowS, continuumC4]
    have := xiSqReal_nonneg L β
    have : 0 ≤ (cycleSum L β 2 (markVector [0, 1])).toReal := ENNReal.toReal_nonneg
    positivity
  have hfac : 0 < M^2 / ξ^6 := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  have hX := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
  have hI0 : 0 ≤ I := by
    have h0 : 0 ≤ flowG L β * chiReal L β ^ 2 * I := by
      rw [← hI]; exact integral_nonneg fun p => mul_nonneg (Rw_nonneg _ _ _) (happ p)
    exact nonneg_of_mul_nonneg_right h0 (by positivity)
  rw [← ENNReal.ofReal_sub _ (by positivity)] at hX
  rw [contactSqErr, pairBracket_eq hb]
  refine (mul_le_mul_right hX _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← hMdef, ← hξdef]
  congr 1
  rw [← mul_add, ← mul_sub, ← mul_assoc, show ξ^6 / M^2 * (M^2 / ξ^6) = 1 by field_simp, one_mul]

end Z6.TwoPoint.Contact
end
