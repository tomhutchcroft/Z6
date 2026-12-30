module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Z6.External.HausdorffYoung
public import Z6.Proofs.EntryLargeContactHilbertSchmidtFromCoarseHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Assembly.MarkResidualAndKernelIdentities

/-! ana:large-contact-hs -/

@[expose] public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary2476

/-- Bessel's inequality for the high-frequency part, with the pointwise cap on the low part. -/
theorem bessel_out {W : (Fin 6 → ℤ) → ℝ} (hW0 : ∀ x, 0 ≤ W x) (hWs : Summable W)
    {S : Set (UnitAddTorus (Fin 6))} (hS : MeasurableSet S) {t : ℝ} (ht : 0 < t)
    (hcap : ∀ x, (if t < W x then W x else 0) ≤
      4 * ‖(W x : ℂ) - ∫ θ in S, (∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ)‖ ^ 2 / t) :
    ∑' x, ENNReal.ofReal (if t < W x then W x else 0) ≤
      ENNReal.ofReal (4 / t) * ∫⁻ θ in Sᶜ, ‖∑' z, (W z : ℂ) * mFourier z θ‖ₑ ^ 2 := by
  classical
  set c : (Fin 6 → ℤ) → ℂ := fun x => (W x : ℂ) with hc
  have hcs : Summable fun x => ‖c x‖ := Auxiliary214.summable_norm_ofReal hWs hW0
  set F : UnitAddTorus (Fin 6) → ℂ := fun θ => ∑' z, (W z : ℂ) * mFourier z θ with hF
  have hFc : Continuous F := by
    have := Auxiliary214.continuous_hat c hcs
    simpa [F, c, smul_eq_mul] using this
  have hFint : Integrable F :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoef : ∀ x, mFourierCoeff (Sᶜ.indicator F) x =
      (W x : ℂ) - ∫ θ in S, F θ * conj (mFourier x θ) := by
    intro x
    have h1 : mFourierCoeff F x = (W x : ℂ) := by
      have := Auxiliary214.mFourierCoeff_hat c hcs x
      simpa [F, c, smul_eq_mul] using this
    have hmc : ∀ f : UnitAddTorus (Fin 6) → ℂ,
        mFourierCoeff f x = ∫ θ, mFourier (-x) θ • f θ := by
      intro f
      unfold mFourierCoeff
      change ∫ t : UnitAddTorus (Fin 6), mFourier (-x) t • f t
        ∂(Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) = _
      rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    have hint : Integrable (fun θ => mFourier (-x) θ • F θ) := by
      have hc2 : Continuous fun θ => mFourier (-x) θ • F θ :=
        (mFourier (-x)).continuous.smul hFc
      exact hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e1 : (∫ θ in S, F θ * conj (mFourier x θ)) = ∫ θ in S, mFourier (-x) θ • F θ := by
      refine setIntegral_congr_fun hS (fun θ _ => ?_)
      simp [mFourier_neg, mul_comm]
    have e2 : mFourierCoeff (Sᶜ.indicator F) x = ∫ θ in Sᶜ, mFourier (-x) θ • F θ := by
      rw [hmc, ← integral_indicator hS.compl]
      congr 1
      funext θ
      by_cases h : θ ∈ Sᶜ <;> simp [h]
    have hsplit : (∫ θ in S, mFourier (-x) θ • F θ) + ∫ θ in Sᶜ, mFourier (-x) θ • F θ =
        ∫ θ, mFourier (-x) θ • F θ := integral_add_compl hS hint
    rw [e2, e1, ← h1, hmc]
    linear_combination hsplit
  have hg : MeasureTheory.AEStronglyMeasurable (Sᶜ.indicator F) volume :=
    hFc.aestronglyMeasurable.indicator hS.compl
  have hB : ∑' x, ‖mFourierCoeff (Sᶜ.indicator F) x‖ₑ ^ 2 ≤ ∫⁻ θ, ‖Sᶜ.indicator F θ‖ₑ ^ 2 := by
    have := Auxiliary214.holder_two
    have h := UnitAddTorus.eLpNorm_mFourierCoeff_le_tsum (d := Fin 6) hg (p := 2) (q := 2)
      le_rfl ENNReal.ofNat_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 h
  have hI : ∫⁻ θ, ‖Sᶜ.indicator F θ‖ₑ ^ 2 = ∫⁻ θ in Sᶜ, ‖F θ‖ₑ ^ 2 := by
    rw [← lintegral_indicator hS.compl]
    congr 1
    funext θ
    by_cases h : θ ∈ Sᶜ <;> simp [h]
  calc ∑' x, ENNReal.ofReal (if t < W x then W x else 0)
      ≤ ∑' x, ENNReal.ofReal (4 / t) * ‖mFourierCoeff (Sᶜ.indicator F) x‖ₑ ^ 2 := by
        refine tsum_le_tsum fun x => ?_
        rw [hcoef x]
        refine (ENNReal.ofReal_le_ofReal (hcap x)).trans_eq ?_
        rw [show 4 * ‖(W x : ℂ) - ∫ θ in S, F θ * conj (mFourier x θ)‖ ^ 2 / t =
          4 / t * ‖(W x : ℂ) - ∫ θ in S, F θ * conj (mFourier x θ)‖ ^ 2 by ring,
          ENNReal.ofReal_mul (by positivity), Auxiliary214.ofReal_norm_sq]
    _ = ENNReal.ofReal (4 / t) * ∑' x, ‖mFourierCoeff (Sᶜ.indicator F) x‖ₑ ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (4 / t) * ∫⁻ θ in Sᶜ, ‖F θ‖ₑ ^ 2 := by
        rw [← hI]
        gcongr

noncomputable def Hf (L : ℕ) (t G : ℝ) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (∑' x : Fin 6 → ℤ,
    let W := mergeRate L A ((· + x) '' B)
    if ENNReal.ofReal t < W then W else 0) /
    (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))

/-- Pointwise bound on the square of the kernel through the high-frequency part only. -/
theorem Hf_sq_out {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {t G : ℝ} (ht : 0 < t) (hG : 0 < G)
    (hζ : 0 < zetaReal L β) (A B : Finset (Fin 6 → ℤ)) (W : (Fin 6 → ℤ) → ℝ)
    (hW : ∀ y, W y = ∑ a ∈ A, ∑ b ∈ B, interaction L (b + y - a))
    {S : Set (UnitAddTorus (Fin 6))} (hS : MeasurableSet S)
    (hcap : ∀ x, (if t < W x then W x else 0) ≤
      4 * ‖(W x : ℂ) - ∫ θ in S, (∑' z, (W z : ℂ) * mFourier z θ) * conj (mFourier x θ)‖ ^ 2 / t) :
    Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2 ≤
      ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2)) *
        ∫⁻ θ in Sᶜ, Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ := by
  have hw0 : ∀ x, 0 ≤ W x := fun x => by
    rw [hW]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  have hWs : Summable W := (Auxiliary269.summable_W L A B).congr fun x => (hW x).symm
  have hb := bessel_out hw0 hWs hS ht hcap
  set num := (∑' x : Fin 6 → ℤ,
        let W' := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W' then W' else 0) with hnum
  have h1 : ∀ x : Fin 6 → ℤ,
      (let W' := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W' then W' else 0) =
        ENNReal.ofReal (if t < W x then W x else 0) := by
    intro x
    simp only []
    rw [Auxiliary589.mergeRate_eq_ofReal, ← hW x]
    by_cases h : t < W x
    · have h' : ENNReal.ofReal t < ENNReal.ofReal (W x) :=
        ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h, by linarith⟩
      simp [h, h']
    · have h' : ¬ ENNReal.ofReal t < ENNReal.ofReal (W x) := fun h'' =>
        h (ENNReal.ofReal_lt_ofReal_iff'.1 h'').1
      simp [h, h']
  have hnum_eq : num = ∑' x, ENNReal.ofReal (if t < W x then W x else 0) := tsum_congr h1
  have hF : ∀ θ : UnitAddTorus (Fin 6), ∑' z, (W z : ℂ) * mFourier z θ =
      ∑' x, ((∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) : ℝ) : ℂ) • mFourier x θ := by
    intro θ
    simp_rw [hW, smul_eq_mul]
  have hn : num ≤ ENNReal.ofReal (4 / t) *
      ∫⁻ θ in Sᶜ, ‖∑ a ∈ A, mFourier a θ‖ₑ ^ 2 * ‖∑ b ∈ B, mFourier b θ‖ₑ ^ 2 := by
    rw [hnum_eq]
    refine hb.trans ?_
    gcongr with θ
    rw [hF θ, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (norm_nonneg _) (Auxiliary589.norm_hat_W_le hL A B θ) 2
  change (num / (ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞))) ^ 2 ≤ _
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨hA, hB⟩ := hAB
    have hcA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hcB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hD : ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) = ENNReal.ofReal (G * A.card * B.card) := by
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [hD]
    set I := ∫⁻ θ in Sᶜ, Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ
      with hI
    have hcrude : num ≤ ENNReal.ofReal (A.card * B.card) := by
      have hle : ∀ x : Fin 6 → ℤ,
          (let W' := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
            if ENNReal.ofReal t < W' then W' else 0) ≤
            ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) := by
        intro x
        simp only []
        rw [Auxiliary589.mergeRate_eq_ofReal]
        split_ifs
        · exact le_rfl
        · positivity
      calc num ≤ ∑' x : Fin 6 → ℤ,
            ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
            tsum_le_tsum hle
        _ = ENNReal.ofReal (∑' x : Fin 6 → ℤ, ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun x => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)
              (Auxiliary269.summable_W L A B)).symm
        _ = _ := by rw [Auxiliary269.tsum_W hL A B]
    have h1' : num / ENNReal.ofReal (G * A.card * B.card) ≤ ENNReal.ofReal (1 / G) := by
      refine ENNReal.div_le_of_le_mul (hcrude.trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have h2 : num / ENNReal.ofReal (G * A.card * B.card) ≤
        ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G)) * I := by
      refine ENNReal.div_le_of_le_mul (hn.trans_eq ?_)
      have he : ∀ θ, ‖∑ a ∈ A, mFourier a θ‖ₑ ^ 2 * ‖∑ b ∈ B, mFourier b θ‖ₑ ^ 2 =
          ENNReal.ofReal (zetaReal L β ^ 2 * A.card * B.card) *
            (Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) := by
        intro θ
        rw [Auxiliary589.enorm_sum_sq_eq hζ A hA, Auxiliary589.enorm_sum_sq_eq hζ B hB]
        rw [show ENNReal.ofReal (zetaReal L β ^ 2 * A.card * B.card) =
          ENNReal.ofReal (zetaReal L β * A.card) * ENNReal.ofReal (zetaReal L β * B.card) by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf]
        ring
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hI, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        mul_right_comm (ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G))) I,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    calc (num / ENNReal.ofReal (G * A.card * B.card)) ^ 2
        = (num / ENNReal.ofReal (G * A.card * B.card)) *
            (num / ENNReal.ofReal (G * A.card * B.card)) := sq _
      _ ≤ ENNReal.ofReal (1 / G) * (ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G)) * I) :=
          mul_le_mul' h1' h2
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  · have hz : num = 0 := by
      refine le_antisymm (hn.trans_eq ?_) (by positivity)
      rcases not_and_or.mp hAB with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    rw [hz, ENNReal.zero_div]
    simp

/-- The crude bound `H ≤ 1 / G`: the full translation sum of contacts is `|A| |B|`. -/
theorem Hf_le_inv {L : ℕ} (hL : 1 ≤ L) {t G : ℝ} (hG : 0 < G) (A B : Finset (Fin 6 → ℤ)) :
    Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ≤ ENNReal.ofReal (1 / G) := by
  set num := (∑' x : Fin 6 → ℤ,
        let W' := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W' then W' else 0) with hnum
  have hcrude : num ≤ ENNReal.ofReal (A.card * B.card) := by
    have hle : ∀ x : Fin 6 → ℤ,
        (let W' := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
          if ENNReal.ofReal t < W' then W' else 0) ≤
          ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) := by
      intro x
      simp only []
      rw [Auxiliary589.mergeRate_eq_ofReal]
      split_ifs
      · exact le_rfl
      · positivity
    calc num ≤ ∑' x : Fin 6 → ℤ,
          ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
          tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' x : Fin 6 → ℤ, ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun x => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)
            (Auxiliary269.summable_W L A B)).symm
      _ = _ := by rw [Auxiliary269.tsum_W hL A B]
  change num / (ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ≤ _
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨hA, hB⟩ := hAB
    have hcA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hcB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hD : ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) = ENNReal.ofReal (G * A.card * B.card) := by
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [hD]
    refine ENNReal.div_le_of_le_mul (hcrude.trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · have hz : num = 0 := by
      refine le_antisymm (hcrude.trans_eq ?_) (by positivity)
      rcases not_and_or.mp hAB with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    rw [hz, ENNReal.zero_div]
    exact zero_le

/-- The nested volume-biased average of `H²`, split into the good pairs and the exceptional ones. -/
theorem vb_vb_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {t G : ℝ} (hG : 0 < G) {S : Set (UnitAddTorus (Fin 6))} (P : Set (Fin 6 → ℤ) → Prop)
    (bad : Set (Fin 6 → ℤ) → ℝ≥0∞) (hbad : ∀ A, ¬ P A → 1 ≤ bad A)
    (K : ℝ≥0∞)
    (hpt : ∀ A B : Finset (Fin 6 → ℤ), P (A : Set (Fin 6 → ℤ)) → P (B : Set (Fin 6 → ℤ)) →
      Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2 ≤
        K * ∫⁻ θ in Sᶜ, Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) :
    volumeBiased L β (fun A => volumeBiased L β (fun B => Hf L t G A B ^ 2)) ≤
      K * (∫⁻ θ in Sᶜ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2) +
      ENNReal.ofReal (1 / G) ^ 2 *
        (volumeBiased L β bad * volumeBiased L β (fun _ => 1) +
          volumeBiased L β (fun _ => 1) * volumeBiased L β bad) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / G) ^ 2 with hc
  set I : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A B =>
    ∫⁻ θ in Sᶜ, Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ
    with hI
  have hpt' : ∀ A B : Finset (Fin 6 → ℤ),
      Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2 ≤
        K * I A B + c * (bad (A : Set (Fin 6 → ℤ)) + bad (B : Set (Fin 6 → ℤ))) := by
    intro A B
    by_cases hA : P (A : Set (Fin 6 → ℤ))
    · by_cases hB : P (B : Set (Fin 6 → ℤ))
      · exact (hpt A B hA hB).trans le_self_add
      · refine le_trans ?_ le_add_self
        refine (pow_le_pow_left' (Hf_le_inv hL hG A B) 2).trans ?_
        calc ENNReal.ofReal (1 / G) ^ 2 = c * 1 := by rw [hc, mul_one]
          _ ≤ _ := by
            gcongr
            exact (hbad _ hB).trans le_add_self
    · refine le_trans ?_ le_add_self
      refine (pow_le_pow_left' (Hf_le_inv hL hG A B) 2).trans ?_
      calc ENNReal.ofReal (1 / G) ^ 2 = c * 1 := by rw [hc, mul_one]
        _ ≤ _ := by
          gcongr
          exact (hbad _ hA).trans le_self_add
  have hm : ∀ A : Finset (Fin 6 → ℤ),
      Measurable fun θ => Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ :=
    fun A => (Auxiliary589.measurable_mk L β A).const_mul _
  have hQ : ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
      Auxiliary214.wt L β A * Auxiliary214.wt L β B * I A B =
      ∫⁻ θ in Sᶜ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 := by
    have e1 : ∀ θ, (∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ) *
        (∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) =
        ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
          (Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ) *
            (Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) := by
      intro θ
      rw [← ENNReal.tsum_mul_right]
      congr 1
      funext A
      rw [← ENNReal.tsum_mul_left]
    have h3 : ∫⁻ θ in Sᶜ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 =
        ∫⁻ θ in Sᶜ, (∑' A : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ) *
          (∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) := by
      refine lintegral_congr fun θ => ?_
      rw [← Auxiliary214.volumeBiased_eq_tsum hβ (fun A => Auxiliary589.mk L β A θ),
        Auxiliary589.volumeBiased_mk_eq hL hβ θ, sq]
    rw [h3]
    simp_rw [e1]
    rw [lintegral_tsum (f := fun A θ => ∑' B : Finset (Fin 6 → ℤ),
      Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ *
        (Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ)) fun A =>
      (Measurable.tsum fun B => (hm A).mul (hm B)).aemeasurable]
    congr 1
    funext A
    rw [lintegral_tsum (f := fun B θ => Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ *
      (Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ)) fun B =>
      ((hm A).mul (hm B)).aemeasurable]
    congr 1
    funext B
    have e2 : ∀ θ, (Auxiliary214.wt L β A * Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ) *
        (Auxiliary214.wt L β B * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) =
        (Auxiliary214.wt L β A * Auxiliary214.wt L β B) *
          (Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ) :=
      fun θ => by ring
    simp_rw [e2]
    exact (lintegral_const_mul _ ((Auxiliary589.measurable_mk L β A).mul (Auxiliary589.measurable_mk L β B))).symm
  simp only [Auxiliary214.volumeBiased_eq_tsum hβ]
  calc ∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * ∑' B : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β B * Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2
      ≤ ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
          (K * (Auxiliary214.wt L β A * Auxiliary214.wt L β B * I A B) +
            c * (Auxiliary214.wt L β A * bad (A : Set (Fin 6 → ℤ))) * Auxiliary214.wt L β B +
            c * (Auxiliary214.wt L β A * (Auxiliary214.wt L β B * bad (B : Set (Fin 6 → ℤ))))) := by
        refine tsum_le_tsum fun A => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun B => ?_
        calc Auxiliary214.wt L β A * (Auxiliary214.wt L β B *
              Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2)
            ≤ Auxiliary214.wt L β A * (Auxiliary214.wt L β B *
              (K * I A B + c * (bad (A : Set (Fin 6 → ℤ)) + bad (B : Set (Fin 6 → ℤ))))) := by
              gcongr
              exact hpt' A B
          _ = _ := by ring
    _ = K * (∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β A * Auxiliary214.wt L β B * I A B) +
        c * ((∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * bad (A : Set (Fin 6 → ℤ))) *
          ∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B) +
        c * ((∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A) *
          ∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B * bad (B : Set (Fin 6 → ℤ))) := by
        simp only [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring
    _ = _ := by
        rw [hQ]
        simp only [mul_one]
        ring

/-- The `ν`-mass of a ball in the frequency variable. -/
theorem nu_ball_le {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) {s : ℝ} (hs : 0 ≤ s) :
    nuMeasure L β {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ s} ≤
      ENNReal.ofReal ((s / Real.pi) ^ 6) := by
  calc nuMeasure L β {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ s}
      = ENNReal.ofReal (corrLength L β ^ 6) *
          volume {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ s} := by
        rw [nuMeasure, smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (corrLength L β ^ 6) *
          ENNReal.ofReal ((s / (Real.pi * corrLength L β)) ^ 6) := by
        gcongr
        rw [← ENNReal.ofReal_toReal (measure_ne_top volume _)]
        exact ENNReal.ofReal_le_ofReal (Auxiliary269.ball_volume_le hξ hs)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow, div_pow, mul_pow]
        field_simp

/-- A dyadic decomposition of the far frequencies: the weight `(1 + |k| ξ)^(-39/5)` integrates,
beyond the radius `R`, to at most a constant times `R^(-9/5)` against `ν`. -/
theorem shell_bound {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) {R : ℝ} (hR : 0 < R) :
    ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-(39 / 5) : ℝ))
        ∂nuMeasure L β ≤
      ENNReal.ofReal ((2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹) *
        R ^ (-(9 / 5) : ℝ)) := by
  set q1 : ℝ := (2 : ℝ) ^ (-(39 / 5) : ℝ) with hq1
  set q2 : ℝ := (2 : ℝ) ^ (-(9 / 5) : ℝ) with hq2
  have hq1p : 0 < q1 := Real.rpow_pos_of_pos (by norm_num) _
  have hq2p : 0 < q2 := Real.rpow_pos_of_pos (by norm_num) _
  have hq2l : q2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrc : Continuous fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm
    fun_prop
  have hmeas : ∀ s : ℝ, MeasurableSet {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L β ≤ s} := fun s =>
    (isClosed_le hrc continuous_const).measurableSet
  have hq : q1 * 2 ^ 6 = q2 := by
    rw [hq1, hq2, show (2 : ℝ) ^ 6 = (2 : ℝ) ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_add (by norm_num)]
    norm_num
  have hR6 : R ^ (-(39 / 5) : ℝ) * R ^ 6 = R ^ (-(9 / 5) : ℝ) := by
    rw [show R ^ 6 = R ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_add hR]
    norm_num
  have hpow : ∀ n : ℕ, ((2 : ℝ) ^ n) ^ (-(39 / 5) : ℝ) = q1 ^ n := by
    intro n
    rw [hq1, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(39 / 5) : ℝ)) n, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hpoint : ∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β →
      ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-(39 / 5) : ℝ)) ≤
        ∑' k : ℕ, ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          Set.indicator {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} 1 θ := by
    intro θ hθ
    set r := torusFreqNorm θ * corrLength L β with hr
    have hx : 1 ≤ r / R := by rw [le_div_iff₀ hR]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (one_lt_two : (1 : ℝ) < 2)
    have h1 : R * 2 ^ n ≤ r := by
      rw [le_div_iff₀ hR] at hn1
      linarith
    have h2 : r ≤ R * 2 ^ (n + 1) := by
      rw [div_lt_iff₀ hR] at hn2
      linarith
    have hr0 : 0 < r := hR.trans hθ
    have h3 : (1 + r) ^ (-(39 / 5) : ℝ) ≤ R ^ (-(39 / 5) : ℝ) * q1 ^ n := by
      calc (1 + r) ^ (-(39 / 5) : ℝ) ≤ r ^ (-(39 / 5) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
        _ ≤ (R * 2 ^ n) ^ (-(39 / 5) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        _ = R ^ (-(39 / 5) : ℝ) * q1 ^ n := by
            rw [Real.mul_rpow hR.le (by positivity), hpow]
    refine le_trans ?_ (le_tsum _ n)
    have hind : Set.indicator {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (n + 1)} (1 : UnitAddTorus (Fin 6) → ℝ≥0∞) θ
        = 1 := by
      rw [Set.indicator_of_mem]
      · rfl
      · exact h2
    rw [hind, mul_one]
    exact ENNReal.ofReal_le_ofReal h3
  have hterm : ∀ k : ℕ, ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
      ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
        Set.indicator {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} 1 θ ∂nuMeasure L β ≤
      ENNReal.ofReal ((2 ^ 6 / Real.pi ^ 6 * R ^ (-(9 / 5) : ℝ)) * q2 ^ k) := by
    intro k
    calc _ ≤ ∫⁻ θ, ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          Set.indicator {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} 1 θ ∂nuMeasure L β :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          nuMeasure L β {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} := by
          rw [lintegral_const_mul _ (measurable_one.indicator (hmeas _)),
            lintegral_indicator_one (hmeas _)]
      _ ≤ ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          ENNReal.ofReal ((R * 2 ^ (k + 1) / Real.pi) ^ 6) := by
          gcongr
          exact nu_ball_le hξ (by positivity)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← hq, ← hR6]
          field_simp
          ring_nf
          rw [pow_mul']
          norm_num
  have hsum : Summable fun k : ℕ => (2 ^ 6 / Real.pi ^ 6 * R ^ (-(9 / 5) : ℝ)) * q2 ^ k :=
    (summable_geometric_of_lt_one hq2p.le hq2l).mul_left _
  calc _ ≤ ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
        ∑' k : ℕ, ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          Set.indicator {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} 1 θ ∂nuMeasure L β := by
        refine setLIntegral_mono' ((isOpen_lt continuous_const hrc).measurableSet) fun θ hθ => ?_
        exact hpoint θ hθ
    _ = ∑' k : ℕ, ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal (R ^ (-(39 / 5) : ℝ) * q1 ^ k) *
          Set.indicator {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ R * 2 ^ (k + 1)} 1 θ ∂nuMeasure L β := by
        rw [lintegral_tsum]
        intro k
        exact ((measurable_const).mul (measurable_one.indicator (hmeas _))).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 ^ 6 / Real.pi ^ 6 * R ^ (-(9 / 5) : ℝ)) * q2 ^ k) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, (2 ^ 6 / Real.pi ^ 6 * R ^ (-(9 / 5) : ℝ)) * q2 ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
    _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq2p.le hq2l]
        congr 1
        ring

/-- Pointwise: the square of the envelope. -/
theorem env_sq_le {Ce d r q : ℝ} (hCe : 0 ≤ Ce) (hd : 0 < d) (hr : 0 ≤ r)
    (hq : q ≤ Ce * ((1 + r) ^ (-4 + 1 / 10 : ℝ) + d ^ (min (3 / 5 : ℝ) 1 - 1 / 10))) :
    ENNReal.ofReal q ^ 2 ≤ ENNReal.ofReal (2 * Ce ^ 2) *
      (ENNReal.ofReal ((1 + r) ^ (-(39 / 5) : ℝ)) + ENNReal.ofReal d) := by
  have e1 : (-4 + 1 / 10 : ℝ) = -(39 / 10) := by norm_num
  have e2 : min (3 / 5 : ℝ) 1 - 1 / 10 = 1 / 2 := by norm_num [min_eq_left]
  rw [e1, e2] at hq
  set a : ℝ := (1 + r) ^ (-(39 / 10) : ℝ) with ha
  set b : ℝ := d ^ (1 / 2 : ℝ) with hb
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (by linarith) _).le
  have hb0 : 0 ≤ b := (Real.rpow_pos_of_pos hd _).le
  have ha2 : a ^ 2 = (1 + r) ^ (-(39 / 5) : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hb2 : b ^ 2 = d := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  have hB0 : 0 ≤ Ce * (a + b) := by positivity
  calc ENNReal.ofReal q ^ 2 ≤ ENNReal.ofReal (Ce * (a + b)) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal ((Ce * (a + b)) ^ 2) := (ENNReal.ofReal_pow hB0 2).symm
    _ ≤ ENNReal.ofReal (2 * Ce ^ 2 * (a ^ 2 + b ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a - b), sq_nonneg Ce, mul_nonneg (sq_nonneg Ce) (sq_nonneg (a - b))]
    _ = _ := by
        rw [ha2, hb2, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (Real.rpow_pos_of_pos (by linarith) _).le hd.le]

/-- The frequency integral beyond the cap radius, against `ν`. -/
theorem far_le {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) {d Ce Ct : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct)
    (hq : ∀ θ : UnitAddTorus (Fin 6), (markedKernelHat L β θ).re ≤
      Ce * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + 1 / 10 : ℝ) +
        d ^ (min (3 / 5 : ℝ) 1 - 1 / 10)))
    (htail : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
        d ^ (-1 / 8 : ℝ) < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β ≤
        ENNReal.ofReal (Ct * d ^ (14 / 100 : ℝ))) :
    ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | d ^ (-(1 / 12) : ℝ) < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 ∂nuMeasure L β ≤
      ENNReal.ofReal ((2 * Ce ^ 2 * (2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ +
        (Real.pi ^ 6)⁻¹) + Ct) * d ^ (14 / 100 : ℝ)) := by
  set R : ℝ := d ^ (-(1 / 12) : ℝ) with hR
  set ρ : ℝ := d ^ (-1 / 8 : ℝ) with hρ
  set C0 : ℝ := 2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ with hC0
  have hRp : 0 < R := Real.rpow_pos_of_pos hd0 _
  have hρp : 0 < ρ := Real.rpow_pos_of_pos hd0 _
  have hrc : Continuous fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm
    fun_prop
  have hmeasR : MeasurableSet {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β} :=
    (isOpen_lt continuous_const hrc).measurableSet
  have hmeasρ : MeasurableSet {θ : UnitAddTorus (Fin 6) |
      ρ < torusFreqNorm θ * corrLength L β} := (isOpen_lt continuous_const hrc).measurableSet
  have hmeasle : MeasurableSet {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L β ≤ ρ} := (isClosed_le hrc continuous_const).measurableSet
  have hsub : {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β} ⊆
      {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
        torusFreqNorm θ * corrLength L β ≤ ρ} ∪
      {θ : UnitAddTorus (Fin 6) | ρ < torusFreqNorm θ * corrLength L β} := by
    intro θ hθ
    by_cases h : torusFreqNorm θ * corrLength L β ≤ ρ
    · exact Or.inl ⟨hθ, h⟩
    · exact Or.inr (not_le.mp h)
  have hnear : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
      torusFreqNorm θ * corrLength L β ≤ ρ},
      ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 ∂nuMeasure L β ≤
      ENNReal.ofReal (2 * Ce ^ 2 * (C0 * d ^ (3 / 20 : ℝ) + (Real.pi ^ 6)⁻¹ * d ^ (1 / 4 : ℝ))) := by
    calc _ ≤ ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
          torusFreqNorm θ * corrLength L β ≤ ρ},
          ENNReal.ofReal (2 * Ce ^ 2) *
            (ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-(39 / 5) : ℝ)) +
              ENNReal.ofReal d) ∂nuMeasure L β := by
          refine lintegral_mono fun θ => ?_
          exact env_sq_le hCe hd0 (by unfold torusFreqNorm; positivity) (hq θ)
      _ = ENNReal.ofReal (2 * Ce ^ 2) *
          (∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
            torusFreqNorm θ * corrLength L β ≤ ρ},
            ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-(39 / 5) : ℝ))
              ∂nuMeasure L β +
          ENNReal.ofReal d * nuMeasure L β {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ *
            corrLength L β ∧ torusFreqNorm θ * corrLength L β ≤ ρ}) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
            measurable_const, setLIntegral_const]
      _ ≤ _ := by
          have hq2l : (2 : ℝ) ^ (-(9 / 5) : ℝ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
          have h1 : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
              torusFreqNorm θ * corrLength L β ≤ ρ},
              ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-(39 / 5) : ℝ))
                ∂nuMeasure L β ≤ ENNReal.ofReal (C0 * d ^ (3 / 20 : ℝ)) := by
            refine (lintegral_mono_set (show {θ : UnitAddTorus (Fin 6) |
              R < torusFreqNorm θ * corrLength L β ∧ torusFreqNorm θ * corrLength L β ≤ ρ} ⊆
              {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β} from
              fun θ hθ => hθ.1)).trans ?_
            refine (shell_bound hξ hRp).trans ?_
            apply ENNReal.ofReal_le_ofReal
            rw [hC0, hR, ← Real.rpow_mul hd0.le]
            norm_num
          have hρ6 : ρ ^ 6 = d ^ (-(3 / 4) : ℝ) := by
            rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
            norm_num
          have hdd : d * d ^ (-(3 / 4) : ℝ) = d ^ (1 / 4 : ℝ) := by
            rw [show d * d ^ (-(3 / 4) : ℝ) = d ^ (1 : ℝ) * d ^ (-(3 / 4) : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hd0]
            norm_num
          have h2 : ENNReal.ofReal d * nuMeasure L β {θ : UnitAddTorus (Fin 6) |
              R < torusFreqNorm θ * corrLength L β ∧ torusFreqNorm θ * corrLength L β ≤ ρ} ≤
              ENNReal.ofReal ((Real.pi ^ 6)⁻¹ * d ^ (1 / 4 : ℝ)) := by
            calc _ ≤ ENNReal.ofReal d * nuMeasure L β {θ : UnitAddTorus (Fin 6) |
                  torusFreqNorm θ * corrLength L β ≤ ρ} := by
                  gcongr
                  exact fun hθ => hθ.2
              _ ≤ ENNReal.ofReal d * ENNReal.ofReal ((ρ / Real.pi) ^ 6) := by
                  gcongr
                  exact nu_ball_le hξ hρp.le
              _ = _ := by
                  rw [← ENNReal.ofReal_mul hd0.le]
                  congr 1
                  rw [div_pow, hρ6, ← hdd]
                  ring
          calc _ ≤ ENNReal.ofReal (2 * Ce ^ 2) * (ENNReal.ofReal (C0 * d ^ (3 / 20 : ℝ)) +
                ENNReal.ofReal ((Real.pi ^ 6)⁻¹ * d ^ (1 / 4 : ℝ))) := by gcongr
            _ = _ := by
                have hC0 : 0 ≤ C0 := mul_nonneg (by positivity)
                  (inv_nonneg.2 (sub_nonneg.2 hq2l.le))
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
  have hfar : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | ρ < torusFreqNorm θ * corrLength L β},
      ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 ∂nuMeasure L β ≤
      ENNReal.ofReal (Ct * d ^ (14 / 100 : ℝ)) :=
    (lintegral_mono fun θ => Auxiliary589.ofReal_sq_le _).trans htail
  have hq2l : (2 : ℝ) ^ (-(9 / 5) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC0 : 0 ≤ C0 := mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 hq2l.le))
  have e1 : d ^ (3 / 20 : ℝ) ≤ d ^ (14 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  have e2 : d ^ (1 / 4 : ℝ) ≤ d ^ (14 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  calc _ ≤ ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β ∧
        torusFreqNorm θ * corrLength L β ≤ ρ} ∪
        {θ : UnitAddTorus (Fin 6) | ρ < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 ∂nuMeasure L β :=
        lintegral_mono_set hsub
    _ ≤ _ + _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * Ce ^ 2 * (C0 * d ^ (3 / 20 : ℝ) + (Real.pi ^ 6)⁻¹ * d ^ (1 / 4 : ℝ))) +
        ENNReal.ofReal (Ct * d ^ (14 / 100 : ℝ)) := add_le_add hnear hfar
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h3 : 0 ≤ 2 * Ce ^ 2 := by positivity
        have h4 : 0 ≤ (Real.pi ^ 6)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left e1 (mul_nonneg h3 hC0),
          mul_le_mul_of_nonneg_left e2 (mul_nonneg h3 h4)]

end Auxiliary2476
end Z6
