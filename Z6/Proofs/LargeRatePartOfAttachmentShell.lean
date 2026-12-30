module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Bridge.Moments
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.CovarianceSign
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Large-rate part of the attachment on a volume shell

cyc:shell-attachment
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6
namespace Auxiliary295

noncomputable def pairE (L : ℕ) (β : ℝ≥0) (D : ℝ)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
    ENNReal.ofReal D

theorem pairE_mono {L : ℕ} {β : ℝ≥0} {D : ℝ} {f f' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, f A C ≤ f' A C) : pairE L β D f ≤ pairE L β D f' := by
  unfold pairE rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  refine ENNReal.div_le_div_right (tsum_le_tsum fun C => ?_) _
  gcongr
  exact h _ _

theorem pairE_const_mul {L : ℕ} {β : ℝ≥0} {D : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairE L β D (fun A C => c * f A C) = c * pairE L β D f := by
  unfold pairE rootBracket
  rw [← mul_div_assoc]
  congr 1
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun ω => ?_
  beta_reduce
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 2
  funext C
  ring

/-- Measurability of the row numerator for a function of the exterior cluster. -/
theorem measurable_row_num (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun ω : Bond → Bool => ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f C := by
  have h : (fun ω : Bond → Bool => ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f C) =
      fun ω => ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        mergeRate L A (cluster (closeAt A ω) x) * f (cluster (closeAt A ω) x) := by
    funext ω
    exact (tsum_congr fun C => mul_assoc _ _ _).trans
      (Auxiliary57.tsum_exterior_cluster_partition A ω (fun C => mergeRate L A C * f C)).symm
  rw [h]
  exact Measurable.tsum fun x =>
    ((Auxiliary2966.mergeRate_measurable L A).comp (measurable_clusterOff A x)).mul
      (hf.comp (measurable_clusterOff A x))

noncomputable def rowR (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
      mergeRate L A C * f C ∂percolationMeasure L β) /
    ENNReal.ofReal (flowG L β * chiReal L β * A.card)

theorem rowR_add (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (f g : Set (Fin 6 → ℤ) → ℝ≥0∞) (hf : Measurable f) :
    rowR L β A (fun C => f C + g C) = rowR L β A f + rowR L β A g := by
  unfold rowR
  rw [← ENNReal.add_div]
  congr 1
  have h : ∀ ω : Bond → Bool, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
      mergeRate L A C * (f C + g C) =
      ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f C +
      ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * g C := by
    intro ω
    rw [← tsum_add]
    exact tsum_congr fun C => mul_add _ _ _
  simp_rw [h]
  exact lintegral_add_left (measurable_row_num L A f hf) _

theorem attachmentRow_add (L : ℕ) (β : ℝ≥0)
    (f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ A : Finset (Fin 6 → ℤ), Measurable (f (A : Set (Fin 6 → ℤ)))) :
    attachmentRow L β (fun A C => f A C + g A C) =
      fun K => attachmentRow L β f K + attachmentRow L β g K := by
  funext K
  unfold attachmentRow finLift
  by_cases hK : K.Finite
  · simp only [hK, dite_true]
    have := rowR_add L β hK.toFinset (f (hK.toFinset : Set (Fin 6 → ℤ)))
      (g (hK.toFinset : Set (Fin 6 → ℤ))) (hf _)
    exact this
  · simp [hK]

theorem pairE_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {D : ℝ}
    (hrow : ∀ f, volumeBiased L β (attachmentRow L β f) = pairE L β D f)
    (f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ A : Finset (Fin 6 → ℤ), Measurable (f (A : Set (Fin 6 → ℤ)))) :
    pairE L β D (fun A C => f A C + g A C) = pairE L β D f + pairE L β D g := by
  rw [← hrow, ← hrow, ← hrow, attachmentRow_add L β f g hf]
  unfold volumeBiased
  rw [← ENNReal.add_div]
  congr 1
  simp_rw [mul_add]
  exact lintegral_add_left'
    (measurable_encard_cluster.aemeasurable.mul (aemeasurable_comp_cluster' hβ (attachmentRow L β f)))
    _

theorem young_ennreal (x y : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    x * y ≤ ENNReal.ofReal t * x ^ 2 + (ENNReal.ofReal t)⁻¹ * y ^ 2 := by
  by_cases hx : x = ⊤
  · by_cases hy : y = 0
    · simp [hy]
    · have : ENNReal.ofReal t * x ^ 2 = ⊤ := by
        simp [hx, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne']
      rw [this]; simp
  by_cases hy : y = ⊤
  · have : (ENNReal.ofReal t)⁻¹ * y ^ 2 = ⊤ := by
      simp [hy]
    rw [this]; simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have h1 : ENNReal.ofReal t = ((Real.toNNReal t : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h1]
  have htpos : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  rw [← ENNReal.coe_inv htpos.ne']
  norm_cast
  have key : (x : ℝ) * y ≤ t * (x : ℝ) ^ 2 + t⁻¹ * (y : ℝ) ^ 2 := by
    have hx0 := x.coe_nonneg
    have hy0 := y.coe_nonneg
    have h2 := sq_nonneg (t * (x : ℝ) - y)
    have hxy : 0 ≤ (x : ℝ) * y := mul_nonneg hx0 hy0
    have : t * ((x : ℝ) * y) ≤ t * (t * (x : ℝ) ^ 2 + t⁻¹ * (y : ℝ) ^ 2) := by
      have e : t * (t * (x : ℝ) ^ 2 + t⁻¹ * (y : ℝ) ^ 2) = t ^ 2 * (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
        field_simp
      rw [e]; nlinarith [mul_nonneg ht.le hxy]
    exact le_of_mul_le_mul_left this ht
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal t ht.le]
  exact key

theorem rowR_two {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    rowR L β A (fun C => (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) =
      ENNReal.ofReal (attachRate L β 2 A) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hS : attachMoment L β A 2 ≠ ⊤ :=
    (lt_of_le_of_lt (Auxiliary49.attachMoment_le hL β A 2)
      (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2))).ne
  have hζ0 : ENNReal.ofReal (zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hζ).ne'
  have hnum : (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C * ((C : Set (Fin 6 → ℤ)).encard / ENNReal.ofReal (zetaReal L β))
        ∂percolationMeasure L β) =
      attachMoment L β A 2 * (ENNReal.ofReal (zetaReal L β))⁻¹ := by
    calc _ = ∫⁻ ω, (∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ 2 *
          mergeRate L A C) * (ENNReal.ofReal (zetaReal L β))⁻¹ ∂percolationMeasure L β := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun C => by rw [div_eq_mul_inv]; ring
      _ = (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ 2 *
          mergeRate L A C ∂percolationMeasure L β) * (ENNReal.ofReal (zetaReal L β))⁻¹ :=
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hζ0)
      _ = _ := by rw [Auxiliary49.lintegral_pair_sum_off_eq_attachMoment]
  unfold rowR
  rw [hnum]
  unfold attachRate
  rw [volumeMoment_two L β, volumeSecondMoment_toReal_eq hβ]
  have hX : 0 < flowG L β * chiReal L β * A.card := by positivity
  have hY : 0 < flowG L β * A.card * (chiReal L β * zetaReal L β) := by positivity
  rw [ENNReal.ofReal_div_of_pos hY, ENNReal.ofReal_toReal hS]
  have e : flowG L β * A.card * (chiReal L β * zetaReal L β) =
      (flowG L β * chiReal L β * A.card) * zetaReal L β := by ring
  rw [e, ENNReal.ofReal_mul hX.le]
  have hX0 : ENNReal.ofReal (flowG L β * chiReal L β * A.card) ≠ 0 := (ENNReal.ofReal_pos.2 hX).ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hX0) (Or.inl ENNReal.ofReal_ne_top)]
  ring

theorem real_event_bound (j : ℕ) (C₁ ε M lam G χ ζ z : ℝ) (hM : 0 ≤ M) (hlam : 0 < lam)
    (hG : 0 < G) (hχ : 0 < χ) (hζ : 0 < ζ) (hz : 0 < z)
    (hB : Real.sqrt (ζ / χ ^ 2) / G ≤ M) :
    ((lam ^ (-(ε / 2)) * Real.sqrt z * G * χ)⁻¹) ^ j *
        (max C₁ 0 * (2 * z * ζ) ^ ((j : ℝ) / 2)) ≤
      max C₁ 0 * 2 ^ j * (M * lam ^ (ε / 2)) ^ j := by
  set a := lam ^ (ε / 2) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hlam _
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have h1 : (lam ^ (-(ε / 2)) * Real.sqrt z * G * χ)⁻¹ = a * (Real.sqrt z * G * χ)⁻¹ := by
    rw [Real.rpow_neg hlam.le, ← ha]
    field_simp
  have h2 : (2 * z * ζ) ^ ((j : ℝ) / 2) = (Real.sqrt 2 * Real.sqrt z * Real.sqrt ζ) ^ j := by
    have e : (2 * z * ζ) ^ ((j : ℝ) / 2) = (Real.sqrt (2 * z * ζ)) ^ j := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h3 : Real.sqrt ζ / (G * χ) ≤ M := by
    have : Real.sqrt (ζ / χ ^ 2) = Real.sqrt ζ / χ := by
      rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le]
    rw [this] at hB
    rwa [div_div, mul_comm] at hB
  have h4 : a * (Real.sqrt z * G * χ)⁻¹ * (Real.sqrt 2 * Real.sqrt z * Real.sqrt ζ) =
      Real.sqrt 2 * (a * (Real.sqrt ζ / (G * χ))) := by
    field_simp
  rw [h1, h2, mul_comm (max C₁ 0), ← mul_assoc, ← mul_pow, h4, mul_pow]
  have h5 : a * (Real.sqrt ζ / (G * χ)) ≤ a * M := mul_le_mul_of_nonneg_left h3 hapos.le
  have h6 : (Real.sqrt 2) ^ j ≤ 2 ^ j := by
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    have := Real.sqrt_le_sqrt (show (2:ℝ) ≤ 2 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have h7 : (a * (Real.sqrt ζ / (G * χ))) ^ j ≤ (a * M) ^ j :=
    pow_le_pow_left₀ (by positivity) h5 j
  have h8 : 0 ≤ (a * M) ^ j := by positivity
  have h9 : 0 ≤ max C₁ 0 := le_max_right _ _
  calc (Real.sqrt 2) ^ j * (a * (Real.sqrt ζ / (G * χ))) ^ j * max C₁ 0
      ≤ 2 ^ j * (a * M) ^ j * max C₁ 0 := by gcongr
    _ = max C₁ 0 * 2 ^ j * (M * a) ^ j := by rw [mul_comm M a]; ring

theorem event_bound {L : ℕ} {β : ℝ≥0} (j : ℕ) (C₁ ε M lam z : ℝ)
    (hM : 0 ≤ M) (hlam : 0 < lam) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hζ : 0 < zetaReal L β) (hz : 0 < z) (hB : flowB L β ≤ M)
    (heta : eta1 L β ≤ ENNReal.ofReal 1)
    (hsmall : pairE L β (flowG L β * chiReal L β ^ 2)
      (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * z * zetaReal L β)
        then mergeRate L A C ^ j else 0) ≤
      ENNReal.ofReal (C₁ * (2 * z * zetaReal L β) ^ ((j : ℝ) / 2)) *
        (1 + eta1 L β) ^ (1 / 2 : ℝ)) :
    pairE L β (flowG L β * chiReal L β ^ 2)
      (fun A C => if ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt z) <
          mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) ∧
          (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ≤ ENNReal.ofReal (2 * z)
        then 1 else 0) ≤
      ENNReal.ofReal (max C₁ 0 * 2 ^ j * 2 * (M * lam ^ (ε / 2)) ^ j) := by
  set ys : ℝ := lam ^ (-(ε / 2)) * Real.sqrt z with hys
  have hyspos : 0 < ys := by
    have := Real.sqrt_pos.2 hz
    positivity
  set w : ℝ := ys * flowG L β * chiReal L β with hw
  have hwpos : 0 < w := by positivity
  have hGχ : 0 < flowG L β * chiReal L β := mul_pos hG hχ
  have hpoint : ∀ A C : Set (Fin 6 → ℤ),
      (if ENNReal.ofReal ys < mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) ∧
          (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ≤ ENNReal.ofReal (2 * z)
        then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal w⁻¹ ^ j *
        (if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * z * zetaReal L β)
          then mergeRate L A C ^ j else 0) := by
    intro A C
    split_ifs with h1 h2
    · obtain ⟨hlt, _⟩ := h1
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hGχ).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hyspos.le] at hlt
      have hw' : ENNReal.ofReal (ys * (flowG L β * chiReal L β)) = ENNReal.ofReal w := by
        rw [hw]; ring_nf
      rw [hw'] at hlt
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [ENNReal.ofReal_inv_of_pos hwpos]
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal w)⁻¹ * ENNReal.ofReal w := by
            rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hwpos).ne' ENNReal.ofReal_ne_top]
        _ ≤ _ := by gcongr
    · exfalso
      obtain ⟨_, h3⟩ := h1
      apply h2
      refine le_trans (min_le_left _ _) ?_
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hζ).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (by linarith)] at h3
      exact h3
    · simp
    · simp
  have hc : ENNReal.ofReal w⁻¹ ^ j ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h1 := pairE_mono (L := L) (β := β) (D := flowG L β * chiReal L β ^ 2) hpoint
  rw [pairE_const_mul hc] at h1
  refine h1.trans ?_
  have hη : (1 + eta1 L β) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (1 + eta1 L β) ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
          gcongr
          calc 1 + eta1 L β ≤ 1 + ENNReal.ofReal 1 := by gcongr
            _ = 2 := by simp; norm_num
      _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by simp
  have h2 : ENNReal.ofReal w⁻¹ ^ j * pairE L β (flowG L β * chiReal L β ^ 2)
      (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * z * zetaReal L β)
        then mergeRate L A C ^ j else 0) ≤
      ENNReal.ofReal w⁻¹ ^ j * (ENNReal.ofReal (max C₁ 0 * (2 * z * zetaReal L β) ^ ((j : ℝ) / 2)) * 2) := by
    gcongr
    refine hsmall.trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by positivity) _))) hη
  refine h2.trans ?_
  rw [← ENNReal.ofReal_pow (inv_nonneg.2 hwpos.le), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := real_event_bound j C₁ ε M lam (flowG L β) (chiReal L β) (zetaReal L β) z hM hlam hG hχ hζ hz
    (by simpa [flowB, flowV] using hB)
  nlinarith [this]

theorem pair_g_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {D : ℝ}
    (hrow : ∀ f, volumeBiased L β (attachmentRow L β f) = pairE L β D f)
    (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hY : ∀ A : Finset (Fin 6 → ℤ), Measurable (Y (A : Set (Fin 6 → ℤ))))
    (Z : Set (Fin 6 → ℤ) → ℝ≥0∞) (ys T : ℝ≥0∞) (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    pairE L β D (fun A C => (if ys < Y A C then Z C ^ k else 0) * (if Z A ≤ T then 1 else 0)) ≤
      ENNReal.ofReal τ * pairE L β D (fun A C => if ys < Y A C ∧ Z A ≤ T then 1 else 0) +
        (ENNReal.ofReal τ)⁻¹ * pairE L β D (fun _ C => Z C ^ (2 * k)) := by
  have hpt : ∀ A C : Set (Fin 6 → ℤ),
      (if ys < Y A C then Z C ^ k else 0) * (if Z A ≤ T then 1 else 0) ≤
        ENNReal.ofReal τ * (if ys < Y A C ∧ Z A ≤ T then (1 : ℝ≥0∞) else 0) +
          (ENNReal.ofReal τ)⁻¹ * Z C ^ (2 * k) := by
    intro A C
    have h := young_ennreal (if ys < Y A C ∧ Z A ≤ T then (1 : ℝ≥0∞) else 0) (Z C ^ k) hτ
    have h1 : (if ys < Y A C then Z C ^ k else 0) * (if Z A ≤ T then 1 else 0) =
        (if ys < Y A C ∧ Z A ≤ T then (1 : ℝ≥0∞) else 0) * Z C ^ k := by
      by_cases h1 : ys < Y A C <;> by_cases h2 : Z A ≤ T <;> simp [h1, h2]
    have h2 : (if ys < Y A C ∧ Z A ≤ T then (1 : ℝ≥0∞) else 0) ^ 2 =
        (if ys < Y A C ∧ Z A ≤ T then (1 : ℝ≥0∞) else 0) := by
      split_ifs <;> simp
    have h3 : (Z C ^ k) ^ 2 = Z C ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [h2, h3] at h
    rw [h1]; exact h
  refine (pairE_mono hpt).trans ?_
  have hmeas : ∀ A : Finset (Fin 6 → ℤ), Measurable (fun C : Set (Fin 6 → ℤ) =>
      ENNReal.ofReal τ * (if ys < Y (A : Set (Fin 6 → ℤ)) C ∧ (Z (A : Set (Fin 6 → ℤ)) ≤ T)
        then (1 : ℝ≥0∞) else 0)) := fun A =>
    measurable_const.mul (Measurable.ite
      ((measurableSet_lt measurable_const (hY A)).inter (MeasurableSet.const _))
      measurable_const measurable_const)
  rw [pairE_add hβ hrow _ _ hmeas, pairE_const_mul ENNReal.ofReal_ne_top,
    pairE_const_mul (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hτ).ne')]

theorem F_le_row (L : ℕ) (β : ℝ≥0) (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (Z : Set (Fin 6 → ℤ) → ℝ≥0∞) (ys T : ℝ≥0∞) (k : ℕ) (K : Set (Fin 6 → ℤ)) :
    (if Z K ≤ T then finLift (fun A => rowR L β A
        (fun C => if ys < Y A C then Z C ^ k else 0)) K else 0) ≤
      attachmentRow L β (fun A C =>
        (if ys < Y A C then Z C ^ k else 0) * (if Z A ≤ T then 1 else 0)) K := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), (A : Set (Fin 6 → ℤ)) = K :=
      ⟨hK.toFinset, hK.coe_toFinset⟩
    rw [finLift_coe, attachmentRow_coe,
      Auxiliary301.num_mul_const L β A (fun C => if ys < Y A C then Z C ^ k else 0)
        (if Z A ≤ T then 1 else 0) _ (by split_ifs <;> simp)]
    by_cases h : Z A ≤ T
    · simp only [h, ite_true, one_mul]
      exact le_of_eq rfl
    · simp [h]
  · simp [finLift, hK]

theorem high_generic {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {D : ℝ}
    (hrow : ∀ f, volumeBiased L β (attachmentRow L β f) = pairE L β D f)
    (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hY : ∀ A : Finset (Fin 6 → ℤ), Measurable (Y (A : Set (Fin 6 → ℤ))))
    (Z : Set (Fin 6 → ℤ) → ℝ≥0∞) (ys T : ℝ≥0∞) (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    volumeBiased L β (fun K => if Z K ≤ T then finLift (fun A => rowR L β A
        (fun C => if ys < Y A C then Z C ^ k else 0)) K else 0) ≤
      ENNReal.ofReal τ * pairE L β D (fun A C => if ys < Y A C ∧ Z A ≤ T then 1 else 0) +
        (ENNReal.ofReal τ)⁻¹ * pairE L β D (fun _ C => Z C ^ (2 * k)) := by
  refine le_trans ?_ (pair_g_le hβ hrow Y hY Z ys T k hτ)
  rw [← hrow]
  exact Auxiliary301.volumeBiased_mono_root L β fun K _ => F_le_row L β Y Z ys T k K

theorem young_numeric (lam Ca Cb M ε P' : ℝ) (j' : ℕ) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hj : 2 * P' ≤ ε * j' / 2) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hM : 0 ≤ M)
    (pa pb : ℝ≥0∞) (hpa : pa ≤ ENNReal.ofReal (Ca * (M * lam ^ (ε / 2)) ^ j'))
    (hpb : pb ≤ ENNReal.ofReal Cb) :
    ENNReal.ofReal (lam ^ (-P')) * pa + (ENNReal.ofReal (lam ^ (-P')))⁻¹ * pb ≤
      ENNReal.ofReal ((Ca * M ^ j' + Cb) * lam ^ P') := by
  have hτ : 0 < lam ^ (-P') := Real.rpow_pos_of_pos hlam _
  have hinv : (ENNReal.ofReal (lam ^ (-P')))⁻¹ = ENNReal.ofReal (lam ^ P') := by
    rw [← ENNReal.ofReal_inv_of_pos hτ, Real.rpow_neg hlam.le, inv_inv]
  rw [hinv]
  have h1 : ENNReal.ofReal (lam ^ (-P')) * pa ≤ ENNReal.ofReal (Ca * M ^ j' * lam ^ P') := by
    calc ENNReal.ofReal (lam ^ (-P')) * pa
        ≤ ENNReal.ofReal (lam ^ (-P')) * ENNReal.ofReal (Ca * (M * lam ^ (ε / 2)) ^ j') := by
          gcongr
      _ = ENNReal.ofReal (lam ^ (-P') * (Ca * (M * lam ^ (ε / 2)) ^ j')) :=
          (ENNReal.ofReal_mul hτ.le).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have e : (lam ^ (ε / 2)) ^ j' = lam ^ (ε * j' / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; ring_nf
          have h2 : lam ^ (-P') * lam ^ (ε * j' / 2) ≤ lam ^ P' := by
            rw [← Real.rpow_add hlam]
            exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
          calc lam ^ (-P') * (Ca * (M * lam ^ (ε / 2)) ^ j')
              = Ca * M ^ j' * (lam ^ (-P') * lam ^ (ε * j' / 2)) := by
                rw [mul_pow, e]; ring
            _ ≤ Ca * M ^ j' * lam ^ P' := by gcongr
  have h2 : ENNReal.ofReal (lam ^ P') * pb ≤ ENNReal.ofReal (Cb * lam ^ P') := by
    calc ENNReal.ofReal (lam ^ P') * pb ≤ ENNReal.ofReal (lam ^ P') * ENNReal.ofReal Cb := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), mul_comm]
  calc _ ≤ ENNReal.ofReal (Ca * M ^ j' * lam ^ P') + ENNReal.ofReal (Cb * lam ^ P') :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (Ca * M ^ j' * lam ^ P' + Cb * lam ^ P') := by
        rw [ENNReal.ofReal_add (by have := Real.rpow_nonneg hlam.le P'; positivity)
          (by have := Real.rpow_nonneg hlam.le P'; positivity)]
    _ = _ := by ring_nf

theorem decomp (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hY : Measurable (Y (A : Set (Fin 6 → ℤ)))) (Z : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hZ : Measurable Z) (ys : ℝ≥0∞) (k : ℕ) :
    rowR L β A (fun C => if Y A C ≤ ys then Z C ^ k else 0) +
      rowR L β A (fun C => if ys < Y A C then Z C ^ k else 0) =
      rowR L β A (fun C => Z C ^ k) := by
  rw [← rowR_add L β A _ _ (Measurable.ite (measurableSet_le hY measurable_const)
    (hZ.pow_const k) measurable_const)]
  congr 1
  funext C
  by_cases h : Y A C ≤ ys
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

theorem rowR_Zpow {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    (hr1 : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A))
    (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    rowR L β A (fun C => ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (m - 1)) =
      ENNReal.ofReal (attachRate L β m A) := by
  rcases hm with rfl | rfl
  · rw [← hr1 A hA, attachmentRow_coe]
    simp only [rowR, Nat.sub_self, pow_zero, mul_one]
  · rw [← rowR_two hL hβ hG A hA]
    simp only [rowR, Nat.reduceSub, pow_one]

theorem pb_bound {L : ℕ} {β : ℝ≥0} {D ζ : ℝ} (n : ℕ) (Cv : ℝ)
    (h : pairE L β D (fun A B => ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (n : ℝ) +
      ((B.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (n : ℝ)) ≤ ENNReal.ofReal Cv) :
    pairE L β D (fun _ C => ((C.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ n) ≤ ENNReal.ofReal Cv := by
  refine le_trans (pairE_mono fun A C => ?_) h
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  exact le_add_self

theorem ind_le (c : Prop) [Decidable c] (a : ℝ≥0∞) :
    (if c ∧ 1 < a then (1 : ℝ≥0∞) else 0) ≤ if c then a else 0 := by
  by_cases hc : c
  · by_cases ha : 1 < a
    · simp [hc, ha, ha.le]
    · simp [hc, ha]
  · simp [hc]

end Auxiliary295

theorem large_rate_part_of_attachment_shell_of_inputs
    (h_pair_small_cluster_contact_moment : ∀ (j : ℕ) (hj : 1 ≤ j)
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
        ∀ R : ℝ, 0 ≤ R →
          pair (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
            mergeRate L A C ^ j else 0) ≤
            ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ))
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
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
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (h_joining_pair_volume_moment : ∀ (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let low (A : Finset Site) := R A (fun C =>
              if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
            let high (A : Finset Site) := R A (fun C =>
              if ENNReal.ofReal ystar < Y A C then Z C ^ (m - 1) else 0)
            (∀ A : Finset Site, A.Nonempty →
              ENNReal.ofReal (attachRate L β m A) = low A + high A) ∧
            E (fun A C => if ENNReal.ofReal ystar < Y A C ∧ Z A ≤ ENNReal.ofReal (2 * z)
                then 1 else 0) ≤ ENNReal.ofReal (C * (M * lam ^ (ε / 2)) ^ j) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z)
                then finLift high A else 0) ≤ ENNReal.ofReal (C * lam ^ (P + 1)) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z) ∧ 1 < finLift high A
                then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P) := by
  obtain ⟨C₁, L₁, hS₁⟩ := h_pair_small_cluster_contact_moment j hj δ M c₀ K K' hδ hc₀ hc₀₁
  set j' : ℕ := ⌈4 * (P + 1) / ε⌉₊ + 1 with hj'
  obtain ⟨C₂, L₂, hS₂⟩ := h_pair_small_cluster_contact_moment j' (by omega) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cr, hCr, hRow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₃, hR₃⟩ := hRow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cv0, hCv0, L₄, hV₀⟩ := h_joining_pair_volume_moment ((0 : ℕ) : ℝ) (by positivity)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cv2, hCv2, L₅, hV₂⟩ := h_joining_pair_volume_moment ((2 : ℕ) : ℝ) (by positivity)
    δ M c₀ K K' hδ hc₀ hc₀₁
  have hj'le : 2 * (P + 1) ≤ ε * (j' : ℝ) / 2 := by
    have h1 : 4 * (P + 1) / ε ≤ (⌈4 * (P + 1) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * (P + 1) / ε⌉₊ : ℝ) ≤ (j' : ℝ) := by
      rw [hj']; push_cast; linarith
    have h3 : 4 * (P + 1) ≤ ε * (j' : ℝ) := by
      have := (div_le_iff₀ hε).1 (h1.trans h2)
      linarith
    linarith
  set Ca : ℝ := max C₂ 0 * 2 ^ j' * 2 with hCa
  set Cb : ℝ := max Cv0 Cv2 with hCb
  set Cev : ℝ := max C₁ 0 * 2 ^ j * 2 with hCev
  have hCa0 : 0 ≤ Ca := by positivity
  have hCb0 : 0 ≤ Cb := (hCv0.le).trans (le_max_left _ _)
  have hCev0 : 0 ≤ Cev := by positivity
  set Chi : ℝ := Ca * |M| ^ j' + Cb with hChi
  have hChi0 : 0 ≤ Chi := by positivity
  have hpb : ∀ L : ℕ, L₄ ≤ L → L₅ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → ∀ m : ℕ, (m = 1 ∨ m = 2) →
        Auxiliary295.pairE L β (flowG L β * chiReal L β ^ 2)
          (fun _ C => ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * (m - 1))) ≤
          ENNReal.ofReal Cb := by
    intro L hL4 hL5 T hH β hβ hs hT m hm
    rcases hm with rfl | rfl
    · have h := hV₀ L hL4 T hH β hβ hs hT
      dsimp only at h
      exact (Auxiliary295.pb_bound (ζ := zetaReal L β) 0 Cv0 h).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · have h := hV₂ L hL5 T hH β hβ hs hT
      dsimp only at h
      exact (Auxiliary295.pb_bound (ζ := zetaReal L β) 2 Cv2 h).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine ⟨Cev + Chi + 1, by positivity, max (max (max L₁ L₂) (max L₃ L₄)) (max L₅ 1),
    fun L hL T hH β hβ hs hT => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL4 : L₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL5 : L₅ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL6 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL6 hβ
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  obtain ⟨hδ0, -, hM2, hPB⟩ := hH.1
  obtain ⟨hPB1, -, -, hPB4, hPB5⟩ := hPB (β : ℝ) β.2 hβ' hs' hT
  rw [Real.toNNReal_coe] at hPB4
  have hM0 : 0 < M := by linarith
  have habs : |M| = M := abs_of_pos hM0
  have hChi' : Chi = Ca * M ^ j' + Cb := by rw [hChi, habs]
  have hlam0 : flowLambda L β ≠ 0 := by
    intro h0
    rw [h0] at hPB1
    simp at hPB1
    linarith [abs_of_pos (show (0 : ℝ) < 3 by norm_num), hPB1]
  have hrr := hR₃ L hL3 T hH β hβ hs hT
  dsimp only at hrr
  obtain ⟨hr1, hr2, -⟩ := hrr
  have hrow : ∀ f, volumeBiased L β (attachmentRow L β f) =
      Auxiliary295.pairE L β (flowG L β * chiReal L β ^ 2) f := fun f => hr2 f
  have hsm1 := hS₁ L hL1 T hH β hβ hs hT
  have hsm2 := hS₂ L hL2 T hH β hβ hs hT
  dsimp only at hsm1 hsm2
  have hpbL := hpb L hL4 hL5 T hH β hβ hs hT
  intro Site G χ ζ lam E Y Z R m hm z hz1 hz2 ystar low high
  have hlam_pos : 0 < lam := by
    rcases lt_or_gt_of_ne hlam0 with h | h
    · exfalso
      have h1 : lam⁻¹ < 0 := inv_lt_zero.2 h
      nlinarith [sq_nonneg lam]
    · exact h
  have hlam1 : lam ≤ 1 := by
    by_contra h
    have h' : 1 < lam := not_le.1 h
    have h1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ h'
    nlinarith
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have hη : eta1 L β ≤ ENNReal.ofReal 1 :=
    (le_self_add.trans le_self_add).trans (hPB4.trans (ENNReal.ofReal_le_ofReal hlam1))
  have hY : ∀ A : Finset (Fin 6 → ℤ), Measurable (Y (A : Set (Fin 6 → ℤ))) := fun A =>
    (Auxiliary2966.mergeRate_measurable L A).div_const _
  have hZ : Measurable Z := Bridge.measurable_coe_encard.div_const _
  have hev1 := Auxiliary295.event_bound j C₁ ε M lam z hM0.le hlam_pos hG hχ hζ hzpos hPB5 hη
    (hsm1 (2 * z * zetaReal L β) (by positivity))
  have hev2 := Auxiliary295.event_bound j' C₂ ε M lam z hM0.le hlam_pos hG hχ hζ hzpos hPB5 hη
    (hsm2 (2 * z * zetaReal L β) (by positivity))
  have hx : 0 ≤ (M * lam ^ (ε / 2)) ^ j := by positivity
  have hlamP : lam ^ (P + 1) ≤ lam ^ P :=
    Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam1 (by linarith)
  have h3 : volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z)
      then finLift high A else 0) ≤ ENNReal.ofReal ((Cev + Chi + 1) * lam ^ (P + 1)) := by
    have hτ : 0 < lam ^ (-(P + 1)) := Real.rpow_pos_of_pos hlam_pos _
    have hg := Auxiliary295.high_generic hβ hrow Y hY Z (ENNReal.ofReal ystar) (ENNReal.ofReal (2 * z))
      (m - 1) hτ
    refine hg.trans ?_
    refine (Auxiliary295.young_numeric lam Ca Cb M ε (P + 1) j' hlam_pos hlam1 hj'le hCa0 hCb0 hM0.le
      _ _ hev2 (hpbL m hm)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ lam ^ (P + 1) := Real.rpow_nonneg hlam_pos.le _
    rw [← hChi']
    nlinarith
  refine ⟨?_, ?_, h3, ?_⟩
  · intro A hA
    rw [← Auxiliary295.rowR_Zpow hL6 hβ hG hr1 m hm A hA]
    exact (Auxiliary295.decomp L β A Y (hY A) Z hZ (ENNReal.ofReal ystar) (m - 1)).symm
  · refine hev1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  · refine le_trans (Auxiliary301.volumeBiased_mono_root L β (F' := fun A => if Z A ≤ ENNReal.ofReal (2 * z)
        then finLift high A else 0) ?_) (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro K _
      exact Auxiliary295.ind_le _ _
    · have hC : 0 ≤ Cev + Chi + 1 := by positivity
      exact mul_le_mul_of_nonneg_left hlamP hC

end Z6

end
