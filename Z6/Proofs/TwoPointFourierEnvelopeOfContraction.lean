module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Assembly.PhiBounds
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Fourier envelope from a contraction threshold -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- On the last interval above a constant threshold, the integrating factor for a log-time decay
inequality is decreasing. -/
private theorem phiEnvelope_last_interval {l b A c : ℝ} {f f' t t' : ℝ → ℝ}
    (hlb : l ≤ b) (hA : 0 ≤ A) (hc : 0 ≤ c) (hf₁ : f l ≤ 1)
    (htle : ∀ x ∈ Icc l b, t x ≤ t b)
    (hf : ∀ x ∈ Icc l b, HasDerivAt f (f' x) x)
    (ht : ∀ x ∈ Icc l b, HasDerivAt t (t' x) x)
    (hdec : ∀ x ∈ Icc l b, A ≤ f x → f' x ≤ -(c * t' x) * f x) :
    f b ≤ max A (Real.exp (-c * (t b - t l))) := by
  have hfc : ContinuousOn f (Icc l b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have htc : ContinuousOn t (Icc l b) :=
    fun x hx => (ht x hx).continuousAt.continuousWithinAt
  have decay (y : ℝ) (hy : y ∈ Icc l b) (habove : ∀ x ∈ Ioo y b, A ≤ f x) :
      f b ≤ Real.exp (-c * (t b - t y)) * f y := by
    have hsub : Icc y b ⊆ Icc l b := Icc_subset_Icc_left hy.1
    let G := fun x => Real.exp (c * t x) * f x
    have hG : AntitoneOn G (Icc y b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y b)
        ((((htc.mono hsub).const_mul c).rexp).mul (hfc.mono hsub))
        (f' := fun x => Real.exp (c * t x) * (c * t' x * f x + f' x)) ?_ ?_
      · intro x hx
        have hx' := hsub (interior_subset hx)
        exact (((((ht x hx').const_mul c).exp).mul (hf x hx')).congr_deriv
          (by ring)).hasDerivWithinAt
      · intro x hx
        have hx' := hsub (interior_subset hx)
        rw [interior_Icc] at hx
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [hdec x hx' (habove x hx)])
    have hle := hG (left_mem_Icc.mpr hy.2) (right_mem_Icc.mpr hy.2) hy.2
    change Real.exp (c * t b) * f b ≤ Real.exp (c * t y) * f y at hle
    rw [show -c * (t b - t y) = c * t y - c * t b by ring, Real.exp_sub, div_mul_eq_mul_div]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hle)
  let S := Icc l b ∩ f ⁻¹' Iic A
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, hymax⟩ := (hfc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
      isCompact_Icc A).exists_isGreatest hS
    have hy' : y ∈ Icc l b := hy.1
    have hfy : f y ≤ A := hy.2
    have habove : ∀ x ∈ Ioo y b, A ≤ f x := by
      intro x hx
      by_contra! h
      exact hx.1.not_ge (hymax ⟨⟨hy'.1.trans hx.1.le, hx.2.le⟩, h.le⟩)
    have he : Real.exp (-c * (t b - t y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
        (sub_nonneg.mpr (htle y hy')))
    calc
      f b ≤ Real.exp (-c * (t b - t y)) * f y := decay y hy' habove
      _ ≤ Real.exp (-c * (t b - t y)) * A :=
        mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le
      _ ≤ A := mul_le_of_le_one_left hA he
      _ ≤ _ := le_max_left ..
  · have habove : ∀ x ∈ Ioo l b, A ≤ f x := by
      intro x hx
      by_contra! h
      exact hS ⟨x, Ioo_subset_Icc_self hx, h.le⟩
    exact (decay l (left_mem_Icc.mpr hlb) habove).trans <|
      (mul_le_of_le_one_right (Real.exp_pos _).le hf₁).trans (le_max_right ..)

/-- A small terminal coupling makes the relative error in the squared length at most one half. -/
private theorem phiEnvelope_window_error (Cw : ℝ) :
    ∃ ρ > (0 : ℝ), ∀ d : ℝ, 0 < d → d < ρ → Cw * d * Real.log (1 / d) < 1 / 2 := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).const_mul (-Cw)
  simp only [Real.rpow_one, mul_zero] at h
  have he := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp he with ⟨ρ, hρ, hbound⟩
  refine ⟨ρ, hρ, fun d hd hdρ => ?_⟩
  have := hbound (show d ∈ Ioo 0 ρ from ⟨hd, hdρ⟩)
  simpa [Real.log_div one_ne_zero hd.ne', mul_assoc, mul_comm, mul_left_comm] using this

/-- The shortened capped lookback stays outside the original frequency ball. -/
private theorem phiEnvelope_window_frequency {R B q w x t : ℝ}
    (hR : 0 < R) (hB : 2 * R ≤ B) (hq : B < q) (hqw : q ≤ w) (hx : 0 ≤ x)
    (ht : t ≤ 2 * Real.log (q / B)) (hscale : w ^ 2 * Real.exp (-t) / 2 ≤ x ^ 2) :
    R ≤ x := by
  have hBp : 0 < B := by linarith
  have hqp : 0 < q := hBp.trans hq
  have hratio := div_pos hqp hBp
  have he : Real.exp (-(2 * Real.log (q / B))) = (q / B)⁻¹ ^ 2 := by
    rw [Real.exp_neg, show 2 * Real.log (q / B) = Real.log (q / B) + Real.log (q / B) by ring,
      Real.exp_add, Real.exp_log hratio, ← pow_two, inv_pow]
  have hs : B ^ 2 / 2 ≤ x ^ 2 := calc
    B ^ 2 / 2 = q ^ 2 * (q / B)⁻¹ ^ 2 / 2 := by
      field_simp
    _ ≤ w ^ 2 * (q / B)⁻¹ ^ 2 / 2 := by gcongr
    _ = w ^ 2 * Real.exp (-(2 * Real.log (q / B))) / 2 := by rw [he]
    _ ≤ w ^ 2 * Real.exp (-t) / 2 := by
      gcongr
    _ ≤ x ^ 2 := hscale
  by_contra! h
  nlinarith [sq_nonneg R, sq_nonneg (B - 2 * R), mul_nonneg (sub_nonneg.mpr hB) hR.le,
    mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hR hx)]

private theorem phiEnvelope_spectral_factor {B q p : ℝ} (hB : 1 ≤ B) (hq : 0 ≤ q)
    (hp : p ≤ 0) :
    (max 1 (q / B)) ^ p ≤ (2 * B) ^ (-p) * (1 + q) ^ p := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hM : 0 < max 1 (q / B) := zero_lt_one.trans_le (le_max_left ..)
  have hle : 1 + q ≤ 2 * B * max 1 (q / B) := by
    have hl : 1 ≤ B * max 1 (q / B) := hB.trans (le_mul_of_one_le_right hBp.le (le_max_left ..))
    have hr : q ≤ B * max 1 (q / B) :=
      (div_le_iff₀ hBp).mp (le_max_right 1 (q / B)) |>.trans_eq (mul_comm _ _)
    linarith
  have hp' : (2 * B * max 1 (q / B)) ^ p ≤ (1 + q) ^ p :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle hp
  rw [Real.mul_rpow (by positivity) hM.le] at hp'
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 2 * B) p)).mpr
    (by simpa only [mul_comm] using hp')
  rw [Real.rpow_neg (show 0 ≤ 2 * B by positivity), mul_comm, ← div_eq_mul_inv]
  exact hh

set_option linter.unusedVariables false in
/-- The radius in the convergence bound may be enlarged by the fixed scale-comparison factor. -/
theorem two_point_fourier_envelope_of_contraction_of_inputs
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
          (flowG L β ^ 2 * chiReal L β ^ 3)
        let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
        DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
        timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
        timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
        |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_stopped_scale_window : ∀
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
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        Summable (fun z => sigmaLaw L β z) ∧
        (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
          volumeBiasedComplex L β (fun _ K =>
            conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
        volumeBiasedComplex L β (fun _ K =>
            conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
          markRayleigh L β θ * (phi L β θ : ℂ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ) := by
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have heε : e ≤ ε := min_le_left _ _
  have he₁ : e ≤ 1 := min_le_right _ _
  let c := 1 - e / 2
  have hc : 0 ≤ c := by dsimp [c]; linarith
  refine ⟨e / 2, by positivity, ?_⟩
  intro κ R a hκ hR ha
  obtain ⟨_, _, _, _, Cw, _, _, _, N, hwindow⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨ρ, hρ, herr⟩ := phiEnvelope_window_error Cw
  let B := max 1 (2 * R)
  have hB₁ : 1 ≤ B := le_max_left ..
  have hB₂ : 2 * R ≤ B := le_max_right ..
  have hBp : 0 < B := zero_lt_one.trans_le hB₁
  let C := max ((2 * B) ^ (2 - e)) (max ((ρ ^ κ)⁻¹) (a * 2 ^ κ))
  have hCfreq : (2 * B) ^ (2 - e) ≤ C := le_max_left ..
  have hCrho : (ρ ^ κ)⁻¹ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCa : a * 2 ^ κ ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hC : 0 < C := (Real.rpow_pos_of_pos (by positivity) _).trans_le hCfreq
  refine ⟨C, hC, max N 1, ?_⟩
  intro L hL T hentry τ _hτ hτ₀ hcontract β hβ ht hT θ
  have hLN : N ≤ L := (le_max_left N 1).trans hL
  have hL₁ : 1 ≤ L := (le_max_right N 1).trans hL
  have hentry_half : entryS0 L / 2 ≤ entryS0 L := by
    dsimp [entryS0]
    linarith [sq_nonneg (entryR L)]
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have windows := hwindow L hLN T hentry
  have hβpos : 0 < (β : ℝ) := by
    have := (windows.2.2 β hβ (hentry_half.trans ht) hT).1
    linarith
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL₁ hβpos hβ'
  let w := fun s : ℝ≥0 => torusFreqNorm θ * corrLength L s
  have hw (s : ℝ≥0) : 0 ≤ w s := by
    dsimp [w, torusFreqNorm, corrLength]
    positivity
  let q := min (w β) (d ^ (-1 / 4 : ℝ))
  have hq : 0 ≤ q := le_min (hw β) (Real.rpow_nonneg hd.le _)
  have hq_w : q ≤ w β := min_le_left _ _
  have hq_d : q ≤ d ^ (-1 / 4 : ℝ) := min_le_right _ _
  have hφ₁ := (phi_bounds hL₁ hβ θ).2.1
  change phi L β θ ≤ C * ((1 + q) ^ (-2 + ε) + d ^ κ)
  have hfreq : (max 1 (q / B)) ^ (-2 + e) ≤ C * (1 + q) ^ (-2 + ε) := calc
    _ ≤ (2 * B) ^ (-(-2 + e)) * (1 + q) ^ (-2 + e) :=
      phiEnvelope_spectral_factor hB₁ hq (by linarith)
    _ ≤ C * (1 + q) ^ (-2 + ε) := by
      rw [show -(-2 + e) = 2 - e by ring]
      exact mul_le_mul hCfreq
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (by positivity) hC.le
  have hfreq_le : C * (1 + q) ^ (-2 + ε) ≤ C * ((1 + q) ^ (-2 + ε) + d ^ κ) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hd.le _)) hC.le
  have hlambda_le : C * d ^ κ ≤ C * ((1 + q) ^ (-2 + ε) + d ^ κ) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le
  -- A coupling bounded away from zero makes the coupling term alone sufficient.
  by_cases hdρ : d < ρ
  swap
  · refine (hφ₁.trans (?_ : 1 ≤ C * d ^ κ)).trans hlambda_le
    have hh := mul_le_mul hCrho
      (Real.rpow_le_rpow hρ.le (le_of_not_gt hdρ) hκ.le)
      (Real.rpow_nonneg hρ.le _) hC.le
    rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ κ).ne'] at hh
  by_cases hqB : q ≤ B
  · have hsmall : max 1 (q / B) = 1 := max_eq_left ((div_le_one hBp).mpr hqB)
    rw [hsmall, Real.one_rpow] at hfreq
    exact hφ₁.trans (hfreq.trans hfreq_le)
  have hBq : B < q := lt_of_not_ge hqB
  have hqpos : 0 < q := hBp.trans hBq
  have hratio : 0 < q / B := div_pos hqpos hBp
  have hM : max 1 (q / B) = q / B := max_eq_right ((le_div_iff₀ hBp).mpr (by simpa using hBq.le))
  let H := 2 * Real.log (q / B)
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (Real.log_nonneg (by rw [← hM]; exact le_max_left ..))
  have hHcap : H ≤ (1 / 2) * Real.log (1 / d) := by
    have hbase : q / B ≤ d ^ (-1 / 4 : ℝ) :=
      (div_le_self hq hB₁).trans hq_d
    have hlog := Real.log_le_log hratio hbase
    rw [Real.log_rpow hd] at hlog
    dsimp [H]
    rw [Real.log_div one_ne_zero hd.ne', Real.log_one]
    linarith
  have hHR : H ≤ 2 * Real.log (max 1 (q / R)) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hratio ?_) (by norm_num)
    exact (div_le_div_of_nonneg_left hq hR (by linarith)).trans (le_max_right ..)
  -- The half-log window contains a point at the exact shortened lookback time.
  have hmid := windows.2.1 β hβ ht hT
  obtain ⟨s₀, hs₀β, hs₀entry, hs₀time⟩ := hmid.2.2.2.2
  have hs₀crit : (s₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hs₀β).trans_lt hβ
  have hs₀β' : (s₀ : ℝ) ≤ β := NNReal.coe_le_coe.mpr hs₀β
  have hs₀T := (Auxiliary774.flowTime_le_of_le hL₁ s₀.coe_nonneg hs₀β' hβ').trans hT
  have hs₀pos : 0 < (s₀ : ℝ) := by
    have := (windows.2.2 s₀ hs₀crit hs₀entry hs₀T).1
    linarith
  obtain ⟨l, hl, hltime⟩ := Auxiliary774.exists_time hL₁ s₀.coe_nonneg hs₀β' hβ'
    (t := flowTime L β - H) (by rw [hs₀time]; exact sub_le_sub_left hHcap _)
    (sub_le_self _ hH)
  have hlpos : 0 < l := hs₀pos.trans_le hl.1
  have hxpos (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) : 0 < x := hlpos.trans_le hx.1
  have hxcrit (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
  have hxtle (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) : flowTime L x ≤ flowTime L β :=
    Auxiliary774.flowTime_le_of_le hL₁ (hxpos x hx).le hx.2 hβ'
  have hxtge (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) : flowTime L β - H ≤ flowTime L x := by
    rw [← hltime]
    exact Auxiliary774.flowTime_le_of_le hL₁ hlpos.le hx.1 (hxcrit x hx)
  have hxentry (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) : entryS0 L / 2 ≤ flowTime L x :=
    hs₀entry.trans (Auxiliary774.flowTime_le_of_le hL₁ s₀.coe_nonneg (hl.1.trans hx.1) (hxcrit x hx))
  have hξ : 0 < xiSqReal L β := by
    have hχ := chiReal_pos hβ'
    simpa [flowS, hχ.ne'] using mul_pos (flowS_pos hL₁ hβpos hβ') hχ
  have hcomp (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) :
      flowLambda L x ≤ 2 * d ∧ R ≤ w x.toNNReal := by
    let s := x.toNNReal
    have hs : (s : ℝ) = x := Real.coe_toNNReal _ (hxpos x hx).le
    have hsb : s ≤ β := NNReal.coe_le_coe.mp (hs.symm ▸ hx.2)
    have hlook : flowTime L β - flowTime L s ≤ H := by
      rw [hs]
      linarith only [hxtge x hx]
    have hcmp := hmid.2.2.2.1 s hsb (hlook.trans hHcap)
    refine ⟨by simpa only [hs] using hcmp.1, ?_⟩
    let delay := flowTime L β - flowTime L s
    have hrel : |xiSqReal L s / (xiSqReal L β * Real.exp (-delay)) - 1| ≤
        Cw * d * Real.log (1 / d) := hcmp.2.2.1
    have hlower : 1 / 2 ≤ xiSqReal L s / (xiSqReal L β * Real.exp (-delay)) := by
      linarith only [(abs_le.mp hrel).1, herr d hd hdρ]
    have hlower' : xiSqReal L β * Real.exp (-delay) / 2 ≤ xiSqReal L s := by
      have hh := (le_div_iff₀ (mul_pos hξ (Real.exp_pos _))).mp hlower
      linarith only [hh]
    apply phiEnvelope_window_frequency hR hB₂ hBq hq_w (hw s) hlook
    simp only [w, mul_pow, corrLength_sq]
    calc
      _ = torusFreqNorm θ ^ 2 * (xiSqReal L β * Real.exp (-delay) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower' (sq_nonneg _)
  let f := fun x : ℝ => phi L x.toNNReal θ
  let speed := fun x : ℝ => flowG L x * chiReal L x
  let rate := fun x : ℝ => (markRayleigh L x.toNNReal θ).re - 1
  have hclock (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) :
      HasDerivAt (flowTime L) (speed x) x := by
    change HasDerivAt (flowTime L) (flowG L x * chiReal L x) x
    rw [← Auxiliary774.deriv_flowTime (hxpos x hx) (hxcrit x hx)]
    exact (Auxiliary774.differentiableAt_flowTime (hxpos x hx) (hxcrit x hx)).hasDerivAt
  have hphiDeriv (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) :
      HasDerivAt f (rate x * f x * speed x) x := by
    let s := x.toNNReal
    have hs : (s : ℝ) = x := Real.coe_toNNReal _ (hxpos x hx).le
    have hsub : (s : ℝ≥0∞) < criticalIntensity L := hxcrit x hx
    -- The first attachment evolution and the real part of the Rayleigh identity.
    have hev := h_fourier_attachment_second_evolution L hL₁ s hsub θ
    have hsig := h_sigma_transform_eq_rayleigh L s hsub θ
    have hre := congrArg Complex.re (hsig.2.1.trans hsig.2.2)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hdiff : DifferentiableWithinAt ℝ f (Ici 0) x := hs ▸ hev.2.2.2.1
    have heq := hev.2.2.2.2.2.1
    change timeDeriv L f (s : ℝ) = (∑' z, (sigmaLaw L s z : ℂ) • mFourier z θ).re - f x at heq
    rw [hre, hs, ← sub_one_mul] at heq
    have hspeed : 0 < speed x :=
      mul_pos (Auxiliary774.flowG_pos' hL₁ (hxpos x hx).le (hxcrit x hx)) (chiReal_pos (hxcrit x hx))
    have hd := (hdiff.differentiableAt (Ici_mem_nhds (hxpos x hx))).hasDerivAt
    rw [timeDeriv_eq f (hxpos x hx).le (hxcrit x hx),
      derivWithin_of_mem_nhds (Ici_mem_nhds (hxpos x hx))] at heq
    exact hd.congr_deriv ((div_eq_iff hspeed.ne').mp heq)
  let A := a * (2 * d) ^ κ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdec (x : ℝ) (hx : x ∈ Icc l (β : ℝ)) (hfx : A ≤ f x) :
      rate x * f x * speed x ≤ -(c * speed x) * f x := by
    let s := x.toNNReal
    have hs : (s : ℝ) = x := Real.coe_toNNReal _ (hxpos x hx).le
    have hsub : (s : ℝ≥0∞) < criticalIntensity L := hxcrit x hx
    have hsb : s ≤ β := NNReal.coe_le_coe.mp (hs.symm ▸ hx.2)
    have hsentry : entryS0 L / 2 ≤ flowTime L s := hs ▸ hxentry x hx
    have hslook : flowTime L β - 2 * Real.log (max 1 (q / R)) ≤ flowTime L s := by
      rw [hs]
      linarith only [hxtge x hx, hHR]
    have hlambda : flowLambda L s ≤ 2 * d := hs ▸ (hcomp x hx).1
    have hlambda_pos : 0 < flowLambda L s := hs ▸ flowLambda_pos hL₁ (hxpos x hx) (hxcrit x hx)
    have hsφ : a * flowLambda L s ^ κ ≤ phi L s θ :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlambda_pos.le hlambda hκ.le) ha.le).trans hfx
    have hray := hcontract β hβ ht hT θ s hsb hsentry hslook (hcomp x hx).2 hsφ
    have hrate : rate x ≤ -c := by
      have h := (Complex.re_le_norm (markRayleigh L s θ)).trans (hray.trans hτ₀)
      dsimp [rate, c]
      linarith only [h]
    have hfx₀ : 0 ≤ f x := (phi_bounds hL₁ hsub θ).1
    have hspeed : 0 ≤ speed x :=
      mul_nonneg (flowG_nonneg (hxcrit x hx)) (chiReal_pos (hxcrit x hx)).le
    calc
      _ ≤ -c * f x * speed x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hfx₀) hspeed
      _ = _ := by ring
  have hl₁ : f l ≤ 1 :=
    (phi_bounds hL₁ (hxcrit l (left_mem_Icc.mpr hl.2)) θ).2.1
  have hdecay := phiEnvelope_last_interval hl.2 hA hc hl₁ hxtle hphiDeriv hclock hdec
  rw [show flowTime L β - flowTime L l = H by linarith only [hltime]] at hdecay
  have hexp : Real.exp (-c * H) = (max 1 (q / B)) ^ (-2 + e) := by
    rw [hM, Real.rpow_def_of_pos hratio]
    congr 1
    dsimp [c, H]
    ring
  have hA_le : A ≤ C * d ^ κ := by
    dsimp [A]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg hd.le _)
  have hfinal : phi L β θ ≤ max A (Real.exp (-c * H)) := by
    simpa only [f, Real.toNNReal_coe] using hdecay
  exact hfinal.trans (max_le (hA_le.trans hlambda_le) (hexp.le.trans (hfreq.trans hfreq_le)))

end Z6

end
