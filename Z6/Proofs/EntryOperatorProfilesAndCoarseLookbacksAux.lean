module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import all Z6.Proofs.EntryOperatorCommonBoundaryMass
import all Z6.Proofs.EntryCoarseSquareStopCloses
import all Z6.Proofs.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Proofs.EntryFirstMergerLoss
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Assembly.ContactOperatorBoundaryForm
import all Z6.Proofs.EntryCalibratedScalarForcingsAux
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import all Z6.Proofs.FourierVarianceThresholds

/-! # Estimates for the early operator and square diagram -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary622

private abbrev Freq := UnitAddTorus (Fin 6)
private abbrev Site := Fin 6 → ℤ
private noncomputable abbrev Bhat (L : ℕ) (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
private noncomputable abbrev Jhat := Auxiliary1343.symbol
private noncomputable abbrev gap := Auxiliary1343.gap

private theorem norm_gap {L : ℕ} (hL : 1 ≤ L) (θ : Freq) :
    ‖Jhat L θ - 1‖ ^ 2 ≤ 2 * gap L θ := by
  have hj : ‖Jhat L θ‖ ≤ 1 := Auxiliary214.norm_Jhat_le hL θ
  have hj' := pow_le_pow_left₀ (norm_nonneg _) hj 2
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, map_one, mul_one,
    ← Complex.sq_norm]
  change _ ≤ 2 * (1 - (Jhat L θ).re)
  linarith

private theorem j_inv_le_chi {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : 2 * entryR L ≤ flowTime L b) :
    (entryJ L)⁻¹ ^ 2 ≤ chiReal L b := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [← Real.log_le_log_iff (pow_pos (inv_pos.mpr (entryJ_pos hL)) 2) hχ, Real.log_pow]
  rw [flowTime, entryR] at ht
  push_cast
  linarith

private theorem range_pow_le_inv_j (L : ℕ) :
    (L : ℝ) ^ 6 ≤ (entryJ L)⁻¹ := by
  rw [entryJ, inv_inv, rangeCount_cast]
  have hl : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  calc
    (L : ℝ) ^ 6 ≤ (2 * (L : ℝ)) ^ 6 := by gcongr; linarith
    _ ≤ _ := by
      have h : 0 ≤ 6 * (2 * (L : ℝ)) ^ 5 + 15 * (2 * (L : ℝ)) ^ 4 +
          20 * (2 * (L : ℝ)) ^ 3 + 15 * (2 * (L : ℝ)) ^ 2 + 6 * (2 * (L : ℝ)) := by
        positivity
      linear_combination h

private theorem scale_estimates {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {q Q : ℝ}
    (hlow : q * (L : ℝ) ^ 2 ≤ entryQJ L)
    (hhigh : entryQJ L ≤ Q * (L : ℝ) ^ 2)
    (hclose : |flowS L b / entryQJ L - 1| ≤ 1 / 2) :
    q / 2 * (L : ℝ) ^ 2 * chiReal L b ≤ corrLength L b ^ 2 ∧
    corrLength L b ^ 2 ≤ 2 * Q * (L : ℝ) ^ 2 * chiReal L b := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hq' := Auxiliary521.entryQJ_pos hL
  have h₁ : 1 / 2 * entryQJ L ≤ flowS L b := by
    rw [← le_div_iff₀ hq']
    linarith [(abs_le.mp hclose).1]
  have h₂ : flowS L b ≤ 2 * entryQJ L := by
    rw [← div_le_iff₀ hq']
    linarith [(abs_le.mp hclose).2]
  have hs : corrLength L b ^ 2 = flowS L b * chiReal L b := by
    rw [corrLength_sq, flowS, div_mul_cancel₀ _ hχ.ne']
  rw [hs]
  constructor <;> apply mul_le_mul_of_nonneg_right _ hχ.le
  · nlinarith [mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · linarith

private theorem boundary_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : 2 * entryR L ≤ flowTime L b)
    {A q : ℝ} (hA : 0 < A) (hq : 0 < q)
    (hscale : q ≤ entryJ L * entryQJ L ^ 3)
    (hG : 1 / 2 ≤ flowG L b)
    (hweak : latticeWeakNorm L b (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)) ≤ ENNReal.ofReal A)
    (hS : |flowS L b / entryQJ L - 1| ≤ 1 / 2) :
    boundaryMass L b ≤ ENNReal.ofReal
      (8 * ((1 + 2 ^ (7 / 5 : ℝ)) ^ 5 *
        max 1 ((7 / 5 * (5 / 2 + A ^ (3 / 2 : ℝ) * 10)) ^ 5 * (8 / q) ^ 2)) *
        entryJ L ^ 2) := by
  let D : ℝ := 7 / 5 * (5 / 2 + A ^ (3 / 2 : ℝ) * 10)
  let M : ℝ := (1 + 2 ^ (7 / 5 : ℝ)) ^ 5 * max 1 (D ^ 5 * (8 / q) ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := by unfold M; positivity
  have hj := entryJ_pos hL
  have hβ : (b : ℝ) ≤ 2 := by
    refine (beta_le_flowB hL hb).trans ?_
    rw [flowB, div_le_iff₀ (by linarith : 0 < flowG L b)]
    have hV := Real.sqrt_le_sqrt (Auxiliary521.flowV_le_one hb)
    rw [Real.sqrt_one] at hV
    linarith
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hjχ : 1 ≤ entryJ L ^ 2 * chiReal L b := by
    rw [mul_comm, ← inv_le_iff_one_le_mul₀ (by positivity : 0 < entryJ L ^ 2), ← inv_pow]
    exact j_inv_le_chi hL hb ht
  have hs : 1 / 2 * entryQJ L ≤ flowS L b := by
    rw [← le_div_iff₀ (Auxiliary521.entryQJ_pos hL)]
    linarith [(abs_le.mp hS).1]
  have he : corrLength L b ^ 6 = (flowS L b * chiReal L b) ^ 3 := by
    rw [flowS, div_mul_cancel₀ _ hχ.ne', ← corrLength_sq, ← pow_mul]
  have hSpos : 0 < flowS L b := (mul_pos (by norm_num) (Auxiliary521.entryQJ_pos hL)).trans_le hs
  have hx : 0 < corrLength L b ^ 6 := by rw [he]; positivity
  have hscale' : q * chiReal L b ^ 3 ≤ 8 * entryJ L * corrLength L b ^ 6 := by
    rw [he]
    calc
      _ ≤ entryJ L * entryQJ L ^ 3 * chiReal L b ^ 3 := by gcongr
      _ = 8 * entryJ L * (1 / 2 * entryQJ L * chiReal L b) ^ 3 := by ring
      _ ≤ _ := by gcongr; exact mul_nonneg (mul_nonneg (by norm_num) (Auxiliary521.entryQJ_pos hL).le) hχ.le
  have hform := contact_operator_boundary_form hL hb 0 (fun _ => 0)
    (by simp) (Auxiliary257.vb_lt_top hb _ 0 ENNReal.zero_ne_top (by simp))
  refine (Auxiliary1338.raw_bound hb hform.2.2.2.2.2.2 (fun z =>
    (entry_marked_two_point_tree_bounds hb z).1)).trans ?_
  apply Auxiliary1338.normalize hb hχ hG hβ hM
  exact (Auxiliary1338.first_edge_bound hβ (Auxiliary1338.scaled_bound hL hb hχ _ hx hA hweak)).trans
    (ENNReal.ofReal_le_ofReal (Auxiliary1338.unscale hD hq hj hχ hx hjχ hscale'))

private theorem profile_integral {ξ p : ℝ} (hξ : 0 < ξ) (hp : 6 < p) :
    (∫ θ, Auxiliary344.profile ξ (2 - p) θ) ≤ (2 / (p / 6 - 1)) ^ 6 / ξ ^ 6 := by
  have hc := Auxiliary344.continuous_profile ξ (2 - p) hξ.le
  have hn := Auxiliary344.profile_nonneg ξ (2 - p) hξ.le
  have h := Auxiliary344.profile_norm ξ (2 - p) 1 hξ one_pos (by linarith)
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
    lintegral_congr (fun θ => Real.eNorm_eq_ofReal (hn θ)),
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (Eventually.of_forall hn)] at h
  have hp' : 0 < p / 6 - 1 := by linarith
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  convert h using 2
  rw [one_mul, show 2 - (2 - p) = p by ring, div_one, div_one, Real.rpow_neg hξ.le,
    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]

private theorem low_envelope {L : ℕ} {b : ℝ≥0} {θ : Freq} {A m ξ : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hm₁ : m ≤ 1) (hξ : 0 ≤ ξ)
    (hd : m * (torusFreqNorm θ * ξ) ^ 2 ≤ chiReal L b * gap L θ)
    (hφ : phi L b θ ≤ A / (1 + chiReal L b * gap L θ)) :
    phi L b θ ≤ (2 * A / m) / (1 + torusFreqNorm θ * ξ) ^ 2 := by
  have hθ : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hw : 0 ≤ torusFreqNorm θ * ξ := mul_nonneg hθ hξ
  have hd' : 0 < 1 + chiReal L b * gap L θ := by
    linarith [mul_nonneg hm.le (sq_nonneg (torusFreqNorm θ * ξ))]
  refine hφ.trans ?_
  rw [div_le_div_iff₀ hd' (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have hl : m * (1 + torusFreqNorm θ * ξ) ^ 2 ≤ 2 * (1 + chiReal L b * gap L θ) := by
    nlinarith [mul_nonneg hm.le (sq_nonneg (1 - torusFreqNorm θ * ξ))]
  calc
    _ = A * (m * (1 + torusFreqNorm θ * ξ) ^ 2) := by ring
    _ ≤ A * (2 * (1 + chiReal L b * gap L θ)) := mul_le_mul_of_nonneg_left hl hA.le
    _ = _ := by ring

private theorem high_envelope {L : ℕ} {b : ℝ≥0} {θ : Freq} {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hχ : 0 < chiReal L b) (hd : c ≤ gap L θ)
    (hφ : phi L b θ ≤ A / (1 + chiReal L b * gap L θ)) :
    phi L b θ ≤ (A / c) / chiReal L b := by
  rw [div_div, mul_comm c]
  exact hφ.trans (div_le_div_of_nonneg_left hA.le (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hd hχ.le]))

private theorem square_tail {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : 2 * entryR L ≤ flowTime L b)
    {A c Q m radius Ω : ℝ} (hA : 0 < A) (hc : 0 < c) (hQ : 0 < Q)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hΩ : 0 < Ω)
    (hξ : 0 < corrLength L b)
    (hξupper : corrLength L b ^ 2 ≤ Q * (L : ℝ) ^ 2 * chiReal L b)
    (hmQ : m * Q ≤ c)
    (hlow : ∀ θ, torusFreqNorm θ ≤ radius / L →
      c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ gap L θ)
    (hhigh : ∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ gap L θ)
    (henv : ∀ θ, phi L b θ ≤ A / (1 + chiReal L b * gap L θ)) :
    (∫⁻ θ in {θ | Ω ≤ torusFreqNorm θ * corrLength L b},
      ENNReal.ofReal (phi L b θ ^ 4) ∂nuMeasure L b) ≤
      ENNReal.ofReal (((2 * A / m) ^ 4 * 12 ^ 6) / Ω + (A / c) ^ 4 * Q ^ 3 * entryJ L) := by
  let ξ := corrLength L b
  let χ := chiReal L b
  let D := 2 * A / m
  let E := (A / c) ^ 4 / χ ^ 4
  let U : Set Freq := {θ | Ω ≤ torusFreqNorm θ * ξ}
  let g (θ : Freq) : ℝ := D ^ 4 / Ω * Auxiliary344.profile ξ (-5) θ + E
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have hj := entryJ_pos hL
  have hgn (θ : Freq) : 0 ≤ g θ := by
    have := Auxiliary344.profile_nonneg ξ (-5) hξ.le θ
    dsimp [g, E]
    positivity
  have hle (θ : Freq) (hθ : θ ∈ U) : phi L b θ ^ 4 ≤ g θ := by
    by_cases hθ' : torusFreqNorm θ ≤ radius / L
    · have hd : m * (torusFreqNorm θ * ξ) ^ 2 ≤ χ * gap L θ := by
        rw [mul_pow]
        calc
          _ ≤ m * torusFreqNorm θ ^ 2 * (Q * (L : ℝ) ^ 2 * χ) := by
            rw [mul_assoc m]; gcongr
          _ = χ * ((m * Q) * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((by gcongr : (m * Q) * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤
              c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2).trans (hlow θ hθ')) hχ.le
      have he := low_envelope hA hm hm₁ hξ.le hd (henv θ)
      have hn : 0 ≤ torusFreqNorm θ * ξ := (le_of_lt hΩ).trans hθ
      have hp := Auxiliary344.radial_le_profile ξ (-5) hξ.le (by norm_num) θ
      rw [show (-2 : ℝ) + -5 = -((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast] at hp
      calc
        _ ≤ (D / (1 + torusFreqNorm θ * ξ) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (phi_bounds hL hb θ).1 he 4
        _ = D ^ 4 / (1 + torusFreqNorm θ * ξ) * ((1 + torusFreqNorm θ * ξ) ^ 7)⁻¹ := by
          rw [div_pow, ← pow_mul]
          field_simp
        _ ≤ D ^ 4 / Ω * Auxiliary344.profile ξ (-5) θ := by
          gcongr
          exact hθ.trans (le_add_of_nonneg_left zero_le_one)
        _ ≤ _ := le_add_of_nonneg_right (by dsimp [E]; positivity)
    · have he := high_envelope hA hc hχ (hhigh θ (le_of_not_ge hθ')) (henv θ)
      have hp : phi L b θ ^ 4 ≤ E := by
        rw [show E = ((A / c) / χ) ^ 4 by simp only [E, div_pow]]
        exact pow_le_pow_left₀ (phi_bounds hL hb θ).1 he 4
      exact hp.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (Auxiliary344.profile_nonneg ξ (-5) hξ.le θ)))
  have hcont : Continuous g := (continuous_const.mul
    (Auxiliary344.continuous_profile ξ (-5) hξ.le)).add continuous_const
  have hin : Integrable g (nuMeasure L b) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : (∫ θ, Auxiliary344.profile ξ (-5) θ) ≤ (12 : ℝ) ^ 6 / ξ ^ 6 := by
    simpa only [show (2 : ℝ) - 7 = -5 by norm_num, show (2 : ℝ) / (7 / 6 - 1) = 12 by norm_num]
      using profile_integral hξ (p := 7) (by norm_num)
  have he : ξ ^ 6 * E ≤ (A / c) ^ 4 * Q ^ 3 * entryJ L := by
    have hpow := pow_le_pow_left₀ (sq_nonneg ξ) hξupper 3
    rw [← pow_mul] at hpow
    have hjχ := j_inv_le_chi hL hb ht
    have hratio : (L : ℝ) ^ 6 / χ ≤ entryJ L := by
      rw [div_le_iff₀ hχ]
      calc
        _ ≤ (entryJ L)⁻¹ := range_pow_le_inv_j L
        _ ≤ _ := by
          rw [mul_comm, ← div_le_iff₀ hj, div_eq_mul_inv, ← sq]
          exact hjχ
    calc
      _ ≤ (Q * (L : ℝ) ^ 2 * χ) ^ 3 * E := by gcongr
      _ = (A / c) ^ 4 * Q ^ 3 * ((L : ℝ) ^ 6 / χ) := by dsimp [E]; field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal (g θ) ∂nuMeasure L b :=
      (setLIntegral_mono hcont.measurable.ennreal_ofReal
        (fun θ hθ => ENNReal.ofReal_le_ofReal (hle θ hθ))).trans
        (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal (∫ θ, g θ ∂nuMeasure L b) :=
      (ofReal_integral_eq_lintegral_ofReal hin (Eventually.of_forall hgn)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [nuMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
      have h1 : Integrable (fun θ : Freq => D ^ 4 / Ω * Auxiliary344.profile ξ (-5) θ) :=
        ((Auxiliary344.continuous_profile ξ (-5) hξ.le).integrable_of_hasCompactSupport
          (.of_compactSpace _)).const_mul _
      have h2 : Integrable (fun _ : Freq => E) := integrable_const _
      change ξ ^ 6 * (∫ θ : Freq, ((fun θ => D ^ 4 / Ω * Auxiliary344.profile ξ (-5) θ) +
        (fun _ => E) : Freq → ℝ) θ) ≤ _
      simp only [Pi.add_apply]
      rw [integral_add h1 h2,
        integral_const_mul, integral_const, probReal_univ, one_smul, mul_add]
      refine add_le_add ?_ he
      calc
        _ ≤ ξ ^ 6 * (D ^ 4 / Ω * (12 ^ 6 / ξ ^ 6)) := by gcongr
        _ = _ := by dsimp [D]; field_simp; exact div_self hξ.ne'

private theorem cubic_transform {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {g : Freq → ℝ} (hg : Integrable g)
    (h : ∀ θ, ‖Jhat L θ‖ * (chiReal L b * phi L b θ) ^ 3 ≤ g θ) :
    let τ := twoPoint L b
    let J := fun z => ENNReal.ofReal (interaction L z)
    (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z) ≤ ENNReal.ofReal (∫ θ, g θ) := by
  intro τ J
  have ht : (∑' z, τ z) ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hb).ne
  have hj : (∑' z, J z) ≠ ⊤ := by rw [Auxiliary513.interaction_mass hL]; simp
  have h2 : (∑' z, (τ ⋆ᵣ₊ τ) z) ≠ ⊤ := by
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top ht ht
  have h3 : (∑' z, (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z) ≠ ⊤ := by
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top ht h2
  have hk : (∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z) ≠ ⊤ := by
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top hj h3
  refine Auxiliary1050.invert hk hg (fun θ => ?_)
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have htθ : (∑' z, (τ z).toReal * mFourier z θ) = ((chiReal L b * phi L b θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← phiHat_eq_ofReal_phi]
    unfold phiHat
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [τ, normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]
  have hjθ : (∑' z, (J z).toReal * mFourier z θ) = Jhat L θ := by
    simp only [J, Jhat, Auxiliary1343.symbol, ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)]
  rw [Auxiliary1050.transform_mul hj h3, Auxiliary1050.transform_mul ht h2, Auxiliary1050.transform_mul ht ht, htθ, hjθ]
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hχ.le (phi_bounds hL hb θ).1)]
  convert h θ using 1
  ring

private theorem inv_range_pow {L : ℕ} (hL : 1 ≤ L) :
    ((L : ℝ) ^ 6)⁻¹ ≤ 729 * entryJ L := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L : ℝ) ^ 6 := pow_pos (zero_lt_one.trans_le hl) _
  have hcount : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  rw [entryJ, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hcount, one_mul, rangeCount_cast]
  calc
    _ ≤ (2 * (L : ℝ) + 1) ^ 6 := sub_le_self _ zero_le_one
    _ ≤ (3 * (L : ℝ)) ^ 6 := by gcongr; linarith
    _ = _ := by ring

private theorem flow_defect {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : flowTime L b ≤ entryS0 L)
    {A c radius N : ℝ} (hA : 0 < A) (hc : 0 < c) (hr : 0 < radius) (hN : 0 < N)
    (hJi : Integrable (fun θ => ‖Jhat L θ‖))
    (hJ : (∫ θ, ‖Jhat L θ‖) ≤ N * entryJ L * entryR L ^ 6)
    (hlow : ∀ θ, torusFreqNorm θ ≤ radius / L →
      c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ gap L θ)
    (hhigh : ∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ gap L θ)
    (henv : ∀ θ, phi L b θ ≤ A / (1 + chiReal L b * gap L θ)) :
    0 ≤ 1 - flowG L b ∧ 1 - flowG L b ≤
      ((2 * A / min 1 c) ^ 3 * ((1 + radius) * Real.exp 1) * 12 ^ 6 * 729 +
          (A / c) ^ 3 * N) * entryJ L * entryR L ^ 12 := by
  let χ := chiReal L b
  let R := entryR L
  let a := (L : ℝ) * Real.sqrt χ
  let δ : ℝ := (R ^ 2)⁻¹
  let M : ℝ := (2 * A / min 1 c) ^ 3 * ((1 + radius) * Real.exp 1)
  let g (θ : Freq) := (M * χ ^ 3) * Auxiliary344.profile a (2 - (6 + δ)) θ + (A / c) ^ 3 * ‖Jhat L θ‖
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have hχ₁ : 1 ≤ χ := one_le_chiReal (by simpa using hb)
  have hR : 1 ≤ R := one_le_entryR hL
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hM : 0 < M := by dsimp [M]; positivity
  have hπ : χ ^ δ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hχ, Real.exp_le_exp]
    change Real.log χ ≤ R ^ 2 at ht
    rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    simpa using ht
  have hdom (θ : Freq) : ‖Jhat L θ‖ * (χ * phi L b θ) ^ 3 ≤ g θ := by
    have hp := (phi_bounds hL hb θ).1
    by_cases hk : torusFreqNorm θ ≤ radius / L
    · let x := torusFreqNorm θ * a
      have hx : 0 ≤ x := by dsimp [x, torusFreqNorm]; positivity
      have hd : min 1 c * x ^ 2 ≤ χ * gap L θ := by
        dsimp [x, a]
        simp only [mul_pow, Real.sq_sqrt hχ.le]
        calc
          _ = χ * (min 1 c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((by gcongr; exact min_le_right 1 c :
              min 1 c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤
              c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2).trans (hlow θ hk)) hχ.le
      have hφ := low_envelope hA (lt_min one_pos hc) (min_le_left _ _) ha.le hd (henv θ)
      have hx' : x ≤ radius * χ := by
        have hx₀ := (le_div_iff₀ hl).mp hk
        have hs : Real.sqrt χ ≤ χ := (Real.sqrt_le_self_iff).mpr (Or.inr hχ₁)
        calc
          x = (torusFreqNorm θ * L) * Real.sqrt χ := by dsimp [x, a]; ring
          _ ≤ radius * Real.sqrt χ := by gcongr
          _ ≤ _ := by gcongr
      have hxδ : (1 + x) ^ δ ≤ (1 + radius) * Real.exp 1 := by
        calc
          _ ≤ ((1 + radius) * χ) ^ δ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
          _ = (1 + radius) ^ δ * χ ^ δ := Real.mul_rpow (by positivity) hχ.le
          _ ≤ _ := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ₁).trans_eq (Real.rpow_one _)
      have hrad := Auxiliary344.radial_le_profile a (2 - (6 + δ)) ha.le (by linarith) θ
      have he : ((1 + x) ^ 6)⁻¹ ≤
          ((1 + radius) * Real.exp 1) * Auxiliary344.profile a (2 - (6 + δ)) θ := by
        calc
          _ = (1 + x) ^ δ * (1 + x) ^ (-(6 + δ)) := by
            rw [← Real.rpow_add (by positivity), show δ + -(6 + δ) = -((6 : ℕ) : ℝ) by ring,
              Real.rpow_neg (by positivity), Real.rpow_natCast]
          _ ≤ _ := by
            gcongr
            simpa only [show -2 + (2 - (6 + δ)) = -(6 + δ) by ring, x] using hrad
      calc
        _ ≤ (χ * phi L b θ) ^ 3 :=
          mul_le_of_le_one_left (by positivity) (Auxiliary214.norm_Jhat_le hL θ)
        _ ≤ (χ * ((2 * A / min 1 c) / (1 + x) ^ 2)) ^ 3 := by gcongr
        _ = (2 * A / min 1 c) ^ 3 * χ ^ 3 * ((1 + x) ^ 6)⁻¹ := by
          rw [mul_pow, div_pow, ← pow_mul]; ring
        _ ≤ (M * χ ^ 3) * Auxiliary344.profile a (2 - (6 + δ)) θ := by
          apply (mul_le_mul_of_nonneg_left he (by positivity :
            0 ≤ (2 * A / min 1 c) ^ 3 * χ ^ 3)).trans_eq
          dsimp [M]; ring
        _ ≤ g θ := le_add_of_nonneg_right (by positivity)
    · have hφ := high_envelope hA hc hχ (hhigh θ (le_of_not_ge hk)) (henv θ)
      have hm : χ * phi L b θ ≤ A / c := by
        exact (mul_le_mul_of_nonneg_left hφ hχ.le).trans_eq (by rw [mul_comm, div_mul_cancel₀ _ hχ.ne'])
      exact (by gcongr : ‖Jhat L θ‖ * (χ * phi L b θ) ^ 3 ≤
        ‖Jhat L θ‖ * (A / c) ^ 3).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_left (mul_nonneg (by positivity)
          (Auxiliary344.profile_nonneg a _ ha.le θ)))
  have hprof : Integrable (Auxiliary344.profile a (2 - (6 + δ))) :=
    (Auxiliary344.continuous_profile a (2 - (6 + δ)) ha.le)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgi : Integrable g := (hprof.const_mul _).add (hJi.const_mul _)
  have hkernel := cubic_transform hL hb hgi hdom
  have hterm := (le_iSup (fun z => (Auxiliary523.JE L ⋆ᵣ₊
    (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z) 0).trans hkernel
  obtain ⟨hn, hdef⟩ := Auxiliary1318.mass_deficit hL hb (fun _ h => entry_first_merger_loss h)
    (hterm.trans_lt ENNReal.ofReal_lt_top)
  have hbnd : 0 ≤ (M * 12 ^ 6 * 729 + (A / c) ^ 3 * N) * entryJ L * R ^ 12 := by
    have := entryJ_pos hL
    positivity
  refine ⟨hn, (ENNReal.ofReal_le_ofReal_iff hbnd).mp ?_⟩
  refine hdef.trans (hterm.trans (ENNReal.ofReal_le_ofReal ?_))
  have hi := profile_integral ha (p := 6 + δ) (by linarith)
  rw [show 2 / ((6 + δ) / 6 - 1) = 12 * R ^ 2 by dsimp [δ]; field_simp; ring] at hi
  have ha6 : a ^ 6 = (L : ℝ) ^ 6 * χ ^ 3 := by
    dsimp only [a]
    rw [mul_pow, show Real.sqrt χ ^ 6 = χ ^ 3 by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hχ.le]]
  have hr6 : R ^ 6 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
  change (∫ θ : Freq, ((fun θ => (M * χ ^ 3) * Auxiliary344.profile a (2 - (6 + δ)) θ) +
    (fun θ => (A / c) ^ 3 * ‖Jhat L θ‖) : Freq → ℝ) θ) ≤ _
  simp only [Pi.add_apply]
  rw [integral_add (hprof.const_mul _) (hJi.const_mul _), integral_const_mul, integral_const_mul]
  calc
    _ ≤ (M * χ ^ 3) * ((12 * R ^ 2) ^ 6 / a ^ 6) +
        (A / c) ^ 3 * (N * entryJ L * R ^ 6) := by gcongr
    _ = M * 12 ^ 6 * R ^ 12 * ((L : ℝ) ^ 6)⁻¹ +
        (A / c) ^ 3 * (N * entryJ L * R ^ 6) := by rw [ha6]; field_simp
    _ ≤ M * 12 ^ 6 * R ^ 12 * (729 * entryJ L) +
        (A / c) ^ 3 * (N * entryJ L * R ^ 12) := by
      gcongr
      · exact inv_range_pow hL
      · exact mul_nonneg hN.le (entryJ_pos hL).le
    _ = _ := by dsimp [M, R]; ring

private abbrev Mark := Set Site → ℂ

private noncomputable def size (L : ℕ) (b : ℝ≥0) (f : Mark) : ℝ≥0∞ :=
  Auxiliary265.nsq L b f ^ (1 / 2 : ℝ)

private theorem size_add {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f g : Mark) : size L b (f + g) ≤ size L b f + size L b g := by
  let μ := (susceptibility L b)⁻¹ • (percolationMeasure L b).withDensity
    (fun ω => ((cluster ω 0).encard : ℝ≥0∞))
  have hs (u : Mark) : size L b u = eLpNorm (fun ω => u (cluster ω 0)) 2 μ := by
    have hm : AEStronglyMeasurable (fun ω => u (cluster ω 0)) μ :=
      (Auxiliary265.aestronglyMeasurable_comp_cluster hb u).mono_ac
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))
    rw [size, Auxiliary265.nsq, Auxiliary853.volumeBiased_eq_lintegral hb,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
      ENNReal.toReal_ofNat]
    simp only [eNorm_eq_nnNorm, ENNReal.rpow_two]
    rfl
  rw [hs, hs, hs]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem size_smul {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (c : ℂ) (f : Mark) : size L b (c • f) = ENNReal.ofReal ‖c‖ * size L b f := by
  unfold size
  rw [show c • f = (fun A => c * f A) from rfl, Auxiliary265.nsq_const_mul hb,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ofReal_norm]
  rfl

private theorem projection_size {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (hp : 0 < phi L b θ) (f : Mark) (hf : size L b f ≤ 1) :
    size L b (markProjection L b θ f) ≤ 1 := by
  let u := normalizedMark L b θ
  have hu : Auxiliary265.nsq L b u = 1 := Auxiliary265.nsq_normalizedMark hb θ hp
  have hf' : Auxiliary265.nsq L b f ≤ 1 := by
    have hf'' : Auxiliary265.nsq L b f ^ (1 / 2 : ℝ) ≤ (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      simpa only [ENNReal.one_rpow, size] using hf
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hf''
  have hinner := Auxiliary265.norm_inner_le hb (show Auxiliary265.nsq L b u ≠ ⊤ by simp [hu])
    (ne_top_of_le_ne_top ENNReal.one_ne_top hf')
  have hh : (Auxiliary265.nsq L b f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hf'
  rw [hu, ENNReal.toReal_one, Real.one_rpow, one_mul] at hinner
  change size L b ((clusterInner L b u f) • u) ≤ 1
  rw [size_smul hb, show size L b u = 1 by simp [size, hu], mul_one, ENNReal.ofReal_le_one]
  exact hinner.trans (Real.rpow_le_one ENNReal.toReal_nonneg hh (by norm_num))

private theorem change_rank {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (hp : 0 < phi L b θ) {F : Mark → Mark} {a a' : ℂ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : ‖a - a'‖ ≤ v)
    (h : F22.clusterOperatorNorm L b θ (fun f => F f - a • markProjection L b θ f) ≤
      ENNReal.ofReal u) :
    F22.clusterOperatorNorm L b θ (fun f => F f - a' • markProjection L b θ f) ≤
      ENNReal.ofReal (u + v) := by
  refine iSup_le fun f => iSup_le fun hf => ?_
  let p := markProjection L b θ f.1
  have he : size L b (F f.1 - a • p) ≤ ENNReal.ofReal u := by
    refine le_trans ?_ h
    unfold F22.clusterOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le hf (by rfl))
  have hp' := projection_size hb θ hp f.1 hf
  have hmul : size L b ((a - a') • p) ≤ ENNReal.ofReal v := by
    rw [size_smul hb]
    exact (mul_le_of_le_one_right' hp').trans (ENNReal.ofReal_le_ofReal hv)
  have hadd : F f.1 - a' • p = (F f.1 - a • p) + (a - a') • p := by
    ext A
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change size L b (F f.1 - a' • p) ≤ _
  rw [hadd, ENNReal.ofReal_add hu ((norm_nonneg _).trans hv)]
  exact (size_add hb _ _).trans (add_le_add he hmul)

private theorem rpow_nat {x : ℝ} (hx : 0 ≤ x) (p : ℝ) (n : ℕ) :
    (x ^ p) ^ n = x ^ (p * (n : ℝ)) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

private theorem omega_bounds {j : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1) :
    1 ≤ j ^ (-(1 / 128 : ℝ)) ∧ (j ^ (-(1 / 128 : ℝ))) ^ 2 ≤ j⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_zero j]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)
  · rw [rpow_nat hj.le, ← Real.rpow_neg_one j]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)

private theorem near_walk_scale {L : ℕ} {b : ℝ≥0} {θ : Freq} {q : ℝ} (hq : 0 < q)
    {j Ω : ℝ} (hj : 0 < j) (hΩ' : Ω ^ 2 ≤ j⁻¹)
    (hχ : j⁻¹ ^ 2 ≤ chiReal L b)
    (hξ : q / 2 * (L : ℝ) ^ 2 * chiReal L b ≤ corrLength L b ^ 2)
    (hw₀ : 0 ≤ torusFreqNorm θ * corrLength L b)
    (hw : torusFreqNorm θ * corrLength L b ≤ 2 * Ω) :
    (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ (8 / q) * j := by
  have h := (mul_le_mul_of_nonneg_left hξ (sq_nonneg (torusFreqNorm θ))).trans
    (by rw [← mul_pow] : torusFreqNorm θ ^ 2 * corrLength L b ^ 2 ≤
      (torusFreqNorm θ * corrLength L b) ^ 2)
  have h' := h.trans ((pow_le_pow_left₀ hw₀ hw 2).trans
    (by rw [mul_pow]; norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr :
      (2 * Ω) ^ 2 ≤ 4 * j⁻¹))
  have h'' : (q / 2) * ((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) * (j⁻¹ ^ 2) ≤ 4 * j⁻¹ := by
    calc
      _ ≤ (q / 2) * ((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) * chiReal L b := by gcongr
      _ = torusFreqNorm θ ^ 2 * (q / 2 * (L : ℝ) ^ 2 * chiReal L b) := by ring
      _ ≤ _ := h'
  rw [← le_div_iff₀ (by positivity : 0 < j⁻¹ ^ 2), ← le_div_iff₀' (by positivity : 0 < q / 2)] at h''
  convert h'' using 1
  field_simp
  ring

private theorem psi_formula (L : ℕ) (b : ℝ≥0) (θ : Freq) :
    F22.psiAtFrequency L b θ = 1 / (1 + (torusFreqNorm θ * corrLength L b) ^ 2 / 12) := by
  unfold F22.psiAtFrequency profilePsi
  let w := torusFreqNorm θ * corrLength L b
  have hn : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) : EuclideanSpace ℝ (Fin 6))‖ = ‖w‖ :=
    PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 w
  change 1 / (1 + ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) :
    EuclideanSpace ℝ (Fin 6))‖ ^ 2 / 12) = 1 / (1 + w ^ 2 / 12)
  rw [hn, Real.norm_eq_abs, sq_abs]

private theorem reciprocal_error {p w : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    |p - 1 / (1 + w ^ 2 / 12)| ≤ |p⁻¹ - 1 - w ^ 2 / 12| := by
  let D : ℝ := 1 + w ^ 2 / 12
  have hd : 0 < D := by dsimp [D]; positivity
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  have hid : p - 1 / D = -(p⁻¹ - 1 - w ^ 2 / 12) * (p / D) := by
    field_simp
    dsimp [D]
    field_simp
    ring
  change |p - 1 / D| ≤ _
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hp.le hd.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hd).mpr (hp₁.trans hD))

private noncomputable def rawWeight (L : ℕ) (b : ℝ≥0) (θ : Freq) : ℂ :=
  Jhat L θ ^ 2 * ((phi L b θ ^ 2 / flowG L b ^ 2 : ℝ) : ℂ)

private theorem raw_weight_norm {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (θ : Freq) :
    ‖rawWeight L b θ‖ ≤ phi L b θ ^ 2 / flowG L b ^ 2 := by
  rw [rawWeight, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hj : ‖Jhat L θ‖ ≤ 1 := Auxiliary214.norm_Jhat_le hL θ
  exact mul_le_of_le_one_left (by positivity) (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hj 2)

private theorem raw_weight_error {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (hG : 1 / 2 ≤ flowG L b) (hG' : flowG L b ≤ 1) :
    ‖rawWeight L b θ - ((F22.psiAtFrequency L b θ ^ 2 : ℝ) : ℂ)‖ ≤
      3 * (2 * ‖Jhat L θ - 1‖ + 2 * (1 - flowG L b) +
        |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12|) := by
  let p := phi L b θ
  let G := flowG L b
  let ψ := F22.psiAtFrequency L b θ
  let y : ℂ := Jhat L θ * ((p / G : ℝ) : ℂ)
  have ⟨hp₀, hp₁, hε, hε'⟩ := phi_bounds hL hb θ
  have hp : 0 < p := hε.trans_le hε'
  have hG₀ : 0 < G := by dsimp [G]; linarith
  have hG₁ : 0 ≤ 1 - G := sub_nonneg.mpr hG'
  have hψ₀ : 0 ≤ ψ := by dsimp [ψ]; rw [psi_formula]; positivity
  have hψ₁ : ψ ≤ 1 := by
    dsimp [ψ]
    rw [psi_formula, div_le_one (by positivity)]
    nlinarith [sq_nonneg (torusFreqNorm θ * corrLength L b)]
  have hq : p / G ≤ 2 := by rw [div_le_iff₀ hG₀]; dsimp [p, G]; linarith
  have hy : ‖y‖ ≤ 2 := by
    dsimp only [y]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (Auxiliary214.norm_Jhat_le hL θ)).trans hq
  have hqy : |p / G - p| ≤ 2 * (1 - G) := by
    rw [show p / G - p = (p / G) * (1 - G) by field_simp,
      abs_of_nonneg (mul_nonneg (div_nonneg hp.le hG₀.le) hG₁)]
    exact mul_le_mul_of_nonneg_right hq hG₁
  have hdiff : ‖y - (ψ : ℂ)‖ ≤
      2 * ‖Jhat L θ - 1‖ + 2 * (1 - G) +
        |p⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| := by
    rw [show y - (ψ : ℂ) = (Jhat L θ - 1) * ((p / G : ℝ) : ℂ) +
        ((p / G - p : ℝ) : ℂ) + ((p - ψ : ℝ) : ℂ) by dsimp only [y]; push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_real,
        Real.norm_eq_abs, mul_comm (2 : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left hq (norm_nonneg _)) hqy
    · rw [Complex.norm_real, Real.norm_eq_abs, show ψ = _ from psi_formula L b θ]
      exact reciprocal_error hp hp₁
  have hs : ‖y + (ψ : ℂ)‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hψ₀]
    linarith
  have hfac : rawWeight L b θ - ((ψ ^ 2 : ℝ) : ℂ) =
      (y + (ψ : ℂ)) * (y - (ψ : ℂ)) := by
    rw [rawWeight, ← div_pow]
    dsimp only [y, p, G]
    push_cast
    ring
  change ‖rawWeight L b θ - ((ψ ^ 2 : ℝ) : ℂ)‖ ≤ _
  rw [hfac, norm_mul]
  exact mul_le_mul hs hdiff (norm_nonneg _) (by norm_num)

private theorem operator_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {j Ω U J S V : ℝ} (hj : 0 < j) (hU : 0 ≤ U) (hJ : 0 ≤ J)
    (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hG : 1 / 2 ≤ flowG L b) (hG' : flowG L b ≤ 1)
    (hdef : 1 - flowG L b ≤ j ^ (1 / 64 : ℝ))
    (hraw : ∀ θ, F22.clusterOperatorNorm L b θ
      (fun f => Bhat L b f - rawWeight L b θ • markProjection L b θ f) ≤
        ENNReal.ofReal (U * j ^ (1 / 64 : ℝ)))
    (hnear : ∀ θ, torusFreqNorm θ * corrLength L b ≤ 2 * Ω →
      ‖Jhat L θ - 1‖ ≤ J * j ^ (1 / 64 : ℝ) ∧
      |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
        S * j ^ (1 / 64 : ℝ))
    (htail : ∀ θ, Ω < torusFreqNorm θ * corrLength L b →
      phi L b θ ≤ V * j ^ (1 / 64 : ℝ)) :
    let C := U + 3 * (2 * J + 2 + S) + 4 * V + 8
    (∀ θ, torusFreqNorm θ * corrLength L b ≤ 2 * Ω →
      F22.operatorProfileError L b θ ≤ ENNReal.ofReal (C * j ^ (1 / 64 : ℝ))) ∧
    (∀ θ, Ω < torusFreqNorm θ * corrLength L b →
      F22.clusterOperatorNorm L b θ (Bhat L b) ≤ ENNReal.ofReal (C * j ^ (1 / 64 : ℝ))) ∧
    (∀ θ, F22.clusterOperatorNorm L b θ (Bhat L b) ≤ ENNReal.ofReal (1 + C * j ^ (1 / 64 : ℝ))) := by
  intro C
  let δ := j ^ (1 / 64 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hj _
  have hG₀ : 0 < flowG L b := by linarith
  have hG₂ : (1 / 4 : ℝ) ≤ flowG L b ^ 2 := by nlinarith
  have hp (θ : Freq) : 0 < phi L b θ := (phi_bounds hL hb θ).2.2.1.trans_le
    (phi_bounds hL hb θ).2.2.2
  have hblock (θ : Freq) {v : ℝ} (hv : ‖rawWeight L b θ‖ ≤ v) :
      F22.clusterOperatorNorm L b θ (Bhat L b) ≤ ENNReal.ofReal (U * δ + v) := by
    have := change_rank hb θ (hp θ) (a' := 0) (u := U * δ) (by positivity)
      (by simpa only [sub_zero] using hv) (hraw θ)
    simpa only [zero_smul, sub_zero] using this
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hJθ, hSθ⟩ := hnear θ hθ
    have hweight := raw_weight_error hL hb θ hG hG'
    have hv : ‖rawWeight L b θ - ((F22.psiAtFrequency L b θ ^ 2 : ℝ) : ℂ)‖ ≤
        3 * (2 * J + 2 + S) * δ := by
      refine hweight.trans ?_
      nlinarith only [hJθ, hSθ, hdef]
    change F22.clusterOperatorNorm L b θ (fun f =>
      Bhat L b f - ((F22.psiAtFrequency L b θ ^ 2 : ℝ) : ℂ) • markProjection L b θ f) ≤ _
    refine (change_rank hb θ (hp θ) (u := U * δ) (by positivity) hv (hraw θ)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    nlinarith only [mul_nonneg hV hδ.le, hδ.le]
  · intro θ hθ
    have hφ := htail θ hθ
    have hweight : ‖rawWeight L b θ‖ ≤ 4 * V * δ := by
      refine (raw_weight_norm hL θ).trans ?_
      have hφ₁ := (phi_bounds hL hb θ).2.1
      calc
        _ ≤ phi L b θ / (1 / 4 : ℝ) :=
          (div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right (hp θ).le hφ₁)
            (by positivity)).trans
            (div_le_div_of_nonneg_left (hp θ).le (by norm_num) hG₂)
        _ ≤ _ := by linarith
    refine (hblock θ hweight).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [C]
    have hC : 0 ≤ 3 * (2 * J + 2 + S) + 8 := by positivity
    nlinarith only [mul_nonneg hC hδ.le]
  · intro θ
    have hweight : ‖rawWeight L b θ‖ ≤ 1 + 8 * δ := by
      refine (raw_weight_norm hL θ).trans ?_
      refine (div_le_div_of_nonneg_right (by
        simpa only [one_pow] using pow_le_pow_left₀ (hp θ).le (phi_bounds hL hb θ).2.1 2)
        (sq_nonneg (flowG L b))).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < flowG L b ^ 2)]
      have h := mul_le_mul_of_nonneg_right hdef
        (by positivity : 0 ≤ 8 * flowG L b ^ 2)
      have h' := mul_le_mul_of_nonneg_right
        (show 1 + flowG L b ≤ 8 * flowG L b ^ 2 by linarith)
        (sub_nonneg.mpr hG')
      nlinarith only [h, h']
    refine (hblock θ hweight).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [C]
    have hC : 0 ≤ 3 * (2 * J + 2 + S) + 4 * V := by positivity
    nlinarith only [mul_nonneg hC hδ.le]

private theorem j_power_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L => entryJ L ^ a) atTop (𝓝 0) :=
  (Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero ha

private theorem eventually_defect (D : ℝ) :
    ∀ᶠ L in atTop, D * entryJ L * entryR L ^ 12 ≤ entryJ L ^ (1 / 2 : ℝ) := by
  have hpow := j_power_limit (a := 1 / 24) (by norm_num)
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 24) (by norm_num))
    |>.comp Auxiliary521.tendsto_entryJ
  have hlim : Tendsto (fun L => entryJ L ^ (1 / 24 : ℝ) * entryR L) atTop (𝓝 0) := by
    have h := hpow.sub hlog
    rw [sub_zero] at h
    refine h.congr fun L => ?_
    simp only [Function.comp, entryR, Real.log_inv]
    ring
  have ht := (hlim.pow 12).const_mul D
  simp only [zero_pow (by decide : (12 : ℕ) ≠ 0), mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (ge_mem_nhds zero_lt_one)] with L hL h
  have hj := entryJ_pos hL
  have he : D * entryJ L * entryR L ^ 12 =
      entryJ L ^ (1 / 2 : ℝ) * (D * (entryJ L ^ (1 / 24 : ℝ) * entryR L) ^ 12) := by
    rw [mul_pow, rpow_nat hj.le, show (1 / 24 : ℝ) * ↑(12 : ℕ) = 1 / 2 by norm_num]
    rw [mul_left_comm D, ← mul_assoc _ (_ ^ (1 / 2 : ℝ)), ← Real.rpow_add hj,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    ring
  rw [he]
  exact mul_le_of_le_one_right (by positivity) h

private theorem square_finite {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' (x : Site) (y : Site) (z : Site),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) *
        twoPoint L b (-z)) < ⊤ := by
  have h (x : Site) : (∑' y, twoPoint L b (y - x)) = susceptibility L b :=
    ((Equiv.subRight x).tsum_eq _).trans (tsum_twoPoint L b)
  refine lt_of_le_of_lt (tsum_le_tsum fun x => tsum_le_tsum fun y =>
    tsum_le_tsum fun z => mul_le_of_le_one_right' (twoPoint_le_one L b (-z))) ?_
  simp only [ENNReal.tsum_mul_left, h, ENNReal.tsum_mul_right, tsum_twoPoint]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (susceptibility_lt_top hb)
    (susceptibility_lt_top hb)) (susceptibility_lt_top hb)

end Auxiliary622

end Z6
