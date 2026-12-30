module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.ExplorationKernelPolynomialBoundsOfInputsAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.FlowGFlowVBounds
import Z6.Concentration.FirstEdge
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables

/-!
# Crude polynomial bounds on the tested kernels

The smoothed endpoint weak norm (input `stopped_late_fourier_bounds`), the sup bound `J * μ ≤ j`
and layer cake give the scaled `(3/2)` norm of `J * μ`; the first-edge bound and the window give
the norm of `μ`, and Hausdorff–Young gives `∫ φ³ dν`. The tested kernels have mass and sup at most
one, so their norms are bounded by a constant.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2099

private lemma sq_ge_self_add (x : ℝ) : 2 * x + x ^ 2 ≤ (1 + x) ^ 2 := by
  nlinarith

private lemma le_third {l t Ct : ℝ} (hl : 0 < l) (ht : t ≤ Ct / l) (h3 : 3 * Ct ≤ t)
    (hCt : 0 < Ct) : l ≤ 1 / 3 := by
  have htp : 0 < t := by linarith
  have hlt : l * t ≤ Ct := by
    have := mul_le_mul_of_nonneg_left ht hl.le
    rwa [mul_div_cancel₀ _ hl.ne'] at this
  have : l * t ≤ 1 / 3 * t := by linarith
  exact le_of_mul_le_mul_right this htp

private lemma log_inv_facts {l : ℝ} (hl : 0 < l) (hl3 : l ≤ 1 / 3) :
    1 ≤ Real.log (1 / l) ∧ Real.log (1 / l) ^ 4 ≤ 256 / l := by
  have hinv3 : 3 ≤ 1 / l := by rw [le_div_iff₀ hl]; linarith
  have hH : 1 ≤ Real.log (1 / l) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨hH, ?_⟩
  have h1 := Real.log_le_rpow_div (x := 1 / l) (by positivity) (ε := 1 / 4) (by norm_num)
  have h0 : 0 ≤ Real.log (1 / l) := by linarith
  have h2 : Real.log (1 / l) ^ 4 ≤ ((1 / l) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 4 :=
    pow_le_pow_left₀ h0 h1 4
  have h3 : ((1 / l) ^ (1 / 4 : ℝ)) ^ 4 = 1 / l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  calc _ ≤ _ := h2
    _ = 256 * ((1 / l) ^ (1 / 4 : ℝ)) ^ 4 := by ring
    _ = 256 / l := by rw [h3]; ring

private lemma c4_pos : 0 < continuumC4 := by unfold continuumC4; positivity

private lemma c4_le_one : continuumC4 ≤ 1 := by
  unfold continuumC4
  rw [div_le_one (by positivity)]
  have h := Real.pi_gt_three
  have : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
  linarith

private lemma c4V_le_one {V : ℝ} (h0 : 0 ≤ V) (h1 : V ≤ 1) : continuumC4 * V ^ 2 ≤ 1 := by
  calc continuumC4 * V ^ 2 ≤ 1 * 1 := by
        gcongr
        · exact c4_le_one
        · exact pow_le_one₀ h0 h1
    _ = 1 := by ring

private lemma G4_lower {l G c : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    (hG : c * l ^ (0.287 : ℝ) ≤ G) : c ^ 4 * l ^ 2 ≤ G ^ 4 := by
  have hr : l ^ (1 / 2 : ℝ) ≤ l ^ (0.287 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num)
  have hr2 : (l ^ (1 / 2 : ℝ)) ^ 4 = l ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
  have h1 : c * l ^ (1 / 2 : ℝ) ≤ G := le_trans (by gcongr) hG
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [mul_pow, hr2] at h2
  exact h2

private lemma V2_lower {l G V β c : ℝ} (hβ : 1 / 2 ≤ β) (hG4 : c ^ 4 * l ^ 2 ≤ G ^ 4)
    (hGV : β ^ 2 * G ^ 2 ≤ V) : c ^ 4 * l ^ 2 / 16 ≤ V ^ 2 := by
  have hb4 : (1 / 2 : ℝ) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by norm_num) hβ 4
  have h1 : (β ^ 2 * G ^ 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hGV 2
  have h2 : (1 / 2 : ℝ) ^ 4 * (c ^ 4 * l ^ 2) ≤ β ^ 4 * G ^ 4 :=
    mul_le_mul hb4 hG4 (by positivity) (by positivity)
  have e : (β ^ 2 * G ^ 2) ^ 2 = β ^ 4 * G ^ 4 := by ring
  rw [e] at h1
  linarith

private lemma chi_sq_lower {K D t χ : ℝ} (hK : 0 < K) (hD : 0 < D) (hχ : χ = Real.exp t)
    (h : Real.log K + 2 * Real.log D ≤ 2 * t) : K * D ^ 2 ≤ χ ^ 2 := by
  have h2 := Real.exp_le_exp.2 h
  rw [Real.exp_add, Real.exp_log hK, show 2 * Real.log D = Real.log (D ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)] at h2
  rw [hχ, ← Real.exp_nat_mul]
  calc K * D ^ 2 ≤ Real.exp (2 * t) := h2
    _ = Real.exp ((2 : ℕ) * t) := by norm_num

/-- The scalar consequences of the window used below. -/
theorem scalar_facts {l t χ V G S ξ2 D β c Ct Ca : ℝ} (hl : 0 < l) (hD : 1 ≤ D)
    (hχ : χ = Real.exp t) (hS : 0 < S) (hSd : S = ξ2 / χ)
    (hld : l = continuumC4 * (V ^ 2 / S ^ 3)) (hV1 : V ≤ 1) (hβ : 1 / 2 ≤ β)
    (hc : 0 < c) (hCa : 0 < Ca) (hCt : 0 < Ct)
    (hG : c * l ^ (0.287 : ℝ) ≤ G) (hG1 : G ≤ 1) (hGV : β ^ 2 * G ^ 2 ≤ V) (ht : t ≤ Ct / l)
    (hts : (1 + Real.log D) ^ 2 ≤ t) (hDG : (D * G * χ)⁻¹ ≤ Ca * l)
    (hlog : max 1 (max (3 * Ct) (Real.log (16 * Ca / (continuumC4 * c ^ 4)))) ≤ Real.log D) :
    l ≤ 1 / 3 ∧ 1 ≤ Real.log (1 / l) ∧ Real.log (1 / l) ^ 4 ≤ 256 / l ∧
    1 ≤ ξ2 ^ 3 * D⁻¹ ∧ Real.log (ξ2 ^ 3 * D⁻¹) ≤ (3 * Ct + 1) / l ∧ S ^ 3 ≤ 1 / l := by
  have hC4 := c4_pos
  have hχp : 0 < χ := hχ ▸ Real.exp_pos t
  have hDp : 0 < D := by linarith
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog1 : 1 ≤ Real.log D := (le_max_left _ _).trans hlog
  have hlog2 : 3 * Ct ≤ Real.log D := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have hlog3 : Real.log (16 * Ca / (continuumC4 * c ^ 4)) ≤ Real.log D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hsq := sq_ge_self_add (Real.log D)
  have ht3 : 3 * Ct ≤ t := by nlinarith [sq_nonneg (Real.log D)]
  have hl3 : l ≤ 1 / 3 := le_third hl ht ht3 hCt
  obtain ⟨hH, hH4⟩ := log_inv_facts hl hl3
  have hS3 : S ^ 3 = continuumC4 * V ^ 2 / l := by
    rw [eq_div_iff hl.ne', hld]
    field_simp
  have hVnn : 0 ≤ V := le_trans (by positivity) hGV
  have hc4V := c4V_le_one hVnn hV1
  have hS3le : S ^ 3 ≤ 1 / l := by
    rw [hS3]
    exact div_le_div_of_nonneg_right hc4V hl.le
  have hξ2 : ξ2 = S * χ := by rw [hSd]; field_simp
  have hX : ξ2 ^ 3 * D⁻¹ = continuumC4 * V ^ 2 * χ ^ 3 / (l * D) := by
    rw [hξ2, mul_pow, hS3]; field_simp
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hlow : 1 ≤ ξ2 ^ 3 * D⁻¹ := by
    have hG4 := G4_lower hl (by linarith) hc hG
    have hV2 := V2_lower hβ hG4 hGV
    have hlχ : 1 ≤ Ca * D * (l * χ) := by
      have h1 : 1 ≤ Ca * l * (D * G * χ) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)] at hDG
        linarith
      have h2 : Ca * l * (D * G * χ) ≤ Ca * l * (D * 1 * χ) := by gcongr
      linarith
    set K := 16 * Ca / (continuumC4 * c ^ 4) with hK
    have hKp : 0 < K := by positivity
    have hχD : K * D ^ 2 ≤ χ ^ 2 := chi_sq_lower hKp hDp hχ (by nlinarith)
    rw [hX, le_div_iff₀ (by positivity), one_mul]
    calc l * D ≤ l * D * (Ca * D * (l * χ)) := le_mul_of_one_le_right (by positivity) hlχ
      _ = l * (Ca * D ^ 2) * (l * χ) := by ring
      _ ≤ l * (Ca * (χ ^ 2 / K)) * (l * χ) := by
          gcongr
          rw [le_div_iff₀ hKp, mul_comm]; exact hχD
      _ = continuumC4 * (c ^ 4 * l ^ 2 / 16) * χ ^ 3 := by
          rw [hK]; field_simp
      _ ≤ continuumC4 * V ^ 2 * χ ^ 3 := by gcongr
  have hup : Real.log (ξ2 ^ 3 * D⁻¹) ≤ (3 * Ct + 1) / l := by
    have hle : ξ2 ^ 3 * D⁻¹ ≤ χ ^ 3 / l := by
      rw [hX, div_le_div_iff₀ (by positivity) hl]
      have h1 : continuumC4 * V ^ 2 * χ ^ 3 * l ≤ 1 * χ ^ 3 * l := by gcongr
      have h2 : χ ^ 3 * l ≤ χ ^ 3 * (l * D) := by
        have : l ≤ l * D := le_mul_of_one_le_right hl.le hD
        gcongr
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_div (by positivity) hl.ne', Real.log_pow, hχ, Real.log_exp] at h1
    have h2 : Real.log l⁻¹ ≤ 1 / l := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hl)
      rw [one_div]; linarith
    rw [Real.log_inv] at h2
    have h3 : 3 * t ≤ 3 * Ct / l := by
      rw [le_div_iff₀ hl]
      have := mul_le_mul_of_nonneg_left ht hl.le
      rw [mul_div_cancel₀ _ hl.ne'] at this
      linarith
    rw [add_div]
    push_cast at h1
    linarith
  exact ⟨hl3, hH, hH4, hlow, hup, hS3le⟩

private lemma final1 {k H ℓ Cin : ℝ} (hk : 0 ≤ k) (hk3 : k ^ 3 ≤ Cin * (1 + H ^ 4))
    (hH : 1 ≤ H) (hℓ : 0 ≤ ℓ) (hCin : 0 < Cin) :
    (3 + 3 / 2 * (k ^ (3 / 2 : ℝ) * ℓ)) ^ 2 ≤ (18 + 9 * Cin) * H ^ 4 * (1 + ℓ) ^ 2 := by
  set κ := k ^ (3 / 2 : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : κ ^ 2 = k ^ 3 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hk, ← Real.rpow_natCast]; norm_num
  have h1 : (3 + 3 / 2 * (κ * ℓ)) ^ 2 ≤ 18 + 9 / 2 * (κ ^ 2 * ℓ ^ 2) := by
    nlinarith [sq_nonneg (3 - 3 / 2 * (κ * ℓ))]
  have hH4 : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have hℓ1 : 1 ≤ (1 + ℓ) ^ 2 := one_le_pow₀ (by linarith)
  have hℓ2 : ℓ ^ 2 ≤ (1 + ℓ) ^ 2 := pow_le_pow_left₀ hℓ (by linarith) 2
  have h2 : κ ^ 2 * ℓ ^ 2 ≤ 2 * Cin * H ^ 4 * (1 + ℓ) ^ 2 := by
    rw [hκ2]
    have : k ^ 3 ≤ 2 * Cin * H ^ 4 := by nlinarith
    calc k ^ 3 * ℓ ^ 2 ≤ (2 * Cin * H ^ 4) * (1 + ℓ) ^ 2 :=
          mul_le_mul this hℓ2 (by positivity) (by positivity)
      _ = _ := by ring
  have h3 : (18 : ℝ) ≤ 18 * H ^ 4 * (1 + ℓ) ^ 2 := by
    have := mul_le_mul hH4 hℓ1 zero_le_one (by positivity)
    nlinarith
  nlinarith

private lemma final2 {l S H ℓ C1 Ct β : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hS3 : S ^ 3 ≤ 1 / l) (hH4 : H ^ 4 ≤ 256 / l) (hℓ0 : 0 ≤ 1 + ℓ)
    (hℓ : 1 + ℓ ≤ (3 * Ct + 2) / l) (hC1 : 0 ≤ C1) (hβ0 : 0 ≤ β) (hβ : β ≤ 2) :
    4 * (S ^ 3 + β ^ 3 * (C1 * H ^ 4 * (1 + ℓ) ^ 2)) ≤
      4 * (1 + 8 * (C1 * 256 * (3 * Ct + 2) ^ 2)) * l ^ (-3 : ℝ) := by
  have hl3 : l ^ (-3 : ℝ) = 1 / l ^ 3 := by
    rw [Real.rpow_neg hl.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  rw [hl3]
  have hlp : 0 < l ^ 3 := by positivity
  have hS3' : S ^ 3 ≤ 1 / l ^ 3 := by
    refine hS3.trans ?_
    rw [div_le_div_iff₀ hl hlp]
    nlinarith [pow_le_one₀ hl.le hl1 (n := 2)]
  have hH0 : 0 ≤ H ^ 4 := by positivity
  have hsq : (1 + ℓ) ^ 2 ≤ ((3 * Ct + 2) / l) ^ 2 := pow_le_pow_left₀ hℓ0 hℓ 2
  have hβ3 : β ^ 3 ≤ 8 := by
    have := pow_le_pow_left₀ hβ0 hβ 3
    norm_num at this; linarith
  have hB : C1 * H ^ 4 * (1 + ℓ) ^ 2 ≤ C1 * 256 * (3 * Ct + 2) ^ 2 * (1 / l ^ 3) := by
    calc C1 * H ^ 4 * (1 + ℓ) ^ 2 ≤ C1 * (256 / l) * ((3 * Ct + 2) / l) ^ 2 := by gcongr
      _ = C1 * 256 * (3 * Ct + 2) ^ 2 * (1 / l ^ 3) := by field_simp
  have hB0 : 0 ≤ C1 * H ^ 4 * (1 + ℓ) ^ 2 := by positivity
  have h1 : β ^ 3 * (C1 * H ^ 4 * (1 + ℓ) ^ 2) ≤ 8 * (C1 * 256 * (3 * Ct + 2) ^ 2 * (1 / l ^ 3)) :=
    mul_le_mul hβ3 hB hB0 (by norm_num)
  have e : 4 * (1 + 8 * (C1 * 256 * (3 * Ct + 2) ^ 2)) * (1 / l ^ 3) =
      4 * (1 / l ^ 3 + 8 * (C1 * 256 * (3 * Ct + 2) ^ 2 * (1 / l ^ 3))) := by ring
  rw [e]
  linarith

end Auxiliary2099

open Auxiliary2099

set_option linter.unusedVariables false in
/-- Conditional on `stopped_late_fourier_bounds` (used for the smoothed endpoint weak norm, the first
conjunct, and through it the second to fourth). -/
theorem exploration_kernel_polynomial_bounds_of_inputs
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (latticeWeakNorm L β (3 / 2)
            (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
        Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
        (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal
      (C * (Real.log (1 / flowLambda L β)) ^ 4 * (1 + Real.log (corrLength L β ^ 6 * entryJ L)) ^ 2) ∧
    scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-3 : ℝ)) ∧
    Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
    (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤ C * flowLambda L β ^ (-3 : ℝ) ∧
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
      flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
      let f₀ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L βy (x - y))
      let f₁ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, F y * markedKernel L β (x - y))
      ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
        ((∀ x, g x ≤ f₀ x) ∨ (∀ x, g x ≤ f₁ x) ∨ (∀ x, g x ≤ f₀ x * f₁ x)) →
        eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-A)) := by
  obtain ⟨τ₀, hτ₀, hLF⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτe0 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cin, hCin, hrest⟩ := hLF τe hτe hτe0 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨_, _, L₁, hL₁⟩ := hrest 4 (by norm_num)
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₂, hwin⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 (tendsto_log_rangeCount.eventually_ge_atTop
    (max 1 (max (3 * Ct) (Real.log (16 * Ca / (continuumC4 * c ^ 4))))))
  set C1 := 18 + 9 * Cin with hC1
  set C2 := 4 * (1 + 8 * (C1 * 256 * (3 * Ct + 2) ^ 2)) with hC2
  have hC1p : 0 < C1 := by positivity
  have hC2p : 0 < C2 := by positivity
  refine ⟨C1 + C2 + 3, by positivity, 1, one_pos, max 1 (max L₁ (max L₂ L₃)), ?_⟩
  intro L hL T hst β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLL₁ : L₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLL₂ : L₂ ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hLL₃ : L₃ ≤ L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  intro F
  obtain ⟨hwF, -, -⟩ := hL₁ L hLL₁ T hst β hβ hs hT
  have hs0 : 0 ≤ entryS0 L := sq_nonneg _
  obtain ⟨-, -, hw3⟩ := hwin L hLL₂ T hst.1
  obtain ⟨hβl, hβu, htl, hGl, hGV, -, hDG⟩ := hw3 β hβ (by linarith) hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβpos : (0 : ℝ) < β := by linarith
  have hχ := chiReal_pos hβ'
  have hχ1 := one_le_chiReal hβ'
  obtain ⟨hGp, hG1, hVp, hV1⟩ := flowG_flowV_bounds hL1 hβ
  have hlpos : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβ'
  have hSpos : 0 < flowS L β := flowS_pos hL1 hβpos hβ'
  have hD1 : (1 : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL1
  have hJp : 0 < entryJ L := entryJ_pos hL1
  have hDG' : ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β := by
    simp only [Real.rpow_one] at hDG
    refine le_trans ?_ hDG
    refine le_add_of_nonneg_left (inv_nonneg.2 (div_nonneg (by positivity) ?_))
    have : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 := by
      have := Real.add_one_le_exp ((β : ℝ) * entryJ L)
      have := mul_pos hβpos hJp
      linarith
    positivity
  have hts : (1 + Real.log (rangeCount L)) ^ 2 ≤ flowTime L β := by rw [← entryS0_eq]; exact hs
  obtain ⟨hl3, hH, hH4, hlow, hup, hS3⟩ := scalar_facts (ξ2 := xiSqReal L β) hlpos hD1
    (Real.exp_log hχ).symm hSpos rfl rfl hV1 hβl hc hCa hCt hGl hG1 hGV htl hts hDG' (hL₃ L hLL₃)
  have hξ6 : corrLength L β ^ 6 * entryJ L = xiSqReal L β ^ 3 * (rangeCount L : ℝ)⁻¹ := by
    rw [show corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 by ring, corrLength_sq]; rfl
  have hξpos : 0 < corrLength L β := by
    have h2 : 0 < corrLength L β ^ 6 := by
      have : 0 < corrLength L β ^ 6 * entryJ L := by rw [hξ6]; linarith
      exact pos_of_mul_pos_left this hJp.le
    rcases (corrLength_nonneg L β).eq_or_lt with h | h
    · rw [← h] at h2; norm_num at h2
    · exact h
  rw [← hξ6] at hup hlow
  set l := flowLambda L β with hl
  set H := Real.log (1 / l) with hHd
  set ℓ := Real.log (corrLength L β ^ 6 * entryJ L) with hℓd
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hlow
  have hℓup : 1 + ℓ ≤ (3 * Ct + 2) / l := by
    have : ℓ ≤ (3 * Ct + 1) / l := hup
    have h1 : 1 ≤ 1 / l := by rw [le_div_iff₀ hlpos]; linarith
    calc 1 + ℓ ≤ 1 / l + (3 * Ct + 1) / l := by linarith
      _ = _ := by ring
  -- kernels
  have hJ0 := Bridge.interaction_nonneg L
  have hJs := Bridge.summable_interaction L
  have hJ1 := Auxiliary269.tsum_interaction_eq_one hL1
  have hJle : ∀ y, interaction L y ≤ entryJ L := fun y => by
    rw [interaction_eq_ite]; split_ifs <;> linarith
  have hj1 : entryJ L ≤ 1 := by
    unfold entryJ; exact inv_le_one_of_one_le₀ hD1
  have hμ0 := normalizedTwoPoint_nonneg L β
  have hμs := summable_normalizedTwoPoint hβ
  have hμ1 := tsum_normalizedTwoPoint hβ
  have hμle : ∀ x, normalizedTwoPoint L β x ≤ 1 := fun x => by
    unfold normalizedTwoPoint
    have : (twoPoint L β x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β x)
    exact div_le_one_of_le₀ (this.trans (by exact_mod_cast hχ1)) hχ.le
  obtain ⟨hF0, hFs, hFsum, hFsup⟩ := conv_facts hJ0 hμ0 hJs hμs
  have hFsum1 : ∑' x, F x = 1 := by
    change ∑' x, ∑' y, interaction L y * normalizedTwoPoint L β (x - y) = 1
    rw [hFsum, hJ1, hμ1, one_mul]
  have hFj : ∀ x, F x ≤ entryJ L := fun x => by
    have := hFsup hJle x
    rw [hμ1, mul_one] at this; exact this
  -- weak norm
  have hwt : latticeWeakNorm L β (3 / 2) F ≠ ⊤ := by
    intro h
    change latticeWeakNorm L β (3 / 2) F ^ 3 ≤ _ at hwF
    rw [h] at hwF
    simp at hwF
  set k := (latticeWeakNorm L β (3 / 2) F).toReal with hk
  have hK : latticeWeakNorm L β (3 / 2) F ≤ ENNReal.ofReal k := by rw [ENNReal.ofReal_toReal hwt]
  have hk3 : k ^ 3 ≤ Cin * (1 + H ^ 4) := by
    have h := hwF
    change latticeWeakNorm L β (3 / 2) F ^ 3 ≤ _ at h
    rw [← ENNReal.ofReal_toReal hwt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  have hcube := scaled_cube_le hξpos hF0 hFs hFsum1.le hFj hlow ENNReal.toReal_nonneg hK
  have hB1 : scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤
      ENNReal.ofReal (C1 * H ^ 4 * (1 + ℓ) ^ 2) :=
    hcube.trans (ENNReal.ofReal_le_ofReal (final1 ENNReal.toReal_nonneg hk3 hH hℓ0 hCin))
  have hB0 : 0 ≤ H ^ 4 * (1 + ℓ) ^ 2 := by positivity
  -- the norm of `μ`
  have hfe := scaled_first_edge_le L β (inv_nonneg.2 hχ.le) β.coe_nonneg hμ0
    (fun x => first_edge_bound L β x) (F := F)
  have hSξ : corrLength L β ^ 2 * (chiReal L β)⁻¹ = flowS L β := by
    rw [corrLength_sq]; rfl
  rw [hSξ] at hfe
  have hμcube : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal ((C1 + C2 + 3) * l ^ (-3 : ℝ)) := by
    have hreal := final2 hlpos (by linarith) hS3 hH4 (by linarith) hℓup hC1p.le
      β.coe_nonneg hβu
    calc _ ≤ (ENNReal.ofReal (flowS L β) +
          ENNReal.ofReal β * scaledNorm L β (ENNReal.ofReal (3 / 2)) F) ^ 3 := by gcongr
      _ ≤ 4 * (ENNReal.ofReal (flowS L β) ^ 3 +
          (ENNReal.ofReal β * scaledNorm L β (ENNReal.ofReal (3 / 2)) F) ^ 3) :=
          ennreal_add_cube_le _ _
      _ ≤ 4 * (ENNReal.ofReal (flowS L β) ^ 3 +
          ENNReal.ofReal β ^ 3 * ENNReal.ofReal (C1 * H ^ 4 * (1 + ℓ) ^ 2)) := by
          rw [mul_pow]; gcongr
      _ = ENNReal.ofReal (4 * (flowS L β ^ 3 + (β : ℝ) ^ 3 * (C1 * H ^ 4 * (1 + ℓ) ^ 2))) := by
          rw [← ENNReal.ofReal_pow hSpos.le, ← ENNReal.ofReal_pow β.coe_nonneg,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
          have : 0 ≤ l ^ (-3 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) this
  obtain ⟨hint, hφ⟩ := phi_cube hβ
  refine ⟨?_, hμcube, hint, ?_, ?_⟩
  · refine hB1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hB0
  · have h := hφ.trans hμcube
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  · intro βy hβy _ _ f₀ f₁ g hg0 hcase
    have hβy' : (βy : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hβy) hβ
    obtain ⟨hqys, hqy1⟩ := Auxiliary75.marked_mass hβy'
    obtain ⟨hqs, hq1⟩ := Auxiliary75.marked_mass hβ
    have hq0 : ∀ (b : ℝ≥0) x, 0 ≤ markedKernel L b x := fun b x =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    obtain ⟨h00, h0s, h0sum, h0sup⟩ := conv_facts hJ0 (hq0 βy) hJs hqys
    obtain ⟨h10, h1s, h1sum, h1sup⟩ := conv_facts hF0 (hq0 β) hFs hqs
    have hf₀1 : ∀ x, f₀ x ≤ 1 := fun x => by
      have := h0sup (Ma := 1) (fun y => (hJle y).trans hj1) x
      rw [hqy1, mul_one] at this; exact this
    have hf₁1 : ∀ x, f₁ x ≤ 1 := fun x => by
      have := h1sup (Ma := 1) (fun y => (hFj y).trans hj1) x
      rw [hq1, mul_one] at this; exact this
    have hf₀sum : ∑' x, f₀ x ≤ 1 := by
      change ∑' x, ∑' y, interaction L y * markedKernel L βy (x - y) ≤ 1
      rw [h0sum, hJ1, hqy1, one_mul]
    have hf₁sum : ∑' x, f₁ x ≤ 1 := by
      change ∑' x, ∑' y, F y * markedKernel L β (x - y) ≤ 1
      rw [h1sum, hFsum1, hq1, one_mul]
    have h3 : eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
        (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ 3 := by
      rcases hcase with h | h | h
      · exact kernel_test_le_three hg0 h hf₀1 h0s hf₀sum hμle
      · exact kernel_test_le_three hg0 h hf₁1 h1s hf₁sum hμle
      · refine kernel_test_le_three hg0 (fun x => (h x).trans ?_) hf₁1 h1s hf₁sum hμle
        calc f₀ x * f₁ x ≤ 1 * f₁ x := mul_le_mul_of_nonneg_right (hf₀1 x) (h10 x)
          _ = f₁ x := one_mul _
    refine h3.trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg_one]
    have : 1 ≤ l⁻¹ := one_le_inv₀ hlpos |>.2 (by linarith)
    calc (3 : ℝ) = 3 * 1 := by ring
      _ ≤ (C1 + C2 + 3) * l⁻¹ := mul_le_mul (by linarith) this zero_le_one (by positivity)

end Z6
