module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import all Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacksAux
import Z6.Foundations.ContinuumIntegrals
import Z6.Foundations.SquareDiagram
import Z6.Proofs.SquareDiagramProfileRateAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.PhiBounds
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.ChiBijection

/-! # Early operator profiles on the coarse time interval -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

open Auxiliary622

namespace Auxiliary622

private noncomputable def squareError (S T U j : ℝ) : ℝ :=
  (4 * (Real.pi ^ 3 / 6) * S * j ^ (27 / 64 : ℝ) +
    4 * j ^ (1 / 128 : ℝ) *
      (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ))) /
      (2 * Real.pi) ^ 6 + T * j ^ (1 / 128 : ℝ) + U * j

private theorem squareError_limit (S T U : ℝ) :
    Tendsto (fun L => squareError S T U (entryJ L)) atTop (𝓝 0) := by
  have h := j_power_limit (a := 27 / 64) (by norm_num)
  have h' := j_power_limit (a := 1 / 128) (by norm_num)
  have hj := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  simpa only [squareError, zero_mul, mul_zero, add_zero, zero_div] using
    ((((h.const_mul (4 * (Real.pi ^ 3 / 6) * S)).add
      ((h'.const_mul 4).mul_const
        (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ)))).div_const
          ((2 * Real.pi) ^ 6)).add (h'.const_mul T)).add (hj.const_mul U)

private theorem square_error_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {S T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hξ : 0 < corrLength L b)
    (hΩξ : entryJ L ^ (-(1 / 128 : ℝ)) ≤ Real.pi * corrLength L b)
    (hprof : ∀ θ, torusFreqNorm θ * corrLength L b < entryJ L ^ (-(1 / 128 : ℝ)) →
      |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
        S * (entryJ L ^ (-(1 / 128 : ℝ))) ^ 4 * Real.sqrt (entryJ L))
    (htail : (∫⁻ θ in {θ | entryJ L ^ (-(1 / 128 : ℝ)) ≤ torusFreqNorm θ * corrLength L b},
      ENNReal.ofReal (phi L b θ ^ 4) ∂nuMeasure L b) ≤
      ENNReal.ofReal (T / (entryJ L ^ (-(1 / 128 : ℝ))) + U * entryJ L)) :
    |(∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) - continuumC4| ≤
      squareError S T U (entryJ L) := by
  have hj := entryJ_pos hL
  have hΩ := Real.rpow_pos_of_pos hj (-(1 / 128 : ℝ))
  refine (Auxiliary434.fourier_integral_error hb hL hξ hΩ hΩξ hprof htail
    (add_nonneg (div_nonneg hT hΩ.le) (mul_nonneg hU hj.le))).trans_eq ?_
  unfold squareError
  simp_rw [div_eq_mul_inv (4 : ℝ), div_eq_mul_inv T, ← Real.rpow_neg hj.le, neg_neg]
  have h : (entryJ L ^ (-(1 / 128 : ℝ))) ^ 6 *
      (entryJ L ^ (-(1 / 128 : ℝ))) ^ 4 * Real.sqrt (entryJ L) =
      entryJ L ^ (27 / 64 : ℝ) := by
    rw [rpow_nat hj.le, rpow_nat hj.le, Real.sqrt_eq_rpow, ← Real.rpow_add hj,
      ← Real.rpow_add hj]
    congr 1
    norm_num
  rw [← h]
  ring

private theorem coarse_operator_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {A c q N radius Cr S m Q' : ℝ} (hA : 0 < A) (hc : 0 < c) (hq : 0 < q)
    (hN : 0 < N) (hrad : 0 < radius) (hCr : 0 < Cr) (hS : 0 < S)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmQ : m * Q' ≤ c)
    (hg : 1 / 2 ≤ flowG L b) (hg₁ : flowG L b ≤ 1)
    (hdef' : 1 - flowG L b ≤ entryJ L ^ (1 / 2 : ℝ))
    (hjrad : entryJ L ≤ radius ^ 2 / (8 / q))
    (hχ : (entryJ L)⁻¹ ^ 2 ≤ chiReal L b) (hξ : 0 < corrLength L b)
    (hlo : q / 2 * (L : ℝ) ^ 2 * chiReal L b ≤ corrLength L b ^ 2)
    (hhi : corrLength L b ^ 2 ≤ Q' * (L : ℝ) ^ 2 * chiReal L b)
    (hlow : ∀ θ, torusFreqNorm θ ≤ radius / L →
      c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ gap L θ ∧
      gap L θ ≤ N * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2)
    (hhigh : ∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ gap L θ)
    (henv : ∀ θ, phi L b θ ≤ A / (1 + chiReal L b * gap L θ))
    (hrecip : ∀ θ, max 1 (torusFreqNorm θ * corrLength L b) ≤ 4 * entryJ L ^ (-(1 / 128 : ℝ)) →
      |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
        S * max 1 (torusFreqNorm θ * corrLength L b) ^ 4 * Real.sqrt (entryJ L))
    (hraw' : ∀ θ, F22.clusterOperatorNorm L b θ
      (fun f => Bhat L b f - rawWeight L b θ • markProjection L b θ f) ≤
        ENNReal.ofReal (Cr * Real.sqrt (1 - flowG L b + entryJ L ^ 2))) :
    let j := entryJ L
    let Ω := j ^ (-(1 / 128 : ℝ))
    let C := 2 * Cr + 3 * (2 * Real.sqrt (16 * N / q) + 2 + 16 * S) + 4 * (2 * A / m + A / c) + 8
    (∀ θ, torusFreqNorm θ * corrLength L b ≤ 2 * Ω →
      F22.operatorProfileError L b θ ≤ ENNReal.ofReal (C * j ^ (1 / 64 : ℝ))) ∧
    (∀ θ, Ω < torusFreqNorm θ * corrLength L b →
      F22.clusterOperatorNorm L b θ (Bhat L b) ≤ ENNReal.ofReal (C * j ^ (1 / 64 : ℝ))) ∧
    (∀ θ, F22.clusterOperatorNorm L b θ (Bhat L b) ≤ ENNReal.ofReal (1 + C * j ^ (1 / 64 : ℝ))) := by
  intro j Ω C
  let S' := 16 * S
  let J := Real.sqrt (16 * N / q)
  let V := 2 * A / m + A / c
  let U := 2 * Cr
  have hU : 0 < U := by dsimp [U]; positivity
  have hS' : 0 < S' := by dsimp [S']; positivity
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hV : 0 < V := by dsimp [V]; positivity
  have hj : 0 < j := entryJ_pos hL
  have hj₁ : j ≤ 1 := (Auxiliary521.entryJ_lt_one hL).le
  obtain ⟨hΩ, hΩ₂⟩ := omega_bounds hj hj₁
  have hχpos : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hrpow {a : ℝ} (ha : (1 / 64 : ℝ) ≤ a) : j ^ a ≤ j ^ (1 / 64 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj₁ ha
  have hraw (θ : Freq) : F22.clusterOperatorNorm L b θ
      (fun f => Bhat L b f - rawWeight L b θ • markProjection L b θ f) ≤
        ENNReal.ofReal (U * j ^ (1 / 64 : ℝ)) := by
    refine (hraw' θ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsqrt : Real.sqrt (1 - flowG L b + j ^ 2) ≤ 2 * j ^ (1 / 4 : ℝ) := by
      apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
      rw [mul_pow, rpow_nat hj.le, show (1 / 4 : ℝ) * ↑(2 : ℕ) = 1 / 2 by norm_num]
      have hj' := Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num : (1 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at hj'
      linarith
    refine (mul_le_mul_of_nonneg_left hsqrt hCr.le).trans ?_
    dsimp only [U]
    rw [← mul_assoc, mul_comm Cr 2]
    exact mul_le_mul_of_nonneg_left (hrpow (a := 1 / 4) (by norm_num)) (by positivity)
  have hnear (θ : Freq) (hθ : torusFreqNorm θ * corrLength L b ≤ 2 * Ω) :
      ‖Jhat L θ - 1‖ ≤ J * j ^ (1 / 64 : ℝ) ∧
      |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
        S' * j ^ (1 / 64 : ℝ) := by
    have hf : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hk := near_walk_scale hq hj hΩ₂ hχ hlo (mul_nonneg hf hξ.le) hθ
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hθ' : torusFreqNorm θ ≤ radius / L := by
      rw [le_div_iff₀ hLpos, ← sq_le_sq₀ (mul_nonneg hf hLpos.le) hrad.le, mul_pow, mul_comm]
      have h := (le_div_iff₀ (by positivity : 0 < 8 / q)).mp hjrad
      exact hk.trans ((mul_comm (8 / q) j).le.trans h)
    have hJθ : ‖Jhat L θ - 1‖ ≤ J * Real.sqrt j := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hj.le, show J ^ 2 = 16 * N / q by dsimp [J]; exact Real.sq_sqrt (by positivity)]
      have hd : gap L θ ≤ N * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := (hlow θ hθ').2
      refine (norm_gap hL θ).trans ?_
      calc
        _ ≤ 2 * (N * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) := by gcongr
        _ = 2 * N * ((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) := by ring
        _ ≤ 2 * N * ((8 / q) * j) := by gcongr
        _ = _ := by ring
    have hRθ : max 1 (torusFreqNorm θ * corrLength L b) ≤ 2 * Ω :=
      max_le (by linarith) hθ
    have hs := hrecip θ (hRθ.trans (by linarith))
    refine ⟨hJθ.trans ?_, ?_⟩
    · rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (hrpow (a := 1 / 2) (by norm_num)) (Real.sqrt_nonneg _)
    refine hs.trans ((by gcongr : S * _ * Real.sqrt j ≤
      S * (2 * Ω) ^ 4 * Real.sqrt j).trans ?_)
    have he : Ω ^ 4 * Real.sqrt j = j ^ (15 / 32 : ℝ) := by
      dsimp [Ω]
      rw [rpow_nat hj.le, Real.sqrt_eq_rpow, ← Real.rpow_add hj]
      congr 1
      norm_num
    rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, ← mul_assoc, mul_comm S 16,
      mul_assoc, he]
    exact mul_le_mul_of_nonneg_left (hrpow (a := 15 / 32) (by norm_num)) (by positivity)
  have htail (θ : Freq) (hθ : Ω < torusFreqNorm θ * corrLength L b) :
      phi L b θ ≤ V * j ^ (1 / 64 : ℝ) := by
    by_cases hk : torusFreqNorm θ ≤ radius / L
    · have hd : m * (torusFreqNorm θ * corrLength L b) ^ 2 ≤ chiReal L b * gap L θ := by
        rw [mul_pow]
        calc
          _ ≤ m * torusFreqNorm θ ^ 2 * (Q' * (L : ℝ) ^ 2 * chiReal L b) := by
            rw [mul_assoc m]; gcongr
          _ = chiReal L b * (m * Q' * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((by gcongr : m * Q' * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤
              c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2).trans (hlow θ hk).1) hχpos.le
      refine (low_envelope hA hm hm₁ hξ.le hd (henv θ)).trans ?_
      calc
        _ ≤ (2 * A / m) / Ω ^ 2 := by gcongr; linarith
        _ = (2 * A / m) * j ^ (1 / 64 : ℝ) := by
          dsimp [Ω]
          rw [div_eq_mul_inv, rpow_nat hj.le, ← Real.rpow_neg hj.le]
          congr 2
          norm_num
        _ ≤ _ := by dsimp [V]; gcongr; linarith [div_pos hA hc]
    · refine (high_envelope hA hc hχpos (hhigh θ (le_of_not_ge hk)) (henv θ)).trans ?_
      calc
        _ ≤ (A / c) / j⁻¹ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hχ
        _ = (A / c) * j ^ (2 : ℝ) := by rw [Real.rpow_two, inv_pow, div_inv_eq_mul]
        _ ≤ _ := mul_le_mul
          (le_add_of_nonneg_left (div_nonneg (by positivity : 0 ≤ 2 * A) hm.le))
          (hrpow (a := 2) (by norm_num)) (by positivity) hV.le
  exact operator_bounds hL hb hj hU.le hJ hS'.le hV.le hg hg₁
    (hdef'.trans (hrpow (a := 1 / 2) (by norm_num))) hraw hnear htail

private theorem square_ratio_close {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : 0 < flowTime L b)
    (hLam : 0 < flowLambda L b) {ε : ℝ}
    (h : |(∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) - continuumC4| ≤ ε * continuumC4) :
    let square := ∑' (x : Site) (y : Site) (z : Site),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    square < ⊤ ∧ 0 < flowLambda L b ∧
      |flowV L b ^ 2 * square.toReal / chiReal L b / flowLambda L b - 1| ≤ ε := by
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hb₀ : 0 < b := by
    by_contra! h
    have he : b = 0 := le_antisymm h bot_le
    rw [he, NNReal.coe_zero, flowTime, Auxiliary815.chiReal_zero', Real.log_one] at ht
    exact (lt_irrefl _ ht)
  refine ⟨square_finite hb, hLam, ?_⟩
  rw [square_diagram_normalization hL hb₀ hb]
  have he : flowLambda L b / continuumC4 * (∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) /
      flowLambda L b - 1 = ((∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) - continuumC4) / continuumC4 := by
    field_simp [hLam.ne', hC4.ne']
  rw [he, abs_div, abs_of_nonneg hC4.le, div_le_iff₀ hC4]
  exact h

end Auxiliary622

set_option linter.unusedVariables false in
/-- Klook represents the maximum of a fixed finite set of lookbacks. -/
theorem entry_operator_profiles_and_coarse_lookbacks_of_inputs
    (h_entry_coarse_scalar_reciprocal_and_attachment_profiles :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      Cb * entryR L ≤ flowTime L β - Real.log (1 / j) →
      ∀ θ : UnitAddTorus (Fin 6),
        let w := torusFreqNorm θ * corrLength L β
        let R := max 1 w
        R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        0 < phi L β θ ∧ ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧
        ‖markRayleigh L β θ‖ ≤ C * ψ ∧
        |(phi L β θ)⁻¹ - 1 - w ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
        |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j))
    (h_entry_restored_alternating_kernel_comparison :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let G := flowG L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let raw (θ : UnitAddTorus (Fin 6)) :=
        F22.clusterOperatorNorm L β θ (fun f => B f -
          (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
      let χ := chiReal L β
      let full (A D : Finset (Fin 6 → ℤ)) :=
        ∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ,
          attachWeight L A x * (twoPoint L β (y - x)).toReal * attachWeight L D y
      let fourier (κ : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℂ)
          (θ : UnitAddTorus (Fin 6)) (A D : Finset (Fin 6 → ℤ)) :=
        (∑' z, mFourier z θ * κ A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)
      let Kfull := fourier (fun A D => (full A D : ℂ))
      let K := fourier (markedContactKernel L β (fun _ _ _ _ => 1))
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖Kfull θ A D - K θ A D‖ₑ ^ 2))
      let gap := G ^ (-2 : ℤ) - 1 - (eta1 L β).toReal + (boundaryMass L β).toReal
      0 < G ∧ 0 < χ ∧ susceptibility L β < ⊤ ∧
      eta1 L β < ⊤ ∧ boundaryMass L β < ⊤ ∧ 0 ≤ gap ∧
      ∀ θ : UnitAddTorus (Fin 6), 0 < phi L β θ ∧
        (∀ A D : Finset (Fin 6 → ℤ), A.Nonempty → D.Nonempty →
          Summable (fun z => mFourier z θ * (full A (D.image (· + z)) : ℂ)) ∧
          Summable (fun z => mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) ∧
          Kfull θ A D = Jhat θ ^ 2 * ((phi L β θ / G ^ 2 : ℝ) : ℂ) *
            fourierMark θ A * conj (fourierMark θ D)) ∧
        hs θ ≤ ENNReal.ofReal (G ^ (-2 : ℤ) * gap) ∧
        G ^ (-2 : ℤ) * gap ≤ C * (1 - G + entryJ L ^ 2) ∧
        raw θ ≤ ENNReal.ofReal (C * Real.sqrt (1 - G + entryJ L ^ 2)))
    (h_entry_coarse_alternating_hilbert_schmidt_integral :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal C)
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_walk_heat_kernel :
    ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
      ∀ L : ℕ, 1 ≤ L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
        let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d θ := 1 - (Jhat θ).re
        (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
          ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
        Integrable (fun θ => ‖Jhat θ‖) volume ∧
        (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
        (∀ θ, torusFreqNorm θ ≤ radius / L →
          c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
          d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ))
    (h_entry_stopped_forcing_before_variance_transient :
    ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 2) →
      eta2 L β ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 4) →
      let χ := chiReal L β
      let G := flowG L β
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      |gRate L β| ≤ C * j ∧ |FV| + |FS| ≤ C * j * R)
    (h_entry_initial_walk_comparison :
    ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
      let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d θ := 1 - (Jhat θ).re
      (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
        ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
      Integrable (fun θ => ‖Jhat θ‖) volume ∧
      (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
      (∀ θ, torusFreqNorm θ ≤ radius / L →
        c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
        d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
      (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
      (∀ β : ℝ≥0, β ≤ βe L →
        let χ := chiReal L β
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
      0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0))
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
    ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0)) :
    ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ),
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 →
        let j := entryJ L
        let Ω := j ^ (-(1 / 128 : ℝ))
        let ξ := corrLength L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
        boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
        (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
          R ≤ 4 * Ω →
          let ψ := F22.psiAtFrequency L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
          |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
          |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
        (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
          F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, Ω < torusFreqNorm θ * ξ →
          F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
        (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs) ∧
    ∀ ε > (0 : ℝ), ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      C * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ ε := by
  classical
  clear h_entry_stopped_forcing_before_variance_transient h_entry_initial_walk_comparison
    h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨Bs, S, _, hS, Ls, hs₁, hscalar⟩ := h_entry_coarse_scalar_reciprocal_and_attachment_profiles
  obtain ⟨Br, Cr, _, hCr, Lr, hr₁, hrestored⟩ := h_entry_restored_alternating_kernel_comparison
  obtain ⟨Bh, Ch, _, hCh, Lh, hh₁, hHS⟩ := h_entry_coarse_alternating_hilbert_schmidt_integral
  obtain ⟨Bc, A, cLam, _, hA, hcLam, Lc, hc₁, hcoarse, hclose, _, _⟩ := h_entry_coarse_early_regime
  obtain ⟨Lc', hc', hclose⟩ := hclose (1 / 2) (by norm_num)
  obtain ⟨N, c, radius, hN, hc, hrad, hwalk⟩ := h_entry_walk_heat_kernel
  obtain ⟨q, Q, hq, hQ, hparam⟩ := entry_parameters.2
  let Q' := 2 * Q
  let m := min 1 (c / Q')
  let D := ((2 * A / min 1 c) ^ 3 * ((1 + radius) * Real.exp 1) * 12 ^ 6 * 729 +
    (A / c) ^ 3 * N)
  let S' := 16 * S
  let J := Real.sqrt (16 * N / q)
  let V := 2 * A / m + A / c
  let U := 2 * Cr
  let Cop := U + 3 * (2 * J + 2 + S') + 4 * V + 8
  let T := (2 * A / m) ^ 4 * 12 ^ 6
  let W := (A / c) ^ 4 * Q' ^ 3
  let Cboundary := 8 * ((1 + 2 ^ (7 / 5 : ℝ)) ^ 5 *
    max 1 ((7 / 5 * (5 / 2 + A ^ (3 / 2 : ℝ) * 10)) ^ 5 * (8 / q) ^ 2))
  let Cabs := max (max Ch Cboundary) (continuumC4 + 1)
  let Cb := max 2 (max Bs (max Br (max Bh Bc)))
  have hQ' : 0 < Q' := by dsimp [Q']; positivity
  have hm : 0 < m := lt_min one_pos (div_pos hc hQ')
  have hm₁ : m ≤ 1 := min_le_left _ _
  have hmQ : m * Q' ≤ c := (le_div_iff₀ hQ').mp (min_le_right _ _)
  have hU : 0 < U := by dsimp [U]; positivity
  have hS' : 0 < S' := by dsimp [S']; positivity
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hV : 0 < V := by dsimp [V]; positivity
  have hCop : 0 < Cop := by dsimp [Cop]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hCb : 2 ≤ Cb := le_max_left _ _
  have hBs : Bs ≤ Cb := (le_max_left _ _).trans (le_max_right _ _)
  have hBr : Br ≤ Cb := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hBh : Bh ≤ Cb := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBc : Bc ≤ Cb := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨Cb, Cabs, by linarith, hCh.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Klook hKlook
  let C := Cb + Klook + 1 + S + Cop
  have hCbC : Cb < C := by dsimp [C]; linarith
  have hSC : S ≤ C := by dsimp [C]; linarith
  have hOC : Cop ≤ C := by dsimp [C]; linarith
  have hC₂ : 2 ≤ C := hCb.trans hCbC.le
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le hC₂
  have hRlim : Tendsto entryR atTop atTop := by
    exact tendsto_atTop_mono (fun L => by rw [entryR_eq]; linarith) tendsto_log_rangeCount
  have hj0 := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  have hpow := j_power_limit (a := 1 / 64) (by norm_num)
  have hOpLim : Tendsto (fun L => Cop * entryJ L ^ (1 / 64 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul Cop
  have hsq := squareError_limit S T W
  have hEventually : ∀ᶠ L in atTop, Ls ≤ L ∧ Lr ≤ L ∧ Lh ≤ L ∧ Lc' ≤ L ∧
      32 * C ≤ entryR L ∧ entryJ L ≤ min (q / 2) (radius ^ 2 / (8 / q)) ∧
      D * entryJ L * entryR L ^ 12 ≤ entryJ L ^ (1 / 2 : ℝ) ∧
      Cop * entryJ L ^ (1 / 64 : ℝ) ≤ 1 / 32 ∧ squareError S T W (entryJ L) ≤ 1 := by
    filter_upwards [eventually_ge_atTop Ls, eventually_ge_atTop Lr, eventually_ge_atTop Lh,
      eventually_ge_atTop Lc', hRlim.eventually_ge_atTop (32 * C),
      hj0.eventually (ge_mem_nhds (show 0 < min (q / 2) (radius ^ 2 / (8 / q)) by positivity)),
      eventually_defect D, hOpLim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
      hsq.eventually (ge_mem_nhds zero_lt_one)] with L hLs hLr hLh hLc hR hj hD hO hE
    exact ⟨hLs, hLr, hLh, hLc, hR, hj, hD, hO, hE⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hEventually
  have hLone : 1 ≤ L₀ := hs₁.trans (hL₀ L₀ le_rfl).1
  have hL₁ {L : ℕ} (hL : L₀ ≤ L) : 1 ≤ L := hLone.trans hL
  have hwalk' (L : ℕ) (hL : L₀ ≤ L) := hwalk L (hL₁ hL)
  have hlower {L : ℕ} {b : ℝ≥0} {B : ℝ} (hL : L₀ ≤ L) (hB : B ≤ C)
      (ht : C * entryR L ≤ flowTime L b) : B * entryR L ≤ flowTime L b :=
    (mul_le_mul_of_nonneg_right hB (zero_le_one.trans (one_le_entryR (hL₁ hL)))).trans ht
  have hlook {L : ℕ} {b : ℝ≥0} {k B : ℝ} (hL : L₀ ≤ L) (hk : 0 ≤ k) (hB : B + k ≤ C)
      (ht : C * entryR L ≤ flowTime L b) :
      B * entryR L ≤ flowTime L b - k * Real.log (1 / entryJ L) := by
    have h := hlower hL hB ht
    have hr' : Real.log (1 / entryJ L) ≤ entryR L := by rw [one_div, entryR]; linarith
    nlinarith only [h, mul_le_mul_of_nonneg_left hr' hk]
  have hscalar' (L : ℕ) (hL : L₀ ≤ L) (b : ℝ≥0)
      (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : C * entryR L ≤ flowTime L b) (hu : flowTime L b ≤ entryS0 L) :=
    hscalar L (hL₀ L hL).1 b hb (hlower hL (hBs.trans hCbC.le) ht) hu
      (by simpa only [one_mul] using hlook (B := Bs) (k := 1) hL zero_le_one (by dsimp [C]; linarith) ht)
  have hdata (L : ℕ) (hL : L₀ ≤ L) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : C * entryR L ≤ flowTime L b) (hu : flowTime L b ≤ entryS0 L) :
      (entryJ L)⁻¹ ^ 2 ≤ chiReal L b ∧ 0 < corrLength L b ∧
      q / 2 * (L : ℝ) ^ 2 * chiReal L b ≤ corrLength L b ^ 2 ∧
      corrLength L b ^ 2 ≤ Q' * (L : ℝ) ^ 2 * chiReal L b ∧
      |flowS L b / entryQJ L - 1| ≤ 1 / 2 ∧
      (∀ θ, phi L b θ ≤ A / (1 + chiReal L b * gap L θ)) ∧ 0 < flowLambda L b := by
    have hl := hlower hL (hBc.trans hCbC.le) ht
    have hLc := (hL₀ L hL).2.2.2.1
    have hclose' := hclose L hLc b hb hl hu
    have hSclose : |flowS L b / entryQJ L - 1| ≤ 1 / 2 :=
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hclose'
    obtain ⟨hlow, hhigh, _, _⟩ := hparam L (hL₁ hL)
    obtain ⟨hξlo, hξhi⟩ := scale_estimates (hL₁ hL) hb hlow hhigh hSclose
    have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by have := hL₁ hL; omega)
    have hξ₂ : 0 < corrLength L b ^ 2 := (by positivity :
      0 < q / 2 * (L : ℝ) ^ 2 * chiReal L b).trans_le hξlo
    have hξ : 0 < corrLength L b :=
      lt_of_le_of_ne (corrLength_nonneg L b) (by intro h; simp [← h] at hξ₂)
    obtain ⟨_, _, _, _, _, _, _, hLam, _, _, _, _, henv, _⟩ :=
      (hcoarse L (hc'.trans hLc)).2.2.2 b hb hl hu
    exact ⟨j_inv_le_chi (hL₁ hL) hb (hlower hL hC₂ ht), hξ, hξlo, hξhi, hSclose,
      henv, (mul_pos hcLam (entryJ_pos (hL₁ hL))).trans_le hLam⟩
  have hSquare (L : ℕ) (hL : L₀ ≤ L) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : C * entryR L ≤ flowTime L b) (hu : flowTime L b ≤ entryS0 L) :
      |(∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) - continuumC4| ≤ squareError S T W (entryJ L) := by
    obtain ⟨hχ, hξ, hlo, hhi, _, henv, _⟩ := hdata L hL b hb ht hu
    let j := entryJ L
    let Ω := j ^ (-(1 / 128 : ℝ))
    have hj := entryJ_pos (hL₁ hL)
    obtain ⟨hΩ, hΩ₂⟩ := omega_bounds hj (Auxiliary521.entryJ_lt_one (hL₁ hL)).le
    have hΩpos : 0 < Ω := zero_lt_one.trans_le hΩ
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL₁ hL
    have hjq : j ≤ q / 2 := (le_min_iff.mp (hL₀ L hL).2.2.2.2.2.1).1
    have hξΩ : Ω ≤ corrLength L b := by
      refine (sq_le_sq₀ hΩpos.le hξ.le).mp (hΩ₂.trans ?_)
      calc
        _ = j * j⁻¹ ^ 2 := by dsimp [j]; field_simp
        _ ≤ q / 2 * (L : ℝ) ^ 2 * chiReal L b := by
          gcongr
          exact hjq.trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
        _ ≤ _ := hlo
    have hnear (θ : Freq) (hθ : torusFreqNorm θ * corrLength L b < Ω) :
        |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L b) ^ 2 / 12| ≤
          S * Ω ^ 4 * Real.sqrt j := by
      have hr := max_le hΩ hθ.le
      have h := hscalar' L hL b hb ht hu θ (hr.trans (by linarith))
      exact h.2.2.2.2.2.1.trans (by gcongr)
    have hwl := hwalk' L hL
    exact square_error_bound (hL₁ hL) hb hT hW hξ
      (hξΩ.trans (le_mul_of_one_le_left hξ.le (by linarith [Real.pi_gt_three]))) hnear
      (square_tail (hL₁ hL) hb (hlower hL hC₂ ht) hA hc hQ' hm hm₁ hΩpos
        hξ hhi hmQ (fun θ hθ => (hwl.2.2.2.1 θ hθ).1) hwl.2.2.2.2 henv)
  have hpackage (L : ℕ) (hL : L₀ ≤ L) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht' : C * entryR L ≤ flowTime L b) (hu' : flowTime L b ≤ entryS0 L) :
      let j := entryJ L
      let Ω := j ^ (-(1 / 128 : ℝ))
      let ξ := corrLength L b
      let B := markedBlock L b (fun _ _ _ _ => 1)
      let hsB θ := volumeBiased L b (finLift fun A => volumeBiased L b (finLift fun D =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L b (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      Cb * entryR L ≤ flowTime L b - Klook * Real.log (1 / j) ∧
      boundaryMass L b ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
      (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
        R ≤ 4 * Ω →
        let ψ := F22.psiAtFrequency L b θ
        Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧
        ψ / C ≤ phi L b θ ∧ phi L b θ ≤ C * ψ ∧ ‖markRayleigh L b θ‖ ≤ C * ψ ∧
        |(phi L b θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
        |F22.scalarAttachmentRatio L b θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
      (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
        F22.operatorProfileError L b θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
      (∀ θ, Ω < torusFreqNorm θ * ξ →
        F22.clusterOperatorNorm L b θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
      (∀ θ, F22.clusterOperatorNorm L b θ B ≤ 33 / 32) ∧
      (∫⁻ θ, hsB θ ∂nuMeasure L b) ≤ ENNReal.ofReal Cabs ∧
      (∫⁻ θ, ENNReal.ofReal (phi L b θ ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal Cabs := by
    obtain ⟨hχ, hξ, hlo, hhi, hSclose, henv, _⟩ := hdata L hL b hb ht' hu'
    have hLc := (hL₀ L hL).2.2.2.1
    have hl := hlower hL (hBc.trans hCbC.le) ht'
    obtain ⟨hG, _, hw, _⟩ := hcoarse L (hc'.trans hLc)
    have hg := hG b hb hl hu'
    let j := entryJ L
    let Ω := j ^ (-(1 / 128 : ℝ))
    have hj := entryJ_pos (hL₁ hL)
    have hj₁ := (Auxiliary521.entryJ_lt_one (hL₁ hL)).le
    have hwl := hwalk' L hL
    obtain ⟨hg₁, hdef⟩ := flow_defect (hL₁ hL) hb hu' hA hc hrad hN
      hwl.2.1 hwl.2.2.1 (fun θ hθ => (hwl.2.2.2.1 θ hθ).1) hwl.2.2.2.2 henv
    have hdef' : 1 - flowG L b ≤ j ^ (1 / 2 : ℝ) :=
      hdef.trans (hL₀ L hL).2.2.2.2.2.2.1
    have hrecip (θ : Freq) (hθ : max 1 (torusFreqNorm θ * corrLength L b) ≤ 4 * Ω) :=
      (hscalar' L hL b hb ht' hu' θ hθ).2.2.2.2.2.1
    have hraw (θ : Freq) :
        F22.clusterOperatorNorm L b θ
          (fun f => Bhat L b f - rawWeight L b θ • markProjection L b θ f) ≤
          ENNReal.ofReal (Cr * Real.sqrt (1 - flowG L b + entryJ L ^ 2)) :=
      ((hrestored L (hL₀ L hL).2.1 b hb (hlower hL (hBr.trans hCbC.le) ht') hu').2.2.2.2.2.2 θ).2.2.2.2
    obtain ⟨hop, htailop, hglobal⟩ := coarse_operator_bounds (hL₁ hL) hb hA hc hq hN hrad hCr hS hm hm₁
      hmQ hg (sub_nonneg.mp hg₁) hdef' (le_min_iff.mp (hL₀ L hL).2.2.2.2.2.1).2 hχ hξ hlo hhi
      hwl.2.2.2.1 hwl.2.2.2.2 henv hrecip hraw
    have hoprate : ENNReal.ofReal (Cop * j ^ (1 / 64 : ℝ)) ≤
        ENNReal.ofReal (C * j ^ (1 / 288 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul hOC (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num))
        (Real.rpow_nonneg hj.le _) hC.le
    have hsq : (∫⁻ θ, ENNReal.ofReal (phi L b θ ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal Cabs := by
      have hcont : Continuous (fun θ : Freq => phi L b θ ^ 4) := (Auxiliary215.continuous_phi hb).pow 4
      have hint : Integrable (fun θ : Freq => phi L b θ ^ 4) (nuMeasure L b) :=
        hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal ((by
        linarith [(abs_le.mp ((hSquare L hL b hb ht' hu').trans (hL₀ L hL).2.2.2.2.2.2.2.2)).2] :
        (∫ θ, phi L b θ ^ 4 ∂nuMeasure L b) ≤ continuumC4 + 1).trans (le_max_right _ _))
    refine ⟨hlook (B := Cb) hL hKlook (by dsimp [C]; linarith) ht', ?_, ?_,
      (fun θ hθ => (hop θ hθ).trans hoprate),
      (fun θ hθ => (htailop θ hθ).trans hoprate), ?_, ?_, hsq⟩
    · exact (boundary_bound (hL₁ hL) hb (hlower hL hC₂ ht') hA hq
        (hparam L (hL₁ hL)).2.2.1 hg (hw b hb hl hu') hSclose).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)))
    · intro θ
      dsimp only
      intro hθ
      obtain ⟨hsum, _, hlo', hhi', hray, hrec, hatt⟩ := hscalar' L hL b hb ht' hu' θ hθ
      have hψ : 0 ≤ F22.psiAtFrequency L b θ := by rw [psi_formula]; positivity
      have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg
        (by rw [one_div]; exact (one_le_inv_iff₀).mpr ⟨hj, hj₁⟩)
      refine ⟨hsum, (div_le_div_of_nonneg_left hψ hS hSC).trans hlo', hhi'.trans ?_,
        hray.trans ?_, hrec.trans ?_, hatt.trans ?_⟩ <;> gcongr
    · intro θ
      refine (hglobal θ).trans ?_
      have hh : (1 : ℝ) + Cop * j ^ (1 / 64 : ℝ) ≤ 33 / 32 := by
        linarith [(hL₀ L hL).2.2.2.2.2.2.2.1]
      exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
        norm_num)
    · exact (hHS L (hL₀ L hL).2.2.1 b hb (hlower hL (hBh.trans hCbC.le) ht') hu').trans
        (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C, hCbC, L₀, hLone, ?_⟩
  intro L hL
  have hR := one_le_entryR (hL₁ hL)
  have ht₀ : C * entryR L ≤ entryS0 L / 32 := by
    rw [entryS0, le_div_iff₀ (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right (hL₀ L hL).2.2.2.2.1
      (zero_le_one.trans hR)]
  refine ⟨ht₀, fun b hb ht hu => hpackage L hL b hb (ht₀.trans ht) hu, ?_, ?_⟩
  · intro b hb ht hu
    exact hpackage L hL b hb ht
      (hu.le.trans (div_le_self (by rw [entryS0]; positivity) (by norm_num)))
  · intro ε hε
    obtain ⟨Lε, hLε⟩ := eventually_atTop.mp ((eventually_ge_atTop L₀).and
      (hsq.eventually (ge_mem_nhds (mul_pos hε hC4))))
    refine ⟨Lε, (hLε Lε le_rfl).1, ?_⟩
    intro L hL b hb ht hu
    obtain ⟨hL', hsmall⟩ := hLε L hL
    have hLam := (hdata L hL' b hb ht hu).2.2.2.2.2.2
    exact square_ratio_close (hL₁ hL') hb
      ((mul_pos hC (zero_lt_one.trans_le (one_le_entryR (hL₁ hL')))).trans_le ht)
      hLam ((hSquare L hL' b hb ht hu).trans hsmall)

end Z6
