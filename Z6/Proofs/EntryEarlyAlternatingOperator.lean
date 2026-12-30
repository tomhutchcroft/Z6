module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-!
# Early alternating operator

The common-boundary and restored-kernel estimates give the two coarse bounds. The profile
estimates on both time intervals are preserved when their constant is increased to put all
lookbacks in the common coarse window.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

private theorem entryOperator_fit (C : ℝ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → C * entryR L ≤ entryS0 L / 32 := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (32 * C)] with L hL hlog
  have hR : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR hL)
  have hC : 32 * C ≤ entryR L := by rw [entryR_eq]; linarith
  rw [entryS0, le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
  linarith only [mul_le_mul_of_nonneg_right hC hR]

private theorem entryOperator_lookback {Cb K C t : ℝ} {L : ℕ}
    (hK : 0 ≤ K) (hC : Cb + K ≤ C) (hR : 0 ≤ entryR L) (ht : C * entryR L ≤ t) :
    Cb * entryR L ≤ t - K * Real.log (1 / entryJ L) := by
  have hlog : Real.log (1 / entryJ L) ≤ entryR L := by
    rw [one_div, entryR]
    linarith
  rw [le_sub_iff_add_le]
  calc
    _ ≤ Cb * entryR L + K * entryR L :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hK)
    _ = (Cb + K) * entryR L := (add_mul _ _ _).symm
    _ ≤ t := (mul_le_mul_of_nonneg_right hC hR).trans ht

set_option linter.unusedVariables false in
/-- The raw bounds are on the full coarse window. The finite list is represented by its longest
lookback, and EntryOperatorProfiles supplies the common profile estimates on [s₀/32,s₀]. -/
theorem entry_early_alternating_operator_of_inputs
    (h_entry_operator_common_boundary_mass :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      boundaryMass L β ≤ ENNReal.ofReal (C * entryJ L ^ 2))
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
    (h_entry_operator_profiles_and_coarse_lookbacks :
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
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ ε) :
    ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let G := flowG L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let raw (θ : UnitAddTorus (Fin 6)) :=
        F22.clusterOperatorNorm L β θ (fun f => B f -
          (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
      0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧
      boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧
      ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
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
        (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs := by
  obtain ⟨bm, M, hbm, hM, Nm, hNm, hmass⟩ := h_entry_operator_common_boundary_mass
  obtain ⟨bk, D, -, hD, Nk, -, hkernel⟩ := h_entry_restored_alternating_kernel_comparison
  obtain ⟨bp, A, hbp, -, hprofiles⟩ := h_entry_operator_profiles_and_coarse_lookbacks
  let Cb := max bm bk
  let Cabs := max (max M D) A
  have hM' : M ≤ Cabs := (le_max_left M D).trans (le_max_left _ _)
  have hD' : D ≤ Cabs := (le_max_right M D).trans (le_max_left _ _)
  have hA' : A ≤ Cabs := le_max_right _ _
  refine ⟨Cb, Cabs, hbm.trans_le (le_max_left _ _), hM.trans_le hM', ?_, ?_⟩
  · refine ⟨max Nm Nk, hNm.trans (le_max_left _ _), ?_⟩
    intro L hL β hβ ht hs
    obtain ⟨hm, hk⟩ := max_le_iff.mp hL
    have hR : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR (hNm.trans hm))
    have hm' := hmass L hm β hβ
      ((mul_le_mul_of_nonneg_right (le_max_left bm bk) hR).trans ht) hs
    obtain ⟨hG, -, -, -, -, hgap, hθ⟩ := hkernel L hk β hβ
      ((mul_le_mul_of_nonneg_right (le_max_right bm bk) hR).trans ht) hs
    refine ⟨hG, ?_, hm'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hM' (sq_nonneg _))), ?_⟩
    · -- At zero frequency the upper bound on the nonnegative gap fixes the sign.
      have hpow : 0 ≤ flowG L β ^ (-2 : ℤ) := (zpow_pos hG _).le
      exact nonneg_of_mul_nonneg_right
        ((mul_nonneg hpow hgap).trans (hθ 0).2.2.2.1) hD
    · intro θ
      exact (hθ θ).2.2.2.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hD' (Real.sqrt_nonneg _)))
  · intro K hK
    obtain ⟨c, hc, N, hN, hp⟩ := hprofiles K hK
    -- Raise the start time to cover the lookback for the common threshold Cb.
    let C := max c (Cb + K + 1)
    have hc' : c ≤ C := le_max_left _ _
    have hC : Cb + K + 1 ≤ C := le_max_right _ _
    have hc0 := hbp.trans hc
    obtain ⟨N', hfit⟩ := entryOperator_fit C
    refine ⟨C, by linarith only [hK, hC], max N N', hN.trans (le_max_left _ _), ?_⟩
    intro L hL
    obtain ⟨hn, hn'⟩ := max_le_iff.mp hL
    have hL1 := hN.trans hn
    have hR : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR hL1)
    have hj := entryJ_pos hL1
    have hlog : 0 ≤ Real.log (1 / entryJ L) := by
      rw [one_div, entryJ, inv_inv]
      exact Real.log_nonneg (by exact_mod_cast rangeCount_pos hL1)
    have hsmall := hfit L hn'
    obtain ⟨-, hlate, hearly, -⟩ := hp L hn
    have hpower := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc'
      (Real.rpow_nonneg hj.le (1 / 288 : ℝ)))
    refine ⟨hsmall, ?_, ?_⟩
    -- Both intervals have exactly the same pointwise estimates.
    all_goals
      intro β hβ hlo hhi
      have ht : C * entryR L ≤ flowTime L β := by
        first | exact hlo | exact hsmall.trans hlo
      have htc := (mul_le_mul_of_nonneg_right hc' hR).trans ht
      first
      | have hpt := hlate β hβ hlo hhi
      | have hpt := hearly β hβ htc hhi
      obtain ⟨-, hm, hscalar, hlow, hhigh, hglobal, hhs, hphi⟩ := hpt
      refine ⟨entryOperator_lookback hK (by linarith only [hC]) hR ht,
        hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA' (sq_nonneg _))),
        ?_, fun θ hθ => (hlow θ hθ).trans hpower, fun θ hθ => (hhigh θ hθ).trans hpower,
        hglobal, hhs.trans (ENNReal.ofReal_le_ofReal hA'),
        hphi.trans (ENNReal.ofReal_le_ofReal hA')⟩
      intro θ R hθ
      obtain ⟨hsum, hl, hu, hmark, hrec, hratio⟩ := hscalar θ hθ
      have hψ : 0 ≤ F22.psiAtFrequency L β θ := by
        unfold F22.psiAtFrequency profilePsi
        positivity
      have hψ' := mul_le_mul_of_nonneg_right hc' hψ
      have hfreq := mul_le_mul_of_nonneg_right hc' (show 0 ≤ R ^ 4 by positivity)
      exact ⟨hsum, (div_le_div_of_nonneg_left hψ hc0 hc').trans hl, hu.trans hψ',
        hmark.trans hψ', hrec.trans (mul_le_mul_of_nonneg_right hfreq (Real.sqrt_nonneg _)),
        hratio.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfreq hj.le) hlog)⟩

end Z6
