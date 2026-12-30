module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesAux2
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Bridge.Law
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Entry strict variance, bounded moments and quantitative profiles: helper lemmas

Scalar closeness, monotonicity of the entry predicates in their constants, and the window facts
used by the conditional theorem.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2227

theorem entryStrictVarFresh_scalar_closeness (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G V t : ℝ, |G - 1| + |V - 1| + |t - 1| ≤ δ →
      |Real.sqrt V / G - 1| ≤ ε ∧ |V ^ 2 / t ^ 3 - 1| ≤ ε := by
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => (Real.sqrt p.2.1 / p.1, p.2.1 ^ 2 / p.2.2 ^ 3))
      ((1 : ℝ), (1 : ℝ), (1 : ℝ)) := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact (Real.continuous_sqrt.continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt).div
        continuous_fst.continuousAt (by norm_num)
    · exact (((continuous_fst.comp continuous_snd).pow 2).continuousAt).div
        ((continuous_snd.comp continuous_snd).pow 3).continuousAt (by norm_num)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ / 2, by positivity, fun G V t hs => ?_⟩
  have hd : dist (G, V, t) ((1 : ℝ), (1 : ℝ), (1 : ℝ)) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq]
    have := abs_nonneg (G - 1)
    have := abs_nonneg (V - 1)
    have := abs_nonneg (t - 1)
    refine max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have h2 := h hd
  rw [Prod.dist_eq, max_lt_iff] at h2
  simp only [Real.dist_eq] at h2
  have e1 : Real.sqrt 1 / 1 = 1 := by simp
  have e2 : (1 : ℝ) ^ 2 / 1 ^ 3 = 1 := by norm_num
  rw [e1] at h2
  rw [e2] at h2
  exact ⟨h2.1.le, h2.2.le⟩

/-- The scale `R` is eventually larger than any fixed bound. -/
theorem entryStrictVarFresh_R_large (a : ℝ) :
    ∃ L1 : ℕ, 1 ≤ L1 ∧ ∀ L : ℕ, L1 ≤ L → a ≤ entryR L := by
  have hev : ∀ᶠ L : ℕ in atTop, a ≤ Real.log (rangeCount L) :=
    tendsto_log_rangeCount.eventually_ge_atTop _
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hev
  refine ⟨max L2 1, le_max_right _ _, fun L hL => ?_⟩
  have := hL2 L (le_trans (le_max_left _ _) hL)
  rw [entryR_eq]
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ rangeCount L by
    exact_mod_cast rangeCount_pos (le_trans (le_max_right _ _) hL))]

/-- `j (1 + R²)` tends to zero. -/
theorem entryStrictVarFresh_jR_small (η : ℝ) (hη : 0 < η) :
    ∃ L1 : ℕ, 1 ≤ L1 ∧ ∀ L : ℕ, L1 ≤ L → entryJ L * (1 + entryR L ^ 2) ≤ η := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 0 / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsum : Tendsto (fun x : ℝ => (2 * Real.log x ^ 0 + 2 * Real.log x ^ 1 + Real.log x ^ 2) /
      (1 * x + 0)) atTop (nhds 0) := by
    have := ((h0.const_mul 2).add (h1.const_mul 2)).add h2
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have hD : Tendsto (fun L : ℕ => ((rangeCount L : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun L =>
      (Nat.le_mul_of_pos_left L (by norm_num)).trans (two_mul_le_rangeCount L)) tendsto_id)
  have hT := hsum.comp hD
  have hev := hT.eventually (ge_mem_nhds hη)
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hev
  refine ⟨max L2 1, le_max_right _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have := hL2 L (le_trans (le_max_left _ _) hL)
  simp only [Function.comp] at this
  have hDpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
  refine le_trans (le_of_eq ?_) this
  rw [entryJ, entryR_eq]
  field_simp
  ring

theorem entryStrictVarFresh_log_le_R {L : ℕ} (hL : 1 ≤ L) :
    0 ≤ Real.log (1 / entryJ L) ∧ Real.log (1 / entryJ L) ≤ entryR L := by
  have e : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  rw [e, entryR_eq]
  refine ⟨Real.log_nonneg (by exact_mod_cast rangeCount_pos hL), by linarith⟩

theorem entryStrictVarFresh_energy_mono {Cb Cb' C C' : ℝ} {L : ℕ}
    (hCb : Cb ≤ Cb') (hC : C ≤ C') (hR : 0 ≤ entryR L) (h : EntryBoundedEnergy Cb C L) :
    EntryBoundedEnergy Cb' C' L := by
  intro β hβ h1 h2
  obtain ⟨a, b⟩ := h β hβ (le_trans (mul_le_mul_of_nonneg_right hCb hR) h1) h2
  exact ⟨a, b.trans hC⟩

theorem entryStrictVarFresh_weak_mono {Cb Cb' C C' : ℝ} {L : ℕ}
    (hCb : Cb ≤ Cb') (hC : C ≤ C') (hR : 0 ≤ entryR L) (h : EntryWeakThreeHalves Cb C L) :
    EntryWeakThreeHalves Cb' C' L := by
  intro β hβ h1 h2
  exact (h β hβ (le_trans (mul_le_mul_of_nonneg_right hCb hR) h1) h2).trans
    (ENNReal.ofReal_le_ofReal hC)

theorem entryStrictVarFresh_op_mono {Cb Cb' Cabs Cabs' Klook C C' : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (hC0 : 0 < C) (hCabs : Cabs ≤ Cabs') (hC : C ≤ C')
    (hbig : (Cb' + Klook) * entryR L ≤ entryS0 L / 32) (hKlook : 0 ≤ Klook)
    (h : EntryOperatorProfiles Cb Cabs Klook C L) : EntryOperatorProfiles Cb' Cabs' Klook C' L := by
  intro β hβ h1 h2
  obtain ⟨-, f2, f3, f4, f5, f6, f7, f8⟩ := h β hβ h1 h2
  obtain ⟨hlog0, hlogR⟩ := entryStrictVarFresh_log_le_R hL
  have hj0 : 0 < entryJ L := entryJ_pos hL
  refine ⟨?_, f2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCabs
    (by positivity))), ?_, ?_, ?_, f6, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hlogR hKlook
    nlinarith
  · intro θ
    have := f3 θ
    simp only at this ⊢
    intro hR
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := this hR
    have hψ : 0 ≤ F22.psiAtFrequency L β θ := by
      unfold F22.psiAtFrequency profilePsi
      positivity
    have hR4 : 0 ≤ max 1 (torusFreqNorm θ * corrLength L β) ^ 4 := by positivity
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (div_le_div_of_nonneg_left hψ hC0 hC) s2
    · exact s3.trans (mul_le_mul_of_nonneg_right hC hψ)
    · exact s4.trans (mul_le_mul_of_nonneg_right hC hψ)
    · refine s5.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_right hC hR4
    · exact s6.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hR4) hj0.le) hlog0)
  · intro θ hθ
    exact (f4 θ hθ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC
      (by positivity)))
  · intro θ hθ
    exact (f5 θ hθ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC
      (by positivity)))
  · exact f7.trans (ENNReal.ofReal_le_ofReal hCabs)
  · exact f8.trans (ENNReal.ofReal_le_ofReal hCabs)

theorem entryStrictVarFresh_pos_of_time {L : ℕ} {β : ℝ≥0} (h : 1 ≤ flowTime L β) :
    0 < β := by
  by_contra hb
  have h0 : β = 0 := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ β) with h0 | h0
    · exact h0.symm
    · exact absurd h0 hb
  subst h0
  have : flowTime L (((0 : ℝ≥0) : ℝ)) = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  rw [this] at h
  norm_num at h

theorem entryStrictVarFresh_rest_facts {L : ℕ} {β : ℝ≥0} (hL1 : 1 ≤ L)
    {c1 C1 Cabs2 Cop H : ℝ} (hc1 : 0 < c1) (hC1 : 0 < C1) (hCabs2 : 0 < Cabs2)
    (hHc1 : 1 / c1 ≤ H) (hH2 : 2 ≤ H) (hHC1 : C1 ≤ H) (hHC1' : 3 * C1 ^ 2 ≤ H)
    (hHCop : Cop ≤ H) (hHCabs : 6 * Cabs2 ≤ H)
    (hlam1 : c1 * entryJ L ≤ flowLambda L β) (hlam2 : flowLambda L β ≤ C1 * entryJ L)
    (hG1 : |flowG L β - 1| ≤ 1 / 2) (hV1 : |flowV L β - 1| ≤ 1 / 2)
    (hrates : |gRate L β| + |vRate L β| + |uRate L β| ≤ C1 * entryJ L)
    (hvar1 : eta1 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (C1 * entryJ L ^ 2))
    (hvar2 : eta2 L β ≤ ENNReal.ofReal (C1 * entryJ L ^ 2 * entryR L ^ 2))
    (hjR : C1 * (entryJ L * (1 + entryR L ^ 2)) ≤ 1)
    (hTD : timeDeriv L (flowLambda L) β =
      (2 * vRate L β - 3 * uRate L β) * flowLambda L β)
    (hbm : boundaryMass L β ≤ ENNReal.ofReal (Cabs2 * entryJ L ^ 2))
    (herr : ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * entryJ L ^ (-(1 / 128 : ℝ)) →
      F22.operatorProfileError L β k ≤ ENNReal.ofReal (Cop * entryJ L ^ (1 / 288 : ℝ)))
    (hopΩ : ∀ k, entryJ L ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (Cop * entryJ L ^ (1 / 288 : ℝ)))
    (hop33 : ∀ k, F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32)
    (hhsB : (∫⁻ k, volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z k *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2)) ∂nuMeasure L β) ≤
      ENNReal.ofReal Cabs2)
    (hphi4 : (∫⁻ k, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs2) :
    let j := entryJ L
    let hsB (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
      volumeBiased L β (finLift fun D =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
    j / H ≤ flowLambda L β ∧ flowLambda L β ≤ H * j ∧
    H⁻¹ ≤ flowG L β ∧ flowG L β ≤ H ∧ H⁻¹ ≤ flowV L β ∧ flowV L β ≤ H ∧
    |gRate L β| + |vRate L β| + |uRate L β| ≤ H * j ∧
    |timeDeriv L (flowLambda L) β| ≤ H * j ^ 2 ∧
    eta1 L β + eta2 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (H * j) ∧
    boundaryMass L β ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
    (∫⁻ k, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal H ∧
    (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
      F22.operatorProfileError L β k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
    (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
    (∀ k, F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32) ∧
    (∫⁻ k, hsB k ∂nuMeasure L β) ≤ ENNReal.ofReal (H / flowG L β ^ 4) := by
  intro j hsB
  have hjpos : 0 < j := entryJ_pos hL1
  have hjle : j ≤ 1 := by
    have := Auxiliary269.entryJ_le hL1
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    refine le_trans this ?_
    rw [div_le_one (by positivity)]
    linarith
  have hR1 := one_le_entryR hL1
  have hGb := abs_le.1 hG1
  have hVb := abs_le.1 hV1
  have hHinv : H⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hH2
  have hlam0 : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc1 hjpos) hlam1
  have hjH : 0 ≤ H * j := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ c1 * H := by
      have := (div_le_iff₀ hc1).1 hHc1
      linarith
    nlinarith
  · exact hlam2.trans (mul_le_mul_of_nonneg_right hHC1 hjpos.le)
  · linarith [hGb.1]
  · linarith [hGb.2]
  · linarith [hVb.1]
  · linarith [hVb.2]
  · exact hrates.trans (mul_le_mul_of_nonneg_right hHC1 hjpos.le)
  · rw [hTD, abs_mul, abs_of_pos hlam0]
    have h1 : |2 * vRate L β - 3 * uRate L β| ≤ 3 * (|vRate L β| + |uRate L β|) := by
      have := abs_sub (2 * vRate L β) (3 * uRate L β)
      rw [abs_mul, abs_mul] at this
      simp only [abs_two, abs_of_pos (show (0 : ℝ) < 3 by norm_num)] at this
      have := abs_nonneg (vRate L β); have := abs_nonneg (uRate L β)
      linarith
    have h2 : |vRate L β| + |uRate L β| ≤ C1 * j := by
      have := abs_nonneg (gRate L β); linarith
    calc _ ≤ 3 * (C1 * j) * (C1 * j) := by
          apply mul_le_mul _ hlam2 hlam0.le (by positivity)
          linarith
      _ = (3 * C1 ^ 2) * j ^ 2 := by ring
      _ ≤ H * j ^ 2 := mul_le_mul_of_nonneg_right hHC1' (by positivity)
  · calc eta1 L β + eta2 L β + (⨆ k, markVariance L β k)
        = (eta1 L β + (⨆ k, markVariance L β k)) + eta2 L β := by ring
      _ ≤ ENNReal.ofReal (C1 * j ^ 2) + ENNReal.ofReal (C1 * j ^ 2 * entryR L ^ 2) :=
          add_le_add hvar1 hvar2
      _ = ENNReal.ofReal (C1 * j ^ 2 + C1 * j ^ 2 * entryR L ^ 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (H * j) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : C1 * j ^ 2 + C1 * j ^ 2 * entryR L ^ 2 =
              (C1 * (j * (1 + entryR L ^ 2))) * j := by ring
          rw [h3]
          calc _ ≤ 1 * j := mul_le_mul_of_nonneg_right hjR hjpos.le
            _ ≤ H * j := mul_le_mul_of_nonneg_right (by linarith) hjpos.le
  · refine hbm.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : j ^ 2 ≤ j ^ (3 / 5 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hjpos hjle (show (3 / 5 : ℝ) ≤ 2 by norm_num)
      simpa using this
    have : 0 ≤ j ^ (3 / 5 : ℝ) := by positivity
    calc Cabs2 * j ^ 2 ≤ Cabs2 * j ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_left h3 hCabs2.le
      _ ≤ H * j ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) this
  · exact hphi4.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro k hk
    refine (herr k hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHCop ?_))
    positivity
  · intro k hk
    refine (hopΩ k hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHCop ?_))
    positivity
  · exact hop33
  · refine hhsB.trans (ENNReal.ofReal_le_ofReal ?_)
    have hGpos : 0 < flowG L β := by linarith [hGb.1]
    have hG4 : flowG L β ^ 4 ≤ 6 := by
      have h32 : flowG L β ≤ 3 / 2 := by linarith [hGb.2]
      have := pow_le_pow_left₀ hGpos.le h32 4
      norm_num at this
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hGpos 4]

theorem entryStrictVarFresh_var_eps {L : ℕ} {β : ℝ≥0} {c1 C1 ε : ℝ}
    (hC1 : 0 < C1) (hε : 0 < ε) (hL1 : 1 ≤ L)
    (hlam1 : c1 * entryJ L ≤ flowLambda L β)
    (hvar1 : eta1 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (C1 * entryJ L ^ 2))
    (hvar2 : eta2 L β ≤ ENNReal.ofReal (C1 * entryJ L ^ 2 * entryR L ^ 2))
    (hjR : entryJ L * (1 + entryR L ^ 2) ≤ ε * c1 / C1) :
    eta1 L β + eta2 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (ε * flowLambda L β) := by
  have hjpos : 0 < entryJ L := entryJ_pos hL1
  calc eta1 L β + eta2 L β + (⨆ k, markVariance L β k)
      = (eta1 L β + (⨆ k, markVariance L β k)) + eta2 L β := by ring
    _ ≤ ENNReal.ofReal (C1 * entryJ L ^ 2) +
        ENNReal.ofReal (C1 * entryJ L ^ 2 * entryR L ^ 2) := add_le_add hvar1 hvar2
    _ = ENNReal.ofReal (C1 * entryJ L ^ 2 + C1 * entryJ L ^ 2 * entryR L ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (ε * flowLambda L β) := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : C1 * entryJ L ^ 2 + C1 * entryJ L ^ 2 * entryR L ^ 2 =
            (C1 * (entryJ L * (1 + entryR L ^ 2))) * entryJ L := by ring
        rw [h3]
        have h4 : C1 * (entryJ L * (1 + entryR L ^ 2)) ≤ ε * c1 := by
          have := mul_le_mul_of_nonneg_left hjR hC1.le
          rwa [mul_div_cancel₀ _ hC1.ne'] at this
        calc _ ≤ (ε * c1) * entryJ L := mul_le_mul_of_nonneg_right h4 hjpos.le
          _ = ε * (c1 * entryJ L) := by ring
          _ ≤ ε * flowLambda L β := mul_le_mul_of_nonneg_left hlam1 hε.le

theorem entryStrictVarFresh_strict {L : ℕ} {C1 : ℝ} (hC1 : 0 < C1) (hL1 : 1 ≤ L)
    (h : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      eta1 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (C1 * entryJ L ^ 2) ∧
      eta2 L β ≤ ENNReal.ofReal (C1 * entryJ L ^ 2 * entryR L ^ 2)) :
    EntryStrictVariance (2 * C1) L := by
  intro β hβ h1 h2
  obtain ⟨hv1, hv2⟩ := h β hβ h1 h2
  have hR1 := one_le_entryR hL1
  calc eta1 L β + eta2 L β + (⨆ k, markVariance L β k)
      = (eta1 L β + (⨆ k, markVariance L β k)) + eta2 L β := by ring
    _ ≤ ENNReal.ofReal (C1 * entryJ L ^ 2) +
        ENNReal.ofReal (C1 * entryJ L ^ 2 * entryR L ^ 2) := add_le_add hv1 hv2
    _ = ENNReal.ofReal (C1 * entryJ L ^ 2 + C1 * entryJ L ^ 2 * entryR L ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * C1 * entryJ L ^ 2 * entryR L ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have : 1 ≤ entryR L ^ 2 := one_le_pow₀ hR1
        have h0 : 0 ≤ C1 * entryJ L ^ 2 := by positivity
        nlinarith

theorem entryStrictVarFresh_corrLength_pos {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hS : 0 < flowS L β) : 0 < corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  unfold corrLength
  apply Real.sqrt_pos.2
  have : xiSqReal L β = flowS L β * chiReal L β := by
    unfold flowS
    rw [div_mul_cancel₀ _ hχ.ne']
  rw [this]
  exact mul_pos hS hχ

theorem entryStrictVarFresh_B_lambda {L : ℕ} {β : ℝ≥0} {ε δ : ℝ} (hqJ : 0 < entryQJ L)
    (hS : 0 < flowS L β)
    (hδ : ∀ G V t : ℝ, |G - 1| + |V - 1| + |t - 1| ≤ δ →
      |Real.sqrt V / G - 1| ≤ ε ∧ |V ^ 2 / t ^ 3 - 1| ≤ ε)
    (hcl : |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ δ) :
    |flowB L β - 1| ≤ ε ∧
      |flowLambda L β / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε := by
  obtain ⟨h1, h2⟩ := hδ _ _ _ hcl
  refine ⟨h1, ?_⟩
  have hC4 : continuumC4 ≠ 0 := by
    unfold continuumC4
    positivity
  have e : flowLambda L β / (continuumC4 / entryQJ L ^ 3) =
      flowV L β ^ 2 / (flowS L β / entryQJ L) ^ 3 := by
    unfold flowLambda
    field_simp
  rw [e]
  exact h2

theorem entryStrictVarFresh_integrable_phi4 {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {C : ℝ}
    (h : (∫⁻ k, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal C) :
    Integrable (fun θ => phi L β θ ^ 4) (nuMeasure L β) := by
  have hc : Continuous fun θ : UnitAddTorus (Fin 6) => phi L β θ ^ 4 :=
    (Auxiliary214.continuous_phi hβ).pow 4
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun θ => by positivity)]
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

theorem entryStrictVarFresh_mono_C {a C C' x : ℝ} (h : a ≤ C * x) (hC : C ≤ C')
    (hx : 0 ≤ x) : a ≤ C' * x := h.trans (mul_le_mul_of_nonneg_right hC hx)

theorem entryStrictVarFresh_marked_clause {L : ℕ} {β : ℝ≥0} (hL1 : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {Bm H Cmark : ℝ} (hB : 0 < Bm) (hH : 0 < H)
    (hCmark : Cmark = 8 * Real.sqrt (Bm * H))
    (hm2 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal Bm)
    (hm4 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 4) ≤
      ENNReal.ofReal Bm)
    (hvar : eta1 L β + eta2 L β + ⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ ≤
      ENNReal.ofReal (H * entryJ L)) :
    ∀ θ : UnitAddTorus (Fin 6),
      let X := fourierMark θ
      let Z := normalizedVolume L β
      let D (n : ℕ) := finLift (attachRate L β n)
      let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
      let residual := markResidual L β θ
      let f₁ A := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
      let f₂ A := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
      let f₃ A := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
      let e₁ := volumeBiasedReal L β f₁ + 2 * (clusterInner L β (ZX 1) residual).re
      let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
        2 * (clusterInner L β (ZX 2) residual).re
      Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
      Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
      Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
      (∀ n ∈ [1, 2], Integrable (fun q => conj (ZX n q.1) * residual q.1) (rootedLaw L β)) ∧
      |e₁| + |e₂| ≤ Cmark * Real.sqrt (entryJ L) := by
  intro θ
  have hjpos : 0 < entryJ L := entryJ_pos hL1
  have key := entryStrictVar_marked_error hL1 hβ hB.le (by positivity) hm2 hm4 hvar θ
  dsimp only at key ⊢
  obtain ⟨a, b, c, d, e⟩ := key
  refine ⟨a, b, c, d, e.trans (le_of_eq ?_)⟩
  rw [hCmark, Real.sqrt_mul hB.le, Real.sqrt_mul hH.le]
  ring

theorem entryStrictVarFresh_vb_pow_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) {C : ℝ}
    (h : (volumeMoment L β (j + 1)).toReal / (chiReal L β * zetaReal L β ^ j) ≤ C) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j) ≤
      ENNReal.ofReal C := by
  rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ j]
  exact ENNReal.ofReal_le_ofReal h

theorem entryStrictVarFresh_R_facts {R Cb Klook : ℝ} (hCb : 0 < Cb) (hK : 0 ≤ Klook)
    (hR : 32 * (Cb + Klook + 1) ≤ R) :
    32 ≤ R ∧ Cb * R ≤ R * R / 32 ∧ (Cb + Klook) * R ≤ R * R / 32 ∧
      Klook * R ≤ R * R / 32 := by
  have hR32 : 32 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have h := mul_le_mul_of_nonneg_right hR hR0
  have h1 : 0 ≤ Cb * R := mul_nonneg hCb.le hR0
  have h2 : 0 ≤ Klook * R := mul_nonneg hK hR0
  refine ⟨hR32, ?_, ?_, ?_⟩ <;> nlinarith

end Auxiliary2227
end Z6
