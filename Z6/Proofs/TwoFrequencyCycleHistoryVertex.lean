module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import Z6.Proofs.VolumeMarkedFrequencyChange

/-! # The volume-marked vertex on a history window -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2804
noncomputable section

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary2977.VolumeMarkedFrequencyChange

/-- The square of the ball radius is absorbed: `Ω ^ 2 * j ^ (2·10⁻⁵) ≤ j ^ (2·10⁻⁶)`. -/
theorem radius_absorb {j : ℝ} (hj0 : 0 < j) (hj1 : j ≤ 1) :
    (j ^ (-(1 / 1000000 : ℝ))) ^ 2 * j ^ (2 / 100000 : ℝ) ≤ j ^ (0.000002 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← Real.rpow_add hj0]
  exact Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (by norm_num)

set_option linter.unusedVariables false in
/-- The vertex field `vert` of `CoeffDataD L β j D` from the history block (bridge (a)). -/
private theorem vertex_hist {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (M : ℝ) (J : ℕ) :
    ∃ Dv > (0 : ℝ), ∃ j₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 0 < j → j < j₁ →
      Auxiliary2721.BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β →
      ∀ p k : UnitAddTorus (Fin 6),
        torusFreqNorm p * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
        torusFreqNorm k * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
        torusFreqNorm (p + k) * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
        ‖fullVertex L β p k - (vertex L β p k : ℂ)‖ ≤ Dv * j ^ (0.000002 : ℝ) := by
  refine ⟨C₀ * (2 + C₀) ^ 2 + 2 * C₀ * (2 + C₀), by positivity, 1 / 2,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro L β j hL1 hβ hd0 hj1 hblk p k hp0 hk0 hq0
  have hd1 : j ≤ 1 := by linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hprof, h3, -⟩ := hblk
  set Ω := j ^ (-(1 / 1000000 : ℝ)) with hΩdef
  have hΩe : j ^ (-0.000001 : ℝ) = Ω := by rw [hΩdef]; norm_num
  rw [hΩe] at hp0 hk0 hq0
  have hΩ1 : 1 ≤ Ω := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  have hde : j ^ (2 / 100000 : ℝ) ≤ 1 := Real.rpow_le_one hd0.le hd1 (by norm_num)
  have hde0 : 0 ≤ j ^ (2 / 100000 : ℝ) := by positivity
  have hφpos : ∀ θ, 0 < phi L β θ := fun θ =>
    ((phi_bounds hL1 hβ θ).2.2.1).trans_le (phi_bounds hL1 hβ θ).2.2.2
  have hper : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        C₀ * j ^ (2 / 100000 : ℝ) := by
    intro θ hθ
    obtain ⟨-, -, -, h, -⟩ := hprof θ hθ
    refine le_trans ?_ h
    have := abs_nonneg (F22.scalarAttachmentRatio L β θ - 1)
    have := abs_nonneg ((markedKernelHat L β θ).re / phi L β θ ^ 2 - 1)
    have := abs_nonneg ((volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))).toReal /
        phi L β θ ^ 2 - 1 - 2 * F22.psiAtFrequency L β θ)
    have := (F22.operatorProfileError L β θ).toReal_nonneg
    linarith
  have hfb : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      |Real.sqrt (phi L β θ)⁻¹ - Real.sqrt (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)| ≤
          C₀ * j ^ (2 / 100000 : ℝ) ∧
        Real.sqrt (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12) ≤ 2 * Ω := fun θ hθ =>
    freq_bound (hφpos θ) hΩ1 (mul_nonneg (torusFreqNorm_nonneg' θ) (corrLength_nonneg L β)) hθ
      (hper θ hθ)
  have hΩ0 : 0 ≤ Ω := zero_le_one.trans hΩ1
  have hwp : torusFreqNorm p * corrLength L β ≤ 2 * Ω := by linarith
  have hwk : torusFreqNorm k * corrLength L β ≤ 2 * Ω := by linarith
  have hwq : torusFreqNorm (p + k) * corrLength L β ≤ 2 * Ω := by linarith
  let kk : Fin 3 → UnitAddTorus (Fin 6) := ![-(p + k), k, p]
  have hsum : ∑ i, kk i = 0 := by
    simp only [kk, Fin.sum_univ_three]
    simp
  have hwin3 : ∀ i, torusFreqNorm (kk i) * corrLength L β ≤ 2 * Ω := by
    intro i
    fin_cases i
    · show torusFreqNorm (-(p + k)) * corrLength L β ≤ 2 * Ω
      rw [torusFreqNorm_neg']
      exact hwq
    · exact hwk
    · exact hwp
  obtain ⟨-, hQ⟩ := h3 kk hsum hwin3
  set u := normalizedMark L β with hu
  set F : Set (Fin 6 → ℤ) → ℂ := fun A =>
    conj (u (p + k) A) * (normalizedVolume L β A : ℂ) * fourierMark k A * u p A with hFdef
  set sx : UnitAddTorus (Fin 6) → ℝ := fun θ => Real.sqrt (phi L β θ)⁻¹ with hsx
  set c : ℂ := ((sx (p + k) * sx p : ℝ) : ℂ) with hc
  have hF : ∀ A, F A = c * ((normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A) := by
    intro A
    have h1 : (Real.sqrt (phi L β (p + k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hφpos _)).ne'
    have h2 : (Real.sqrt (phi L β p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hφpos _)).ne'
    simp only [F, u, normalizedMark, map_div₀, Complex.conj_ofReal, conj_fourierMark, hc, hsx,
      Fin.prod_univ_three, kk, Real.sqrt_inv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_mul,
      Complex.ofReal_inv]
    field_simp
  have hCI : fullVertex L β p k =
      c * volumeBiasedComplex L β
        (fun _ A => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A) := by
    rw [← vbc_const_mul]
    unfold fullVertex clusterInner
    congr 1
    funext _ A
    rw [← hF A]
    simp only [F, u]
    ring
  rw [hCI]
  have hψ : ∀ θ, F22.psiAtFrequency L β θ = (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ :=
    fun θ => psi_eq L β θ
  set rp := torusFreqNorm p * corrLength L β
  set rk := torusFreqNorm k * corrLength L β
  set rq := torusFreqNorm (p + k) * corrLength L β
  have hprod : ∏ i, F22.psiAtFrequency L β (kk i) =
      (1 + rk ^ 2 / 12)⁻¹ * (1 + rp ^ 2 / 12)⁻¹ * (1 + rq ^ 2 / 12)⁻¹ := by
    simp only [Fin.prod_univ_three, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hψ, torusFreqNorm_neg']
    ring
  have hT : vertex L β p k =
      ((1 + rk ^ 2 / 12)⁻¹ * (1 + rp ^ 2 / 12)⁻¹ * (1 + rq ^ 2 / 12)⁻¹) *
        (Real.sqrt (1 + rq ^ 2 / 12) * Real.sqrt (1 + rp ^ 2 / 12)) := by
    have hp : F22.psiAtFrequency L β p = (1 + rp ^ 2 / 12)⁻¹ := psi_eq L β p
    have hq : F22.psiAtFrequency L β (p + k) = (1 + rq ^ 2 / 12)⁻¹ := psi_eq L β (p + k)
    have hk : F22.psiAtFrequency L β k = (1 + rk ^ 2 / 12)⁻¹ := psi_eq L β k
    have hxp : 0 < 1 + rp ^ 2 / 12 := by positivity
    have hxq : 0 < 1 + rq ^ 2 / 12 := by positivity
    unfold vertex
    rw [hp, hq, hk, final_ident _ _ _ hxp hxq]
    ring
  have hP := psi_mem L β
  have hP0 : 0 ≤ ∏ i, F22.psiAtFrequency L β (kk i) :=
    Finset.prod_nonneg fun i _ => (hP (kk i)).1
  have hP1 : ∏ i, F22.psiAtFrequency L β (kk i) ≤ 1 := by
    rw [Fin.prod_univ_three]
    exact mul_le_one_aux (mul_nonneg (hP (kk 0)).1 (hP (kk 1)).1)
      (mul_le_one_aux (hP (kk 0)).1 (hP (kk 0)).2 (hP (kk 1)).1 (hP (kk 1)).2)
      (hP (kk 2)).1 (hP (kk 2)).2
  obtain ⟨hxp, hsp⟩ := hfb p hwp
  obtain ⟨hxq, hsq⟩ := hfb (p + k) hwq
  have hcore := core_real (volumeBiasedComplex L β
      (fun _ A => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (kk i) A))
    (∏ i, F22.psiAtFrequency L β (kk i)) (C₀ * j ^ (2 / 100000 : ℝ)) (sx (p + k)) (sx p)
    (Real.sqrt (1 + rq ^ 2 / 12)) (Real.sqrt (1 + rp ^ 2 / 12)) (C₀ * j ^ (2 / 100000 : ℝ))
    (2 * Ω) hP0 hP1 hQ (by positivity) (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hsq hsp (Real.sqrt_nonneg _) hxq hxp
  have hfin := final_bound hC₀ hC₀ hde0 hde hΩ1
  have habs := radius_absorb hd0 hd1
  rw [hT]
  rw [hprod] at hcore
  rw [hc, mul_comm]
  refine hcore.trans (hfin.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left habs (by positivity)

end
end Auxiliary2804
end Z6
