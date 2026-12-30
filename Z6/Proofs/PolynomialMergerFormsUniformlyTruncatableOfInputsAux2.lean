module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Polynomial merger forms: energy of the contact operator -/

@[expose] public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

def Cov (θ : UnitAddTorus (Fin 6)) (g : Set Site → ℂ) : Prop :=
  ∀ (A : Finset Site) (z : Site), g (A.image (· + z) : Set Site) = mFourier z θ * g A
noncomputable def energy (L : ℕ) (β : ℝ≥0) (g : Set Site → ℂ) : ℝ≥0∞ :=
  ∑' A : Finset Site, rootedMass L β A * ‖g A‖ₑ ^ 2
private noncomputable def row (L : ℕ) (β : ℝ≥0) (g : Set Site → ℂ) (A : Finset Site) : ℂ :=
  ∑' C : Finset Site, ((edge L β A C).toReal : ℂ) * g C
theorem normCov {θ : UnitAddTorus (Fin 6)} {g : Set Site → ℂ} (hg : Cov θ g)
    (A : Finset Site) (z : Site) : ‖g (A.image (· + z) : Set Site)‖ₑ = ‖g A‖ₑ := by
  rw [hg, eNorm_mul]
  have h : ‖mFourier z θ‖ₑ = 1 := by
    rw [← ofReal_norm, Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one]
  rw [h, one_mul]
theorem energy_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set Site → ℂ) (hg : volumeBiased L β (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    energy L β g < ⊤ := by
  rw [volumeBiased, root_mass_lintegral hβ (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2)] at hg
  change energy L β g / susceptibility L β < ⊤ at hg
  by_contra! hh
  rw [top_le_iff.mp hh, ENNReal.top_div_of_ne_top (susceptibility_lt_top hβ).ne] at hg
  exact (lt_irrefl _ hg)
private theorem mass_norm_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set Site → ℂ) (hg : energy L β g < ⊤) :
    (∑' A : Finset Site, rootedMass L β A * ‖g A‖ₑ) < ⊤ := by
  have h := weighted_schwarz (rootedMass L β) (fun A => ‖g (A : Set Site)‖ₑ)
  rw [root_mass_total hβ] at h
  by_contra! hh
  rw [top_le_iff.mp hh, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact ((ENNReal.mul_lt_top (susceptibility_lt_top hβ) hg).not_ge h)
private theorem pair_weight_finite {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞)
    (hF : ∀ C z, F (C.image (· + z)) = F C)
    (hf : (∑' C, rootedMass L β C * F C) < ⊤) :
    (∑' A, rootProb L β A * ∑' C, edge L β A C * F C) < ⊤ := by
  rw [pair_marginal hL β F hF]
  calc
    _ ≤ ∑' C, susceptibility L β * (rootedMass L β C * F C) := by
      refine tsum_le_tsum fun C => ?_
      exact (mul_le_mul_right (edge_row_le hL β C) _).trans_eq (by unfold rootedMass; ac_rfl)
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hf
private theorem contact_at {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Set Site → ℂ) (hgc : Cov θ g) (hg : energy L β g < ⊤) (A : Finset Site) :
    (∀ᵐ ω ∂percolationMeasure L β,
      Summable fun C : clustersOff A ω => contactIntegrand L A g C.1) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω, contactIntegrand L A g C.1)
      (percolationMeasure L β) ∧
    contactOperator L β g (A : Set Site) =
      row L β g A / ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) := by
  have hn := edge_row_finite hL β A (fun C => ‖g (C : Set Site)‖ₑ) (normCov hgc)
    (mass_norm_finite hβ g hg)
  obtain ⟨h₁, h₂, h₃⟩ := contact_integral hL β A g hn
  refine ⟨h₁, h₂, ?_⟩
  rw [contactOperator, finLift_coe]
  change _ * (∫ ω, ∑' C : clustersOff A ω, contactIntegrand L A g C.1
    ∂percolationMeasure L β) = _
  rw [h₃, row, div_eq_mul_inv, mul_comm]
private theorem norm_row_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (g : Set Site → ℂ)
    (A : Finset Site) :
    ‖row L β g A‖ₑ ≤ ∑' C : Finset Site, edge L β A C * ‖g C‖ₑ := by
  refine eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun C => ?_)
  rw [eNorm_mul, enorm_real _ (edge_ne_top hL β A C)]
private theorem raw_row_sq_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (g : Set Site → ℂ) (A : Finset Site) :
    (∑' C : Finset Site, edge L β A C * ‖g C‖ₑ) ^ 2 ≤
      (A.card * susceptibility L β) * ∑' C : Finset Site, edge L β A C * ‖g C‖ₑ ^ 2 :=
  (weighted_schwarz _ _).trans (mul_le_mul_left (edge_row_le hL β A) _)
private theorem chi_pos {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L β := chiReal_pos (by simpa using hβ)
private theorem chi_ofReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
private theorem enorm_div_real (x : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖x / (y : ℂ)‖ₑ = ‖x‖ₑ / ENNReal.ofReal y := by
  simp only [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le,
    ENNReal.ofReal_div_of_pos hy]
theorem contact_energy {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Set Site → ℂ) (hgc : Cov θ g) (hg : energy L β g < ⊤) :
    energy L β (contactOperator L β g) < ⊤ := by
  let G := flowG L β
  let χ := chiReal L β
  let c := ENNReal.ofReal (G ^ 2 * χ)⁻¹
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chi_pos hβ
  let F (C : Finset Site) := ‖g (C : Set Site)‖ₑ ^ 2
  let Q (A : Finset Site) := ∑' C, edge L β A C * F C
  have hQ := pair_weight_finite hL hβ F (fun C z => by simp only [F, normCov hgc]) hg
  have hq A : Q A < ⊤ :=
    edge_row_finite hL β A F (fun C z => by simp only [F, normCov hgc]) hg
  have hpt (A : Finset Site) :
      (A.card : ℝ≥0∞) * ‖contactOperator L β g (A : Set Site)‖ₑ ^ 2 ≤ c * Q A := by
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp
    let n := ((G * χ * A.card : ℝ) : ℂ)
    rw [(contact_at hL hβ g hgc hg A).2.2]
    have hn : 0 < G * χ * (A.card : ℝ) :=
      mul_pos (mul_pos hG hχ) (Nat.cast_pos.mpr hA.card_pos)
    have hnorm := (pow_le_pow_left' (norm_row_le hL β g A) 2).trans (raw_row_sq_le hL β g A)
    rw [← chi_ofReal hβ] at hnorm
    change (A.card : ℝ≥0∞) * ‖row L β g A / n‖ₑ ^ 2 ≤ c * Q A
    rw [show n = ((G * χ * A.card : ℝ) : ℂ) from rfl, enorm_div_real _ hn]
    apply (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top
        (ENNReal.div_ne_top (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hn)))) (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq A).ne)).mp
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (hq A).ne) hnorm
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (chi_pos hβ).le,
      ENNReal.toReal_pow] at hr
    simp only [c, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hn.le, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity : 0 ≤ G ^ 2 * χ))]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn)]
    convert mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg A.card) using 1
    field_simp [hG.ne', hχ.ne']
    exact mul_comm _ _
  unfold energy
  calc
    _ ≤ ∑' A, c * (rootProb L β A * Q A) := by
      refine tsum_le_tsum fun A => ?_
      simpa only [rootedMass, mul_assoc, mul_comm c, mul_left_comm c] using
        mul_le_mul_right (hpt A) (rootProb L β A)
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ

end Auxiliary2671
end Z6
