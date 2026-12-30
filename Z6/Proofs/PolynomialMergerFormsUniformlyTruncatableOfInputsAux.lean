module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: volume-biased tools

Discrete forms of the volume-biased expectation, bounds on inner products, and integrability of
products of cluster functions.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

theorem vb_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    volumeBiased L β F = (∑' A : Finset Site, rootedMass L β A * F (A : Set Site)) /
      susceptibility L β := by
  rw [volumeBiased, root_mass_lintegral hβ F]

theorem vb_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F G : Set Site → ℝ≥0∞} (h : ∀ K, F K ≤ G K) :
    volumeBiased L β F ≤ volumeBiased L β G := by
  rw [vb_eq hβ, vb_eq hβ]
  exact ENNReal.div_le_div_right (tsum_le_tsum fun A => by gcongr; exact h _) _

theorem vb_mono_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F G : Set Site → ℝ≥0∞} (h : ∀ A : Finset Site, F (A : Set Site) ≤ G (A : Set Site)) :
    volumeBiased L β F ≤ volumeBiased L β G := by
  rw [vb_eq hβ, vb_eq hβ]
  exact ENNReal.div_le_div_right (tsum_le_tsum fun A => by gcongr; exact h _) _

theorem vb_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → ℝ≥0∞) :
    volumeBiased L β (fun K => F K + G K) = volumeBiased L β F + volumeBiased L β G := by
  rw [vb_eq hβ, vb_eq hβ, vb_eq hβ]
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.add_div]

theorem vb_const_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (F : Set Site → ℝ≥0∞) :
    volumeBiased L β (fun K => c * F K) = c * volumeBiased L β F := by
  rw [vb_eq hβ, vb_eq hβ]
  simp_rw [mul_left_comm _ c]
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem chi_ofReal' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem vb_lt_top_iff {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    volumeBiased L β F < ⊤ ↔
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
  constructor
  · intro h
    by_contra! hh
    rw [volumeBiased, top_le_iff.mp hh,
      ENNReal.top_div_of_ne_top (susceptibility_lt_top hβ).ne] at h
    exact lt_irrefl _ h
  · intro h
    exact ENNReal.div_lt_top h.ne (by
      have := susceptibility_lt_top hβ
      have h0 : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
      rw [← chi_ofReal' hβ]
      simpa using h0)

theorem enorm_vbc_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℂ) :
    ‖volumeBiasedComplex L β (fun _ K => F K)‖ₑ ≤ volumeBiased L β (fun K => ‖F K‖ₑ) := by
  unfold volumeBiasedComplex volumeBiased
  have h0 : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hχ : ‖((chiReal L β : ℝ) : ℂ)‖ₑ = susceptibility L β := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0.le, chi_ofReal' hβ]
  have hd : ∀ z : ℂ, ‖z / ((chiReal L β : ℝ) : ℂ)‖ₑ = ‖z‖ₑ / susceptibility L β := by
    intro z
    rw [div_eq_mul_inv, eNorm_mul, eNorm_inv (by exact_mod_cast h0.ne'), hχ, div_eq_mul_inv]
  rw [hd]
  refine ENNReal.div_le_div_right ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun ω => ?_)) _
  show ‖(((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)‖ₑ ≤ _
  rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

theorem integrable_weighted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℂ) (h : volumeBiased L β (fun K => ‖F K‖ₑ) < ⊤) :
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0))
      (percolationMeasure L β) := by
  classical
  let U (A : Set Site) : ℂ := (((A.encard : ℝ≥0∞).toReal : ℂ)) * F A
  have hs : (∫⁻ ω, ‖U (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) ((vb_lt_top_iff hβ _).mp h)
    simp only [U]
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  let v : Option (Finset Site) → ℂ := fun a => a.elim 0 (fun A => U A)
  have hv : (fun ω => U (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => v (Auxiliary45.finiteCluster 0 ω) := by
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hw
    simp [v, Auxiliary45.finiteCluster, hw]
  exact ⟨((measurable_of_countable v).comp (Auxiliary45.measurable_finiteCluster 0)).aestronglyMeasurable.congr
      hv.symm, hs⟩

theorem vbc_sub {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → ℂ) (hF : volumeBiased L β (fun K => ‖F K‖ₑ) < ⊤)
    (hG : volumeBiased L β (fun K => ‖G K‖ₑ) < ⊤) :
    volumeBiasedComplex L β (fun _ K => F K - G K) =
      volumeBiasedComplex L β (fun _ K => F K) - volumeBiasedComplex L β (fun _ K => G K) := by
  unfold volumeBiasedComplex
  rw [← sub_div]
  congr 1
  rw [← integral_sub (integrable_weighted hβ F hF) (integrable_weighted hβ G hG)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [mul_sub])

end Auxiliary2671
end Z6
