module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Spatial.AttachmentSquareCurvatureAux

/-! # Contact operator estimates for the initial history -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2979

abbrev Site := Fin 6 → ℤ
abbrev Mark := Set Site → ℂ

open Auxiliary93 (edge edge_ne_top edge_row_le edge_shift edge_row_finite translate translate_apply
  weighted_schwarz rootProb rootProb_eq rootedMass root_mass_total root_mass_lintegral
  contact_integral contactIntegrand enorm_real pair_marginal shapeProb shapeProb_shift
  pair_prob_swap norm_prod_le reroot_pair_complex tsum_div_eq)

private def Cov (θ : UnitAddTorus (Fin 6)) (g : Set Site → ℂ) : Prop :=
  ∀ (A : Finset Site) (z : Site), g (A.image (· + z) : Set Site) = mFourier z θ * g A
private noncomputable def energy (L : ℕ) (β : ℝ≥0) (g : Set Site → ℂ) : ℝ≥0∞ :=
  ∑' A : Finset Site, rootedMass L β A * ‖g A‖ₑ ^ 2
private noncomputable def row (L : ℕ) (β : ℝ≥0) (g : Set Site → ℂ) (A : Finset Site) : ℂ :=
  ∑' C : Finset Site, ((edge L β A C).toReal : ℂ) * g C
private theorem normCov {θ : UnitAddTorus (Fin 6)} {g : Set Site → ℂ} (hg : Cov θ g)
    (A : Finset Site) (z : Site) : ‖g (A.image (· + z) : Set Site)‖ₑ = ‖g A‖ₑ := by
  rw [hg, eNorm_mul]
  have h : ‖mFourier z θ‖ₑ = 1 := by
    rw [← ofReal_norm, Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one]
  rw [h, one_mul]
private theorem energy_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set Site → ℂ) (hg : volumeBiased L β (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    energy L β g < ⊤ := by
  simp only [volumeBiased] at hg
  rw [root_mass_lintegral hβ (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2)] at hg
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
private theorem contact_cov {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Set Site → ℂ) (hgc : Cov θ g) (hg : energy L β g < ⊤) :
    Cov θ (contactOperator L β g) := by
  intro A z
  rw [(contact_at hL hβ g hgc hg _).2.2, (contact_at hL hβ g hgc hg A).2.2,
    Finset.card_image_of_injective _ (add_left_injective z), ← mul_div_assoc]
  congr 1
  unfold row
  rw [← (Auxiliary93.translate z).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun C => by rw [translate_apply, edge_shift, hgc]; ring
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
private theorem enorm_conj (x : ℂ) : ‖conj x‖ₑ = ‖x‖ₑ := by
  simp only [← ofReal_norm, Complex.norm_conj]
private theorem contact_energy_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Set Site → ℂ) (hgc : Cov θ g) (hg : energy L β g < ⊤) :
    energy L β (contactOperator L β g) ≤ (ENNReal.ofReal (flowG L β)⁻¹) ^ 2 * energy L β g := by
  let G := flowG L β
  let χ := chiReal L β
  let c := ENNReal.ofReal (G ^ 2 * χ)⁻¹
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chi_pos hβ
  let F (C : Finset Site) := ‖g (C : Set Site)‖ₑ ^ 2
  let Q (A : Finset Site) := ∑' C, edge L β A C * F C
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
    _ = c * (∑' C, rootProb L β C * F C * ∑' A, edge L β C A) := by
      rw [ENNReal.tsum_mul_left, pair_marginal hL β F (fun C z => by simp only [F, normCov hgc])]
    _ ≤ c * (susceptibility L β * ∑' C, rootedMass L β C * F C) := by
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun C => (mul_le_mul_right (edge_row_le hL β C)
        (rootProb L β C * F C)).trans_eq (by unfold rootedMass; ac_rfl)
    _ = (ENNReal.ofReal G⁻¹) ^ 2 * ∑' C, rootedMass L β C * F C := by
      rw [← mul_assoc]
      congr 1
      change ENNReal.ofReal (G ^ 2 * χ)⁻¹ * susceptibility L β = _
      rw [← chi_ofReal hβ, show chiReal L β = χ from rfl,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (inv_nonneg.mpr hG.le)]
      congr 1
      field_simp [hG.ne', hχ.ne']
private theorem weighted_data {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℂ) (h : (∑' A : Finset Site, rootedMass L β A * ‖F A‖ₑ) < ⊤) :
    volumeBiasedComplex L β (fun _ A => F A) =
      (∑' A : Finset Site, ((rootedMass L β A).toReal : ℂ) * F A) / (chiReal L β : ℂ) := by
  let U (A : Set Site) := ((A.encard : ℝ≥0∞).toReal : ℂ) * F A
  have hU (A : Finset Site) : ‖U A‖ₑ = (A.card : ℝ≥0∞) * ‖F A‖ₑ := by
    simp only [U, eNorm_mul, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      enorm_real _ (ENNReal.natCast_ne_top _)]
  have hs : (∫⁻ ω, ‖U (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤ := by
    rw [lintegral_comp_cluster_eq_tsum hβ (fun A => ‖U A‖ₑ)]
    simpa only [hU, ← mul_assoc, rootedMass, rootProb] using h
  unfold volumeBiasedComplex
  change (∫ ω, U (cluster ω 0) ∂percolationMeasure L β) / _ = _
  rw [Auxiliary45.integral_comp_cluster_eq_tsum_complex hβ U hs]
  congr 1
  refine tsum_congr fun A => ?_
  simp only [U, rootedMass, rootProb, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, mul_assoc]
private theorem mass_prod_finite {L : ℕ} {β : ℝ≥0} (f g : Set Site → ℂ)
    (hf : energy L β f < ⊤) (hg : energy L β g < ⊤) :
    (∑' A : Finset Site, rootedMass L β A * ‖conj (f A) * g A‖ₑ) < ⊤ := by
  calc
    _ ≤ ∑' A : Finset Site, rootedMass L β A * (‖f A‖ₑ ^ 2 + ‖g A‖ₑ ^ 2) := by
      refine tsum_le_tsum fun A => ?_
      simp only [eNorm_mul, enorm_conj]
      exact mul_le_mul_right (norm_prod_le _ _) _
    _ < ⊤ := by
      simp only [mul_add, tsum_add]
      exact ENNReal.add_lt_top.mpr ⟨hf, hg⟩
private theorem mark_pair_shift {θ : UnitAddTorus (Fin 6)} {f g : Set Site → ℂ}
    (hf : Cov θ f) (hg : Cov θ g) (A C : Finset Site) (z : Site) :
    conj (f (A.image (· + z) : Set Site)) * g (C.image (· + z) : Set Site) =
      conj (f A) * g C := by
  rw [hf, hg, map_mul, mul_mul_mul_comm, ← mFourier_neg, ← mFourier_add, neg_add_cancel,
    mFourier_zero]
  exact one_mul _
private theorem edge_flip {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Set Site → ℂ) (hfc : Cov θ f) (hgc : Cov θ g)
    (hf : energy L β f < ⊤) (hg : energy L β g < ⊤) :
    (∑' A : Finset Site, (rootProb L β A).toReal * (conj (f A) * row L β g A)) =
      ∑' C : Finset Site, (rootProb L β C).toReal * (conj (row L β f C) * g C) := by
  let j (A C : Finset Site) := shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C
  let F (A C : Finset Site) := ((j A C).toReal : ℂ) * (conj (f A) * g C)
  have hj (A C : Finset Site) : j A C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))
  have hs : (∑' A, ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * ‖F A C‖ₑ else 0) < ⊤ := by
    have h₁ := pair_weight_finite hL hβ (fun C => ‖g (C : Set Site)‖ₑ ^ 2)
      (fun C z => by rw [normCov hgc]) hg
    have h₂ : (∑' A : Finset Site, rootProb L β A * ‖f A‖ₑ ^ 2 * ∑' C, edge L β A C) < ⊤ := by
      calc
        _ ≤ ∑' A : Finset Site, susceptibility L β * (rootedMass L β A * ‖f A‖ₑ ^ 2) :=
          tsum_le_tsum fun A => (mul_le_mul_right (edge_row_le hL β A) _).trans_eq
            (by unfold rootedMass; ac_rfl)
        _ < ⊤ := by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hf
    calc
      _ ≤ ∑' A, ∑' C : Finset Site, rootProb L β A * edge L β A C *
          (‖g C‖ₑ ^ 2 + ‖f A‖ₑ ^ 2) := by
        refine tsum_le_tsum fun A => tsum_le_tsum fun C => ?_
        simp only [F, eNorm_mul, enorm_real _ (hj A C), enorm_conj]
        by_cases hA : 0 ∈ A
        · simp only [hA, ite_true, edge, rootProb, rootProb_eq, j]
          calc
            _ ≤ (C.card : ℝ≥0∞) * ((shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C) *
                (‖f (A : Set Site)‖ₑ ^ 2 + ‖g (C : Set Site)‖ₑ ^ 2)) :=
              mul_le_mul_right (mul_le_mul_right (norm_prod_le _ _) _) _
            _ = _ := by ac_rfl
        · simp [hA]
      _ = _ := by
        rw [← tsum_add]
        refine tsum_congr fun A => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun C => ?_
        rw [mul_add]
        ac_rfl
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩
  have hshift (A C : Finset Site) (z : Site) :
      F (A.image (· + z)) (C.image (· + z)) = F A C := by
    have h := shapeProb_shift L β ∅ A z
    simp only [Finset.image_empty] at h
    simp only [F, j, h, shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift]
    rw [← Finset.coe_image, ← Finset.coe_image, mark_pair_shift hfc hgc]
  have ht := reroot_pair_complex F hshift hs
  simp only [row, Complex.conj_tsum, map_mul, Complex.conj_ofReal, ← tsum_mul_left, ← tsum_mul_right]
  refine (tsum_congr fun A => tsum_congr fun C => ?_).trans
    (ht.trans (tsum_congr fun C => tsum_congr fun A => ?_))
  · rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_mul, F, j, edge, ENNReal.toReal_mul, Complex.ofReal_mul,
      ENNReal.toReal_natCast, Complex.ofReal_natCast]
    ring
  · rw [rootProb, rootProb_eq]
    by_cases hc : 0 ∈ C <;> simp only [hc, ite_true, ite_false, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_mul, F]
    rw [show j A C = j C A by
      simp only [j, pair_prob_swap hL β A C, Auxiliary45.mergeRate_symm L (A : Set Site) C]]
    simp only [j, edge, ENNReal.toReal_mul, Complex.ofReal_mul,
      ENNReal.toReal_natCast, Complex.ofReal_natCast]
    ring
private theorem cov_finset {θ : UnitAddTorus (Fin 6)} {f : Mark}
    (hf : IsCovariant θ f) : Cov θ f := by
  intro A z
  rw [← Auxiliary257.finset_vadd_eq_image, Finset.coe_vadd_finset]
  exact hf _ A.finite_toSet z

private theorem cov_set {θ : UnitAddTorus (Fin 6)} {f : Mark}
    (hf : Cov θ f) : IsCovariant θ f := by
  intro A hA z
  obtain ⟨B, rfl⟩ := hA.exists_finset_coe
  simpa only [← Auxiliary257.finset_vadd_eq_image, Finset.coe_vadd_finset] using hf B z

private theorem contact_energy_finite {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Mark) (hgc : Cov θ g) (hg : energy L β g < ⊤) :
    energy L β (contactOperator L β g) < ⊤ :=
  (contact_energy_le hL hβ g hgc hg).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hg)

theorem contact_sq_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Mark) (hgc : IsCovariant θ g) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    (volumeBiased L β (fun A => ‖contactOperator L β g A‖ₑ ^ 2)) ≤
      (ENNReal.ofReal (flowG L β)⁻¹) ^ 2 * (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) := by
  have he := contact_energy_le hL hβ g (cov_finset hgc) (energy_finite hβ g hg)
  simp only [volumeBiased, eNorm_eq_nnNorm]
  rw [root_mass_lintegral hβ (fun A => (‖contactOperator L β g A‖₊ : ℝ≥0∞) ^ 2),
    root_mass_lintegral hβ (fun A => (‖g A‖₊ : ℝ≥0∞) ^ 2)]
  exact (ENNReal.div_le_div_right he _).trans_eq (mul_div_assoc _ _ _)

theorem contact_covariant {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Mark) (hgc : IsCovariant θ g) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    IsCovariant θ (contactOperator L β g) :=
  cov_set (contact_cov hL hβ g (cov_finset hgc) (energy_finite hβ g hg))

private theorem contact_pair_row {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Mark) (hgc : Cov θ g) (hf : energy L β f < ⊤) (hg : energy L β g < ⊤) :
    clusterInner L β f (contactOperator L β g) =
      (∑' A, (rootProb L β A).toReal * (conj (f A) * row L β g A)) /
        ((flowG L β * chiReal L β : ℝ) : ℂ) / (chiReal L β : ℂ) := by
  unfold clusterInner
  rw [(weighted_data hβ (fun A => conj (f A) * contactOperator L β g A)
    (mass_prod_finite f _ hf (contact_energy_finite hL hβ g hgc hg)))]
  congr 1
  rw [← tsum_div_eq]
  refine tsum_congr fun A => ?_
  rw [(contact_at hL hβ g hgc hg A).2.2, rootedMass]
  obtain rfl | ha := A.eq_empty_or_nonempty
  · rw [rootProb, rootProb_eq]
    simp
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  have hd : ((flowG L β * chiReal L β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Auxiliary243.flowG_pos hL hβ) (chi_pos hβ)).ne'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast] at *
  field_simp [hd, hn]

theorem inner_conj (L : ℕ) (β : ℝ≥0) (f g : Mark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  rw [clusterInner, ← Auxiliary45.volumeBiasedComplex_conj, clusterInner]
  congr 1
  funext ω K
  rw [map_mul, starRingEnd_self_apply, mul_comm]

theorem contact_symm {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Mark) (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) < ⊤) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    clusterInner L β f (contactOperator L β g) =
      clusterInner L β (contactOperator L β f) g := by
  have he := energy_finite hβ f hf
  have he' := energy_finite hβ g hg
  rw [← inner_conj L β g (contactOperator L β f),
    contact_pair_row hL hβ f g (cov_finset hgc) he he',
    contact_pair_row hL hβ g f (cov_finset hfc) he' he,
    edge_flip hL hβ f g (cov_finset hfc) (cov_finset hgc) he he',
    map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2
  exact tsum_congr fun C => by simp only [map_mul, Complex.conj_ofReal, mul_comm (conj (g C)), starRingEnd_self_apply]

private theorem row_summable {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Mark) (hgc : Cov θ g) (hg : energy L β g < ⊤) (A : Finset Site) :
    Summable fun C : Finset Site => ((edge L β A C).toReal : ℂ) * g C := by
  apply Summable.of_eNorm
  simpa only [eNorm_mul, enorm_real _ (edge_ne_top hL β _ _)] using
    (edge_row_finite hL β A (fun C => ‖g (C : Set Site)‖ₑ) (normCov hgc)
      (mass_norm_finite hβ g hg)).ne

theorem cov_add {θ : UnitAddTorus (Fin 6)} {f g : Mark}
    (hf : IsCovariant θ f) (hg : IsCovariant θ g) :
    IsCovariant θ (fun A => f A + g A) := by
  intro A hA z
  dsimp only
  rw [hf A hA z, hg A hA z, mul_add]

theorem cov_mul {θ : UnitAddTorus (Fin 6)} (a : ℂ) {f : Mark}
    (hf : IsCovariant θ f) : IsCovariant θ (fun A => a * f A) := by
  intro A hA z
  dsimp only
  rw [hf A hA z]
  ring

theorem contact_add {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Mark) (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) < ⊤) (hg : (volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) < ⊤) :
    contactOperator L β (fun A => f A + g A) =
      fun A => contactOperator L β f A + contactOperator L β g A := by
  have he := energy_finite hβ f hf
  have he' := energy_finite hβ g hg
  have heSum : energy L β (fun A => f A + g A) < ⊤ := by
    unfold energy
    calc
      _ ≤ ∑' A : Finset Site, rootedMass L β A * (2 * (‖f A‖ₑ ^ 2 + ‖g A‖ₑ ^ 2)) := by
        apply tsum_le_tsum fun A => mul_le_mul_right ?_ _
        exact (pow_le_pow_left' (eNorm_add_le (f A) (g A)) 2).trans (by
          calc
            (‖f A‖ₑ + ‖g A‖ₑ) ^ 2 =
                ‖f A‖ₑ ^ 2 + ‖g A‖ₑ ^ 2 + 2 * (‖f A‖ₑ * ‖g A‖ₑ) := by ring
            _ ≤ (‖f A‖ₑ ^ 2 + ‖g A‖ₑ ^ 2) + (‖f A‖ₑ ^ 2 + ‖g A‖ₑ ^ 2) :=
              add_le_add_right (Auxiliary257.two_mul_le_sq_add _ _) _
            _ = _ := by ring)
      _ = 2 * (energy L β f + energy L β g) := by
        simp_rw [mul_left_comm (rootedMass L β _) (2 : ℝ≥0∞)]
        rw [ENNReal.tsum_mul_left]
        simp only [mul_add, tsum_add, energy]
      _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨he, he'⟩)
  funext A
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    rw [(contact_at hL hβ _ (cov_finset (cov_add hfc hgc)) heSum B).2.2,
      (contact_at hL hβ f (cov_finset hfc) he B).2.2,
      (contact_at hL hβ g (cov_finset hgc) he' B).2.2, ← add_div]
    unfold row
    simp_rw [mul_add]
    rw [(row_summable hL hβ f (cov_finset hfc) he B).tsum_add
      (row_summable hL hβ g (cov_finset hgc) he' B)]
  · simp [contactOperator, finLift, hA]

theorem contact_mul (L : ℕ) (β : ℝ≥0) (a : ℂ) (f : Mark) :
    contactOperator L β (fun A => a * f A) =
      fun A => a * contactOperator L β f A := by
  funext A
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    simp only [contactOperator, finLift_coe]
    simp_rw [show ∀ x y : ℂ, x * (a * y) = a * (x * y) by intros; ring,
      tsum_mul_left, integral_const_mul]
    ring
  · simp [contactOperator, finLift, hA]

private theorem domainMean_single {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (S : Set Site) (x z : Site) :
    Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) S x =
      (percolationMeasure L b {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}).toReal := by
  classical
  have hmeas := Auxiliary78.Domain.measurable_domainCluster S x (measurableSet_mem z)
  unfold Auxiliary78.Domain.domainMean
  change _ = (percolationMeasure L b).real {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
  rw [← integral_indicator_one (show MeasurableSet {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
    from hmeas)]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hfin : (Auxiliary78.Domain.domainCluster S ω x).Finite := by
    by_cases hx : x ∈ S
    · rw [Auxiliary78.Domain.domainCluster, ite_eq_left hx]
      exact (hω x).subset (cluster_mono (Auxiliary78.Domain.cut_le S ω) x)
    · simp [Auxiliary78.Domain.domainCluster, hx]
  simp [Auxiliary78.Domain.liftMark, finLift, hfin, Set.indicator_apply]

private theorem flux_single {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (z : Site) :
    Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ A =
      (attachMeasure L b A z).toReal := by
  classical
  rw [Auxiliary78.Domain.flux]
  rw [show (univ : Set Site) \ (A : Set Site) = (A : Set Site)ᶜ by ext x; simp]
  simp only [domainMean_single hb, Auxiliary78.Domain.domain_compl]
  change (∑ a ∈ A, ∑' y, interaction L (y - a) * (twoPointOff L b A y z).toReal) = _
  have hsum (a : Site) :
      Summable fun y => interaction L (y - a) * (twoPointOff L b A y z).toReal := by
    apply Summable.of_nonneg_of_le
      (fun y => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg) _
      (Auxiliary214.summable_J L a)
    intro y
    apply mul_le_of_le_one_right (Bridge.interaction_nonneg L _)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [twoPointOff] using
      (prob_le_one (μ := percolationMeasure L b) (s := {ω | z ∈ clusterOff A ω y})))
  rw [← Summable.tsum_finsetSum (fun a _ => hsum a)]
  simp_rw [← Finset.sum_mul]
  unfold attachMeasure
  have hfin (x : {x : Site // x ∉ A}) :
      ENNReal.ofReal (attachWeight L A x) * twoPointOff L b A x z ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hfin]
  change _ = ∑' y : ↥((A : Set Site)ᶜ), _
  rw [tsum_subtype ((A : Set Site)ᶜ)
    (fun y => (ENNReal.ofReal (attachWeight L A y) * twoPointOff L b A y z).toReal)]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ A
  · simp [hy, twoPointOff, clusterOff_of_mem hy]
  · simp [hy, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _),
      attachWeight, twoPointOff]

private theorem deriv_twoPoint_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b =
      (∑' A, rootProb L b A * attachMeasure L b A z).toReal := by
  classical
  have hd := Auxiliary78.Domain.domain_deriv hL hb univ
    (g := fun y => if y = z then 1 else 0) (fun y => by split_ifs <;> norm_num) 0
  have hlocal : (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) =ᶠ[𝓝[Ici 0] (b : ℝ)]
      (fun c : ℝ => Auxiliary78.Domain.domainMean L c.toNNReal (fun y => if y = z then 1 else 0) univ 0) := by
    have hsub : {c : ℝ | (c.toNNReal : ℝ≥0∞) < criticalIntensity L} ∈ 𝓝 (b : ℝ) := by
      exact (isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hsub] with c hc
    rw [domainMean_single hc]
    have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
      funext ω e
      simp [Auxiliary78.Domain.cut]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
    funext ω e
    simp [Auxiliary78.Domain.cut]
  have hbEq : (twoPoint L b z).toReal =
      Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) univ 0 := by
    rw [domainMean_single hb]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have hd' := hd.congr_of_eventuallyEq hlocal (by simpa using hbEq)
  rw [hd'.derivWithin (uniqueDiffOn_Ici 0 b b.coe_nonneg)]
  simp only [Auxiliary78.Domain.growth, Auxiliary78.Domain.domainCluster, mem_univ, ite_true, he, id_eq]
  let F : Set Site → ℝ≥0∞ := finLift fun A => attachMeasure L b A z
  have hreal (K : Set Site) : (F K).toReal = finLift (fun A => (attachMeasure L b A z).toReal) K := by
    simp only [F, finLift]
    split_ifs <;> simp
  have hflux : Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ = fun A => (attachMeasure L b A z).toReal := funext (fun A => flux_single hb A z)
  rw [hflux]
  simp_rw [← hreal]
  rw [integral_toReal (aemeasurable_comp_cluster' hb F)
    (ae_of_all _ fun ω => by
      unfold F finLift
      split_ifs
      · exact (Auxiliary105.attachMeasure_ne_top hL hb _ _).lt_top
      · exact ENNReal.zero_lt_top),
    lintegral_comp_cluster_eq_tsum hb]
  simp [F, rootProb, finLift_coe]

private theorem cE_eq_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) (z : Site) :
    (∫⁻ ω, mergeRate L A (clusterOff A ω z) ∂percolationMeasure L b) =
      attachMeasure L b A z := by
  classical
  unfold attachMeasure
  have hmeas (x : Site) : MeasurableSet {ω : Bond → Bool | z ∈ clusterOff A ω x} := by
    exact Auxiliary47.measurable_clusterOff' A x (measurableSet_mem z)
  have he (ω : Bond → Bool) : mergeRate L A (clusterOff A ω z) =
      ∑' x : {x : Site // x ∉ A},
        {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
          (fun _ => ENNReal.ofReal (attachWeight L A x)) ω := by
    rw [Auxiliary49.mergeRate_finite_left,
      tsum_subtype (clusterOff A ω z) (fun x => ENNReal.ofReal (attachWeight L A x))]
    change _ = ∑' x : ↥((A : Set Site)ᶜ), _
    rw [tsum_subtype (A : Set Site)ᶜ (fun x =>
      {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
        (fun _ => ENNReal.ofReal (attachWeight L A x)) ω)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hn : x ∉ clusterOff A ω z := by
        by_cases hz : z ∈ A
        · simp [clusterOff_of_mem hz]
        · rw [clusterOff_of_notMem hz]
          exact fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt hz h hx
      simp [Set.indicator_apply, hx, hn]
    · have hs : x ∈ clusterOff A ω z ↔ z ∈ clusterOff A ω x := by
        by_cases hz : z ∈ A
        · rw [clusterOff_of_mem hz, clusterOff_of_notMem hx]
          have h := Auxiliary49.not_mem_of_mem_cluster_closeAt (A := A) (ω := ω) (y := z) hx
          exact ⟨False.elim, fun hz' => (h hz' hz).elim⟩
        · rw [clusterOff_of_notMem hx, clusterOff_of_notMem hz]
          exact mem_cluster_comm _ _ _
      simp [Set.indicator_apply, hx, hs]
  simp_rw [he]
  rw [lintegral_tsum fun (x : {x : Site // x ∉ A}) =>
    (measurable_const.indicator (hmeas x)).aemeasurable]
  exact tsum_congr fun x => by rw [lintegral_indicator_const (hmeas x)]; rfl

private theorem contact_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L b (fourierMark θ) A =
      ((flowG L b * chiReal L b * A.card : ℝ) : ℂ)⁻¹ *
        ∑' z, (attachMeasure L b A z).toReal • mFourier z θ := by
  let M (z : Site) (ω : Bond → Bool) := mergeRate L A (clusterOff A ω z)
  have hM (z : Site) : Measurable (M z) := Auxiliary214.measurable_ext L A z
  have hfin (z : Site) (ω : Bond → Bool) : M z ω ≠ ⊤ :=
    (Auxiliary57.mergeRate_lt_top L A _).ne
  have hnorm (z : Site) :
      (∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ ∂percolationMeasure L b) ≤
        attachMeasure L b A z := by
    rw [← cE_eq_attachMeasure]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul, ← ofReal_norm (x := ((M z ω).toReal : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin z ω)]
    exact mul_le_of_le_one_right' (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ z))
  have hint (z : Site) :
      (∫ ω, ((M z ω).toReal : ℂ) * mFourier z θ ∂percolationMeasure L b) =
        ((attachMeasure L b A z).toReal : ℂ) * mFourier z θ := by
    rw [integral_mul_const, integral_complex_ofReal,
      integral_toReal (hM z).aemeasurable (ae_of_all _ fun ω => (hfin z ω).lt_top),
      cE_eq_attachMeasure]
  have hs : (∑' z, ∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ
      ∂percolationMeasure L b) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [Auxiliary105.tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (tsum_le_tsum hnorm)
  rw [Auxiliary214.contactOperator_fourierMark_coe hL hb θ A]
  change _ * (∫ ω, ∑' z, ((M z ω).toReal : ℂ) * mFourier z θ
    ∂percolationMeasure L b) = _
  have hmeas (z : Site) : AEStronglyMeasurable
      (fun ω => ((M z ω).toReal : ℂ) * mFourier z θ) (percolationMeasure L b) :=
    ((Complex.measurable_ofReal.comp (hM z).ennreal_toReal).mul_const _).aestronglyMeasurable
  rw [integral_tsum hmeas hs]
  simp only [hint, Complex.real_smul]

private theorem rootProb_empty (L : ℕ) (β : ℝ≥0) : rootProb L β ∅ = 0 := by
  rw [rootProb, rootProb_eq]
  simp

private theorem reroot_contact_mark {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (∑' A : Finset Site, (rootedMass L β A).toReal * contactOperator L β (fourierMark θ) A) =
      ∑' A : Finset Site, (rootedMass L β A).toReal *
        (conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A) := by
  let X := fourierMark θ
  let v := contactOperator L β X
  let Q (A : Finset Site) := if 0 ∈ A then v A else 0
  have hv (A : Set Site) : ‖v A‖ ≤ (flowG L β)⁻¹ := by
    simpa only [one_mul] using
      Auxiliary417.contactOperator_bound' hL hβ X (Auxiliary265.norm_fourierMark_le θ) A
  have hQ (A : Finset Site) (z : Site) :
      Q (A.image (· + -z)) = if z ∈ A then mFourier (-z) θ * v A else 0 := by
    have hm : (0 : Site) ∈ A.image (· + -z) ↔ z ∈ A := by
      constructor
      · intro h
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp h
        rwa [show y = z by simpa only [add_neg_eq_zero] using hEq] at hy
      · intro h
        exact Finset.mem_image.mpr ⟨z, h, add_neg_cancel _⟩
    simp only [Q, hm]
    have hcv : Cov θ v := cov_finset (by
      intro B _ z
      have he : ((· + z) '' B) = z +ᵥ B := by
        ext w
        simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
        constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, add_comm _ _⟩
      rw [← he]
      exact Auxiliary417.contactOperator_fourierMark_cov hL hβ θ z B)
    rw [hcv A (-z)]
  have hQbound (A : Finset Site) :
      (∑' z : Site, ‖Q (A.image (· + z))‖ₑ) ≤
        (A.card : ℝ≥0∞) * ENNReal.ofReal (flowG L β)⁻¹ := by
    rw [← (Equiv.neg Site).tsum_eq]
    simp only [Equiv.neg_apply, hQ]
    rw [tsum_eq_sum (s := A) (fun z hz => by simp [hz])]
    calc
      _ ≤ ∑ z ∈ A, ENNReal.ofReal (flowG L β)⁻¹ := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [ite_eq_left hz, ← ofReal_norm, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul]
        exact ENNReal.ofReal_le_ofReal (hv A)
      _ = _ := by simp [nsmul_eq_mul]
  have hQsum (A : Finset Site) :
      (∑' z : Site, Q (A.image (· + z))) = (A.card : ℂ) * (conj (X A) * v A) := by
    rw [← (Equiv.neg Site).tsum_eq]
    simp only [Equiv.neg_apply, hQ]
    rw [tsum_eq_sum (s := A) (fun z hz => ite_eq_right hz),
      Finset.sum_congr rfl (fun z hz => ite_eq_left hz), ← Finset.sum_mul]
    simp only [mFourier_neg, ← map_sum, X, fourierMark, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast,
      map_mul, map_inv₀, map_natCast]
    rw [Finset.tsum_subtype' A (fun x => mFourier x θ)]
    obtain rfl | hn := A.eq_empty_or_nonempty
    · simp
    · have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
      field_simp
  have ht := Auxiliary93.sum_shift_rooted L β Q (by
    simp_rw [ENNReal.tsum_mul_left]
    apply lt_of_le_of_lt (tsum_le_tsum fun A => mul_le_mul_right (hQbound A) (rootProb L β A))
    simp only [← mul_assoc, ENNReal.tsum_mul_right]
    change (∑' A, rootedMass L β A) * _ < ⊤
    rw [root_mass_total hβ]
    exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) ENNReal.ofReal_lt_top)
  simp only [hQsum] at ht
  have hl :
      (∑' A : Finset Site, (rootProb L β A).toReal * ((A.card : ℂ) * (conj (X A) * v A))) =
        ∑' A : Finset Site, (rootedMass L β A).toReal * (conj (X A) * v A) := by
    refine tsum_congr fun A => ?_
    simp only [rootedMass, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc]
  rw [hl] at ht
  refine (Eq.trans ?_ ht.symm)
  refine tsum_congr fun A => ?_
  rw [rootedMass, rootProb, rootProb_eq]
  by_cases ha : 0 ∈ A <;> simp [Q, ha, v, X]

theorem sigma_pairing {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let σ := fun z => (sigmaLaw L β z : ℂ) • mFourier z θ
    Summable σ ∧ ((∑' z, σ z).re : ℂ) =
      clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) := by
  intro σ
  let X := fourierMark θ
  let v := contactOperator L β X
  let D := ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)
  let w (A : Finset Site) (z : Site) := rootProb L β A * attachMeasure L β A z
  let W (A : Finset Site) (z : Site) := (w A z).toReal • mFourier z θ
  have hχ : 0 < chiReal L β := chi_pos hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hw (A : Finset Site) (z : Site) : w A z ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (Auxiliary105.attachMeasure_ne_top hL hβ A z)
  have hmass : (∑' p : Finset Site × Site, w p.1 p.2) ≠ ⊤ := by
    rw [tsum_prod]
    simp_rw [w, ENNReal.tsum_mul_left, Auxiliary105.tsum_attachMeasure]
    exact ne_top_of_le_ne_top (b := susceptibility L β * susceptibility L β)
      (ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne (susceptibility_lt_top hβ).ne) (by
        nth_rw 1 [← root_mass_total hβ]
        rw [← ENNReal.tsum_mul_right]
        exact tsum_le_tsum fun A => (mul_le_mul_right (Auxiliary49.attachMoment_one_le hL β A) _).trans_eq
          (by rw [rootedMass]; ac_rfl))
  have hW : Summable (fun p : Finset Site × Site => W p.1 p.2) := by
    apply Summable.of_eNorm
    apply ne_top_of_le_ne_top hmass
    apply tsum_le_tsum fun p => ?_
    change ‖(w p.1 p.2).toReal • mFourier p.2 θ‖ₑ ≤ w p.1 p.2
    rw [Complex.real_smul, eNorm_mul, enorm_real _ (hw _ _), ← ofReal_norm,
      Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one, mul_one]
  have hσ (z : Site) : σ z = (∑' A, W A z) / D := by
    dsimp only [σ, sigmaLaw, D]
    rw [deriv_twoPoint_eq hL hβ z, ENNReal.tsum_toReal_eq (fun A => hw A z), Complex.ofReal_div,
      Complex.ofReal_tsum, smul_eq_mul, ← mul_div_right_comm, ← tsum_mul_right]
    rfl
  have hW' : Summable (Function.uncurry fun (z : Site) (A : Finset Site) => W A z) :=
    (Equiv.prodComm Site (Finset Site)).summable_iff.mpr hW
  have hs : Summable σ := by
    have he : σ = fun z => (∑' A, W A z) * D⁻¹ := funext fun z => (hσ z).trans (div_eq_mul_inv _ _)
    rw [he]
    exact hW'.prod.mul_right _
  have hX : (volumeBiased L β (fun A => ‖X A‖ₑ ^ 2)) < ⊤ := by
    calc
      _ ≤ volumeBiased L β (fun _ => 1) := Auxiliary265.volumeBiased_mono' (fun A => by
        rw [← ofReal_norm]
        exact (pow_le_pow_left' (ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ A)) _
          ).trans_eq (one_pow _))
      _ < ⊤ := by rw [Auxiliary265.volumeBiased_one hβ]; exact ENNReal.one_lt_top
  have hsum : (∑' z, σ z) = clusterInner L β X v := by
    simp_rw [hσ]
    have hcomm : (∑' z : Site, ∑' A : Finset Site, W A z) =
        ∑' A : Finset Site, ∑' z : Site, W A z :=
      Summable.tsum_comm (f := fun (A : Finset Site) (z : Site) => W A z) hW
    rw [tsum_div_eq, hcomm]
    have hrow (A : Finset Site) :
        (∑' z, W A z) / D = (rootedMass L β A).toReal * v A / (chiReal L β : ℂ) := by
      obtain rfl | ha := A.eq_empty_or_nonempty
      · simp [W, w, rootedMass, rootProb_empty]
      have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
      have hWrow : (∑' z, W A z) = (rootProb L β A).toReal *
          ∑' z, (attachMeasure L β A z).toReal • mFourier z θ := by
        rw [← tsum_mul_left]
        exact tsum_congr fun z => by
          simp only [W, w, ENNReal.toReal_mul, mul_smul, Complex.real_smul]
      rw [hWrow, show v A = contactOperator L β (fourierMark θ) A from rfl, contact_series hL hβ]
      generalize (∑' z, (attachMeasure L β A z).toReal • mFourier z θ) = F
      simp only [rootedMass, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
        Complex.ofReal_natCast, D, Complex.ofReal_pow]
      field_simp [hG.ne', hχ.ne', hc]
    rw [← tsum_div_eq]
    simp_rw [hrow]
    rw [tsum_div_eq, reroot_contact_mark hL hβ]
    have heX := energy_finite hβ X hX
    have hev := contact_energy_finite hL hβ X (cov_finset (Auxiliary265.isCovariant_fourierMark θ)) heX
    exact (weighted_data hβ (fun A => conj (X A) * v A) (mass_prod_finite X v heX hev)).symm
  refine ⟨hs, ?_⟩
  rw [hsum]
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj]
  exact (contact_symm hL hβ X X (Auxiliary265.isCovariant_fourierMark θ)
    (Auxiliary265.isCovariant_fourierMark θ) hX hX).symm

end Auxiliary2979
end Z6

end
