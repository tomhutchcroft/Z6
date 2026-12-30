module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Alternating exposure at the common boundary -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary93

private def Cov (θ : UnitAddTorus (Fin 6)) (g : Set Site → ℂ) : Prop :=
  ∀ (A : Finset Site) (z : Site), g (A.image (· + z) : Set Site) = mFourier z θ * g A
private noncomputable def weighted (g : Set Site → ℂ) (ω : Config) : ℂ :=
  (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * g (cluster ω 0)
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
private theorem contact_cov {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (g : Set Site → ℂ) (hgc : Cov θ g) (hg : energy L β g < ⊤) :
    Cov θ (contactOperator L β g) := by
  intro A z
  rw [(contact_at hL hβ g hgc hg _).2.2, (contact_at hL hβ g hgc hg A).2.2,
    Finset.card_image_of_injective _ (add_left_injective z), ← mul_div_assoc]
  congr 1
  unfold row
  rw [← (translate z).tsum_eq, ← tsum_mul_left]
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
private theorem contact_energy {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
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
private theorem weighted_data {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℂ) (h : (∑' A : Finset Site, rootedMass L β A * ‖F A‖ₑ) < ⊤) :
    Integrable (weighted F) (percolationMeasure L β) ∧
    volumeBiasedComplex L β (fun _ A => F A) =
      (∑' A : Finset Site, ((rootedMass L β A).toReal : ℂ) * F A) / (chiReal L β : ℂ) := by
  let U (A : Set Site) := ((A.encard : ℝ≥0∞).toReal : ℂ) * F A
  have hU (A : Finset Site) : ‖U A‖ₑ = (A.card : ℝ≥0∞) * ‖F A‖ₑ := by
    simp only [U, eNorm_mul, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      enorm_real _ (ENNReal.natCast_ne_top _)]
  have hs : (∫⁻ ω, ‖U (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤ := by
    rw [lintegral_comp_cluster_eq_tsum hβ (fun A => ‖U A‖ₑ)]
    simpa only [hU, ← mul_assoc, rootedMass, rootProb] using h
  let v : Option (Finset Site) → ℂ := fun a => a.elim 0 (fun A => U A)
  have hv : (fun ω => U (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => v (Auxiliary45.finiteCluster 0 ω) := by
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hw
    simp [v, Auxiliary45.finiteCluster, hw]
  refine ⟨⟨?_, hs⟩, ?_⟩
  · exact ((measurable_of_countable v).comp (Auxiliary45.measurable_finiteCluster 0)).aestronglyMeasurable.congr
      hv.symm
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
private noncomputable def blockRow (L : ℕ) (β : ℝ≥0) (f : Set Site → ℂ) (A B : Finset Site) : ℂ :=
  (∑' z : Site, ((kernel L β A (B.image (· + z))).toReal : ℂ) * f (B.image (· + z) : Set Site)) /
    ((flowG L β ^ 2 * chiReal L β * A.card * B.card : ℝ) : ℂ)
private noncomputable def block (L : ℕ) (β : ℝ≥0) (f : Set Site → ℂ) : Set Site → ℂ :=
  finLift fun A => volumeBiasedComplex L β (fun _ B => finLift (blockRow L β f A) B)
private theorem block_shift_norm {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hf : Cov θ f) (A B : Finset Site) :
    (∑' z : Site, ‖((kernel L β A (B.image (· + z))).toReal : ℂ) *
      f (B.image (· + z) : Set Site)‖ₑ) ≤
      ENNReal.ofReal (chiReal L β * A.card * B.card) * ‖f (B : Set Site)‖ₑ := by
  simp_rw [eNorm_mul, normCov hf, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (kernel_shift_majorant hL hβ A B) _
private theorem blockRow_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hf : Cov θ f) (A B : Finset Site) :
    ‖blockRow L β f A B‖ₑ ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) * ‖f B‖ₑ := by
  obtain rfl | ha := A.eq_empty_or_nonempty
  · simp [blockRow]
  obtain rfl | hb := B.eq_empty_or_nonempty
  · simp [blockRow]
  have hG := Auxiliary243.flowG_pos hL hβ
  have ha' : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hb' : (0 : ℝ) < B.card := Nat.cast_pos.mpr hb.card_pos
  let d := flowG L β ^ 2 * chiReal L β * (A.card : ℝ) * B.card
  have hd : 0 < d := mul_pos (mul_pos (mul_pos (sq_pos_of_pos hG) (chi_pos hβ)) ha') hb'
  unfold blockRow
  rw [enorm_div_real _ hd]
  exact (ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans (block_shift_norm hL hβ f hf A B)) _).trans_eq
    (by
      rw [mul_comm, mul_div_assoc, ← ENNReal.ofReal_div_of_pos hd, mul_comm]
      congr 2
      dsimp [d]
      field_simp [hG.ne', (chi_pos hβ).ne', ha'.ne', hb'.ne'])
private theorem block_data {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hfc : Cov θ f) (hf : energy L β f < ⊤) (A : Finset Site) :
    Integrable (weighted (finLift (blockRow L β f A))) (percolationMeasure L β) ∧
    ‖block L β f A‖ₑ ≤ (ENNReal.ofReal ((flowG L β ^ 2)⁻¹) *
      ∑' B : Finset Site, rootedMass L β B * ‖f B‖ₑ) / susceptibility L β ∧
    block L β f A =
      (∑' B : Finset Site, ((shapeProb L β ∅ B * B.card).toReal : ℂ) *
        (((kernel L β A B).toReal : ℂ) * f B)) /
        ((flowG L β ^ 2 * chiReal L β ^ 2 * A.card : ℝ) : ℂ) := by
  have hm := mass_norm_finite hβ f hf
  have hbound : (∑' B : Finset Site, rootedMass L β B * ‖blockRow L β f A B‖ₑ) ≤
      ENNReal.ofReal ((flowG L β ^ 2)⁻¹) * ∑' B : Finset Site, rootedMass L β B * ‖f B‖ₑ := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun B => (mul_le_mul_right (blockRow_bound hL hβ f hfc A B) _).trans_eq
      (by ac_rfl)
  obtain ⟨hi, he⟩ := weighted_data hβ (finLift (blockRow L β f A))
    (by simpa only [finLift_coe] using hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm))
  refine ⟨hi, ?_, ?_⟩
  · rw [block, finLift_coe, he, enorm_div_real _ (chi_pos hβ), chi_ofReal hβ]
    simp only [finLift_coe]
    have hne (B : Finset Site) : rootedMass L β B ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.natCast_ne_top _)
    exact ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans
      ((tsum_congr fun B => by rw [eNorm_mul, enorm_real _ (hne B)]).le.trans hbound)) _
  · rw [block, finLift_coe, he]
    simp only [finLift_coe]
    let H (B : Finset Site) := ((kernel L β A B).toReal : ℂ) * f B
    have hS : (∑' B : Finset Site, ∑' z : Site, rootProb L β B * ‖H (B.image (· + z))‖ₑ) < ⊤ := by
      calc
        _ ≤ ∑' B : Finset Site, ENNReal.ofReal (chiReal L β * A.card) *
            (rootedMass L β B * ‖f B‖ₑ) := by
          refine tsum_le_tsum fun B => ?_
          rw [ENNReal.tsum_mul_left]
          apply (mul_le_mul_right (block_shift_norm hL hβ f hfc A B) _).trans_eq
          rw [ENNReal.ofReal_mul (mul_nonneg (chi_pos hβ).le (Nat.cast_nonneg A.card)), ENNReal.ofReal_natCast,
            rootedMass]
          ac_rfl
        _ < ⊤ := by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
    rw [← sum_shift_rooted L β H hS]
    let d := ((flowG L β ^ 2 * chiReal L β * A.card : ℝ) : ℂ)
    have hden : d * (chiReal L β : ℂ) = ((flowG L β ^ 2 * chiReal L β ^ 2 * A.card : ℝ) : ℂ) := by
      dsimp [d]; push_cast; ring
    rw [← hden, ← div_div]
    apply congrArg (fun v : ℂ => v / (chiReal L β : ℂ))
    rw [← tsum_div_eq (fun B => ((rootProb L β B).toReal : ℂ) *
      ∑' z, H (B.image (· + z))) d]
    refine tsum_congr fun B => ?_
    obtain rfl | hB := B.eq_empty_or_nonempty
    · simp [blockRow, rootedMass, rootProb]
    have hb : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
    unfold blockRow rootedMass
    simp only [H, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← show d = ((flowG L β ^ 2 : ℝ) : ℂ) * (chiReal L β : ℂ) * A.card by
      simp only [d, Complex.ofReal_mul, Complex.ofReal_natCast]]
    change ((rootProb L β B).toReal : ℂ) * B.card * ((∑' z, H (B.image (· + z))) /
      (d * B.card)) = ((rootProb L β B).toReal : ℂ) * (∑' z, H (B.image (· + z))) / d
    by_cases hd : d = 0
    · simp [hd]
    · field_simp
private theorem raw_norm_finite {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hfc : Cov θ f) (hf : energy L β f < ⊤) :
    (∑' p : Triple, raw L β p * (‖f p.2.1‖ₑ * ‖f p.2.2‖ₑ)) < ⊤ := by
  rw [tsum_prod (f := fun C p => raw L β (C, p) * (‖f p.1‖ₑ * ‖f p.2‖ₑ))]
  let r (C : Finset Site) := rootProb L β C / (C.card : ℝ≥0∞)
  let w (C A : Finset Site) := edge L β C A * ‖f A‖ₑ
  have hprod C : (∑' p : Finset Site × Finset Site, raw L β (C, p) * (‖f p.1‖ₑ * ‖f p.2‖ₑ)) =
      r C * (∑' A, w C A) ^ 2 := by
    rw [show (fun p : Finset Site × Finset Site => raw L β (C, p) * (‖f p.1‖ₑ * ‖f p.2‖ₑ)) =
        (fun p => r C * w C p.1 * w C p.2) by funext p; unfold raw r w; ac_rfl,
      tsum_prod (f := fun A B => r C * w C A * w C B)]
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, pow_two, mul_assoc]
  simp_rw [hprod]
  refine (tsum_le_tsum fun C => (mul_le_mul_right (raw_row_sq_le hL β f C) (r C)).trans_eq
    (show _ = susceptibility L β * (rootProb L β C * ∑' A : Finset Site,
        edge L β C A * ‖f A‖ₑ ^ 2) from ?_)).trans_lt ?_
  · obtain rfl | hc := C.eq_empty_or_nonempty
    · have he : rootProb L β ∅ = 0 := by rw [rootProb, rootProb_eq]; simp
      simp [r, he]
    rw [show r C * ((C.card * susceptibility L β) * _) =
        (r C * C.card) * (susceptibility L β * ∑' A : Finset Site, edge L β C A * ‖f A‖ₑ ^ 2)
        by ac_rfl]
    dsimp only [r]
    rw [ENNReal.div_mul_cancel (by exact_mod_cast hc.card_pos.ne')
        (ENNReal.natCast_ne_top _)]
    ac_rfl
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (susceptibility_lt_top hβ)
      (pair_weight_finite hL hβ _ (fun C z => by rw [normCov hfc]) hf)
private theorem boundary_data {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hfc : Cov θ f) (hf : energy L β f < ⊤)
    (v : Boundary → ℂ) (hv : ∀ p : Triple, ‖v (asBoundary p)‖ₑ ≤ ‖f p.2.1‖ₑ * ‖f p.2.2‖ₑ) :
    Integrable v (boundaryMeasure L β) ∧
    (∫ q, v q ∂boundaryMeasure L β) =
      (∑' C, ∑' A, ∑' B, ((raw L β (C, A, B)).toReal : ℂ) * v (asBoundary (C, A, B))) /
        ((flowG L β ^ 2 * chiReal L β ^ 3 : ℝ) : ℂ) := by
  let d := flowG L β ^ 2 * chiReal L β ^ 3
  have hd : 0 < d := mul_pos (sq_pos_of_pos (Auxiliary243.flowG_pos hL hβ)) (pow_pos (chi_pos hβ) 3)
  have hraw (p : Triple) : raw L β p ≠ ⊤ := by
    have hdiv : rootProb L β p.1 / p.1.card ≠ ⊤ := by
      obtain he | hne := p.1.eq_empty_or_nonempty
      · rw [he, rootProb, rootProb_eq]
        simp
      exact ENNReal.div_ne_top (measure_ne_top _ _) (by exact_mod_cast hne.card_pos.ne')
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hdiv (edge_ne_top hL β p.1 p.2.1))
      (edge_ne_top hL β p.1 p.2.2)
  have hcoeff (p : Triple) : raw L β p / ENNReal.ofReal d ≠ ⊤ :=
    ENNReal.div_ne_top (hraw p) (ENNReal.ofReal_ne_zero_iff.mpr hd)
  let F (p : Triple) := ((raw L β p).toReal : ℂ) * v (asBoundary p)
  have hF : Summable F := Summable.of_eNorm ((tsum_le_tsum fun p => by
    simp only [F, eNorm_mul, enorm_real _ (hraw p)]
    exact mul_le_mul_right (hv p) _).trans_lt (raw_norm_finite hL hβ f hfc hf)).ne
  rw [boundary_atoms hβ]
  refine ⟨integrable_sum_dirac hcoeff ?_, ?_⟩
  · change Summable (fun p : Triple => (raw L β p / ENNReal.ofReal d).toReal * ‖v (asBoundary p)‖)
    simpa only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_div, ENNReal.toReal_ofReal hd.le, div_mul_eq_mul_div] using hF.norm.div_const d
  · have hn : (∑' p, F p) = ∑' C, ∑' A, ∑' B, F (C, A, B) := by
      rw [hF.tsum_prod]
      exact tsum_congr fun C => (hF.prod_factor C).tsum_prod
    change (∫ q, v q ∂Measure.sum (fun p : Triple =>
      (raw L β p / ENNReal.ofReal d) • Measure.dirac (asBoundary p))) =
      (∑' C, ∑' A, ∑' B, F (C, A, B)) / (d : ℂ)
    rw [integral_sum_dirac hcoeff, ← hn, ← tsum_div_eq]
    refine tsum_congr fun p => ?_
    simp only [Complex.real_smul, ENNReal.toReal_div, ENNReal.toReal_ofReal hd.le,
      Complex.ofReal_div]
    ring
private noncomputable def mark (f : Set Site → ℂ) (q : Boundary) : ℂ :=
  conj (f q.2.1) * f q.2.2
private theorem mark_norm (f : Set Site → ℂ) (p : Triple) :
    ‖mark f (asBoundary p)‖ₑ = ‖f p.2.1‖ₑ * ‖f p.2.2‖ₑ := by
  simp only [mark, asBoundary, eNorm_mul, enorm_conj]
private theorem contact_square_form {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hfc : Cov θ f) (hf : energy L β f < ⊤) :
    volumeBiasedComplex L β (fun _ A => conj (f A) * contactOperator L β (contactOperator L β f) A) =
      ∫ q, mark f q ∂boundaryMeasure L β := by
  let g := contactOperator L β f
  let d := ((flowG L β * chiReal L β : ℝ) : ℂ)
  let χ := (chiReal L β : ℂ)
  have hgc := contact_cov hL hβ f hfc hf
  have hg := contact_energy hL hβ f hfc hf
  have he := (weighted_data hβ (fun A => conj (f A) * contactOperator L β g A)
    (mass_prod_finite f _ hf (contact_energy hL hβ g hgc hg))).2
  rw [he, (boundary_data hL hβ f hfc hf (mark f) (fun p => (mark_norm f p).le)).2]
  have hden : d * d * χ = ((flowG L β ^ 2 * chiReal L β ^ 3 : ℝ) : ℂ) := by
    dsimp [d, χ]; push_cast; ring
  have hr (A : Finset Site) : (rootedMass L β A).toReal * (conj (f A) * contactOperator L β g A) =
      ((rootProb L β A).toReal * (conj (f A) * row L β g A)) / d := by
    rw [(contact_at hL hβ g hgc hg A).2.2, rootedMass]
    obtain rfl | ha := A.eq_empty_or_nonempty
    · rw [rootProb, rootProb_eq]; simp
    have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← show d = (flowG L β : ℂ) * (chiReal L β : ℂ) from Complex.ofReal_mul _ _]
    have hd : d ≠ 0 := by
      dsimp [d]
      exact_mod_cast (mul_pos (Auxiliary243.flowG_pos hL hβ) (chi_pos hβ)).ne'
    field_simp
  simp_rw [hr, tsum_div_eq]
  rw [edge_flip hL hβ f g hfc hgc hf hg, ← hden, ← div_div, ← div_div]
  congr 2
  rw [← tsum_div_eq]
  refine tsum_congr fun C => ?_
  simp only [raw, ENNReal.toReal_mul, Complex.ofReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Complex.ofReal_div, Complex.ofReal_natCast, mark, asBoundary]
  simp_rw [show ∀ A B : Finset Site, ((rootProb L β C).toReal / (C.card : ℂ)) *
      (edge L β C A).toReal * (edge L β C B).toReal * (conj (f A) * f B) =
      ((rootProb L β C).toReal / (C.card : ℂ)) *
        (((edge L β C A).toReal * conj (f A)) * ((edge L β C B).toReal * f B)) by
    intro A B; ring, tsum_mul_left, tsum_mul_right]
  simp only [g, (contact_at hL hβ f hfc hf C).2.2, row, Complex.conj_tsum, map_mul, Complex.conj_ofReal]
  rw [show (((flowG L β * chiReal L β * C.card : ℝ) : ℂ)) = d * C.card by simp [d]]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
private noncomputable def closedMark (L : ℕ) (β : ℝ≥0) (f : Set Site → ℂ) (q : Boundary) : ℂ :=
  mark f q * ((closedFactor L β q.1 (q.2.1 ∩ q.2.2)).toReal : ℂ)
private theorem closed_le (L : ℕ) (β : ℝ≥0) (C : Finset Site) (S : Set Site) :
    closedFactor L β C S ≤ 1 := by
  rw [closedFactor, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
    rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg β.coe_nonneg ENNReal.toReal_nonneg)))
private theorem closedMark_norm (L : ℕ) (β : ℝ≥0) (f : Set Site → ℂ) (p : Triple) :
    ‖closedMark L β f (asBoundary p)‖ₑ ≤ ‖f p.2.1‖ₑ * ‖f p.2.2‖ₑ := by
  rw [closedMark, eNorm_mul, mark_norm]
  apply mul_le_of_le_one_right'
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le.trans (closed_le ..)
private theorem block_closed_form {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f : Set Site → ℂ) (hfc : Cov θ f) (hf : energy L β f < ⊤)
    (hprod : (∑' A : Finset Site, rootedMass L β A * ‖conj (f A) * block L β f A‖ₑ) < ⊤) :
    volumeBiasedComplex L β (fun _ A => conj (f A) * block L β f A) =
      ∫ q, closedMark L β f q ∂boundaryMeasure L β := by
  let b (C A B : Finset Site) := closedFactor L β C ((A : Set Site) ∩ B)
  let j (C A B : Finset Site) := shapeProb L β ∅ C / C.card *
    (shapeProb L β C A * mergeRate L C A) * edge L β C B * b C A B
  let F (C A B : Finset Site) := ((j C A B).toReal : ℂ) * (conj (f A) * f B)
  have hl (C A B : Finset Site) :
      (if 0 ∈ C then (A.card : ℝ≥0∞) * j C A B else 0) = raw L β (C, A, B) * b C A B := by
    rw [raw, rootProb, rootProb_eq]
    by_cases hc : 0 ∈ C <;> simp only [hc, ite_true, ite_false, ENNReal.zero_div, zero_mul, j, edge]
    ac_rfl
  have hr (C A B : Finset Site) :
      (if 0 ∈ A then (C.card : ℝ≥0∞) * j C A B else 0) =
        rootProb L β A * (shapeProb L β ∅ B * B.card) *
          (shapeProb L β (A ∪ B) C * (mergeRate L A C * mergeRate L B C)) := by
    rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A
    · simp only [ha, ite_true, j, edge]
      obtain rfl | hc := C.eq_empty_or_nonempty
      · simp
      calc
        _ = ((C.card : ℝ≥0∞) * (shapeProb L β ∅ C / C.card)) *
            (shapeProb L β C A * mergeRate L C A) *
            (shapeProb L β C B * (B.card * mergeRate L C B)) * b C A B := by ac_rfl
        _ = (shapeProb L β ∅ C * shapeProb L β C A * shapeProb L β C B * b C A B) *
              (B.card * (mergeRate L C A * mergeRate L C B)) := by
          rw [ENNReal.mul_div_cancel (by exact_mod_cast hc.card_pos.ne') (ENNReal.natCast_ne_top _)]
          ac_rfl
        _ = _ := by
          rw [show b C A B = closedFactor L β C ((A : Set Site) ∩ B) from rfl,
            ← triple_prob_factor hL, Auxiliary45.mergeRate_symm L (C : Set Site) A,
            Auxiliary45.mergeRate_symm L (C : Set Site) B]
          ac_rfl
    · simp [ha]
  have hbc (C A B : Finset Site) (z : Site) :
      b (C.image (· + z)) (A.image (· + z)) (B.image (· + z)) = b C A B := by
    simp only [b, closedFactor, Finset.coe_image, ← Set.image_inter (add_left_injective z),
      Auxiliary45.mergeRate_shift]
  have hshift (C A B : Finset Site) (z : Site) :
      F (C.image (· + z)) (A.image (· + z)) (B.image (· + z)) = F C A B := by
    have hp := shapeProb_shift L β ∅ C z
    simp only [Finset.image_empty] at hp
    simp only [F, j, hp, edge_shift, shapeProb_shift, Finset.coe_image,
      Auxiliary45.mergeRate_shift, hbc, Finset.card_image_of_injective _ (add_left_injective z)]
    rw [← Finset.coe_image, ← Finset.coe_image, mark_pair_shift hfc hfc]
  have hs' : (∑' C, ∑' A, ∑' B, if 0 ∈ C then (A.card : ℝ≥0∞) * ‖F C A B‖ₑ else 0) < ⊤ := by
    have hm : (∑' C, ∑' A, ∑' B, raw L β (C, A, B) * (‖f A‖ₑ * ‖f B‖ₑ)) < ⊤ := by
      have hs := raw_norm_finite hL hβ f hfc hf
      rw [tsum_prod (f := fun C p => raw L β (C, p) * (‖f p.1‖ₑ * ‖f p.2‖ₑ))] at hs
      exact (tsum_congr (fun C => tsum_prod (f := fun A B => raw L β (C, A, B) *
        (‖f A‖ₑ * ‖f B‖ₑ)))) ▸ hs
    refine (tsum_le_tsum fun C => tsum_le_tsum fun A => tsum_le_tsum fun B => ?_).trans_lt hm
    by_cases hc : 0 ∈ C
    · have hb := hl C A B
      simp only [hc, ite_true, F, eNorm_mul, enorm_conj] at hb ⊢
      rw [← mul_assoc]
      apply mul_le_mul_left
      calc
        _ ≤ (A.card : ℝ≥0∞) * j C A B := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_right ENNReal.ofReal_toReal_le _
        _ ≤ _ := by rw [hb]; exact mul_le_of_le_one_right' (closed_le ..)
    · simp [hc]
  rw [(weighted_data hβ _ hprod).2, (boundary_data hL hβ f hfc hf _ (closedMark_norm L β f)).2]
  have hcomplex (n : ℕ) (x : ℝ≥0∞) (w : ℂ) (P : Prop) [Decidable P] :
      (if P then (n : ℂ) * ((x.toReal : ℂ) * w) else 0) =
        (((if P then (n : ℝ≥0∞) * x else 0).toReal : ℝ) : ℂ) * w := by
    by_cases hP : P <;> simp [hP, ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc]
  have ht := reroot_triple F hshift hs'
  simp only [F, hcomplex, hl, hr, ENNReal.toReal_mul, Complex.ofReal_mul] at ht
  have hk (A B : Finset Site) : ((kernel L β A B).toReal : ℂ) =
      ∑' C : Finset Site, ((shapeProb L β (A ∪ B) C * (mergeRate L A C * mergeRate L B C)).toReal : ℂ) := by
    rw [kernel_expand hβ, ENNReal.tsum_toReal_eq, Complex.ofReal_tsum]
    exact fun C => ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL B C)))
  let J (A : Finset Site) := ∑' B : Finset Site, ((shapeProb L β ∅ B * B.card).toReal : ℂ) *
    (((kernel L β A B).toReal : ℂ) * f B)
  have he : (∑' C, ∑' A, ∑' B, ((raw L β (C, A, B)).toReal : ℂ) *
      closedMark L β f (asBoundary (C, A, B))) =
      ∑' A : Finset Site, (rootProb L β A).toReal * (conj (f A) * J A) := by
    refine (tsum_congr fun C => tsum_congr fun A => tsum_congr fun B => ?_).trans
      (ht.trans (tsum_congr fun A => ?_))
    · simp only [closedMark, mark, asBoundary, b]; ring
    · simp only [J, hk, ← tsum_mul_left, ← tsum_mul_right,
        ENNReal.toReal_mul, Complex.ofReal_mul]
      exact tsum_congr fun B => tsum_congr fun C => by ring
  rw [he]
  let d := ((flowG L β ^ 2 * chiReal L β ^ 2 : ℝ) : ℂ)
  have hd (A : Finset Site) :
      (rootedMass L β A).toReal * (conj (f A) * block L β f A) =
        ((rootProb L β A).toReal * (conj (f A) * J A)) / d := by
    rw [(block_data hL hβ f hfc hf A).2.2, rootedMass]
    obtain rfl | ha := A.eq_empty_or_nonempty
    · rw [rootProb, rootProb_eq]; simp
    have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← show d = ((flowG L β ^ 2 : ℝ) : ℂ) * ((chiReal L β ^ 2 : ℝ) : ℂ) from
      Complex.ofReal_mul _ _]
    by_cases hd : d = 0
    · simp [hd]
    · field_simp
      simp only [J, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
        Complex.ofReal_natCast, mul_assoc]
  simp_rw [hd, tsum_div_eq, div_div]
  congr 1
  dsimp [d]
  push_cast
  ring

end Auxiliary93

set_option linter.unusedVariables false in
/-- The Sec. 2 alternating kernel is written with the unanchored volume-biased shape law. Translating
the representative of the second shape reindexes the full lattice sum, with its phase canceled by
covariance of `f`. -/
theorem alternating_exposure_boundary_identity_of_inputs
    (h_alternating_cluster_kernel : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β := by
  intro G χ k s K B w integrand diff weighted contactTerm
  let F (A : Set (Fin 6 → ℤ)) := conj (f A) * contactOperator L β (contactOperator L β f) A
  let H (A : Set (Fin 6 → ℤ)) := conj (f A) * Auxiliary93.block L β f A
  have hfc : Auxiliary93.Cov θ f := fun A z => by rw [Finset.coe_image, hf]
  have he := Auxiliary93.energy_finite hβ f hf₂
  have ht := Auxiliary93.contact_energy hL hβ f hfc he
  have htc := Auxiliary93.contact_cov hL hβ f hfc he
  have hs (A D : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
      s A D z = ((Auxiliary93.kernel L β A (D.image (· + z))).toReal : ℂ) * f (D.image (· + z) : Set _) := by
    simp only [s, k, Auxiliary93.kernel, Finset.coe_image, hf, mul_assoc]
  have hK : K = Auxiliary93.blockRow L β f := by
    funext A D
    simp only [K, Auxiliary93.blockRow, hs, G, χ]
  have hB : B = Auxiliary93.block L β f := by simp only [B, Auxiliary93.block, hK]
  have hH : (∑' A : Finset (Fin 6 → ℤ), Auxiliary93.rootedMass L β A * ‖H A‖ₑ) < ⊤ := by
    let c := (ENNReal.ofReal ((flowG L β ^ 2)⁻¹) *
      ∑' A : Finset (Fin 6 → ℤ), Auxiliary93.rootedMass L β A * ‖f A‖ₑ) / susceptibility L β
    have hc : c < ⊤ := ENNReal.div_lt_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Auxiliary93.mass_norm_finite hβ f he).ne)
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    calc
      _ ≤ ∑' A : Finset (Fin 6 → ℤ), c * (Auxiliary93.rootedMass L β A * ‖f A‖ₑ) := by
        refine tsum_le_tsum fun A => ?_
        simp only [H, eNorm_mul, Auxiliary93.enorm_conj]
        exact (mul_le_mul_right (mul_le_mul_right (Auxiliary93.block_data hL hβ f hfc he A).2.1 _) _).trans_eq
          (by
            change Auxiliary93.rootedMass L β A * (‖f (A : Set _)‖ₑ * c) = _
            ac_rfl)
      _ < ⊤ := by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top hc (Auxiliary93.mass_norm_finite hβ f he)
  have hFi := (Auxiliary93.weighted_data hβ F (Auxiliary93.mass_prod_finite f _ he
    (Auxiliary93.contact_energy hL hβ _ htc ht))).1
  have hHi := (Auxiliary93.weighted_data hβ H hH).1
  have hd : weighted diff = Auxiliary93.weighted F - Auxiliary93.weighted H := by
    funext ω
    simp only [weighted, diff, hB, Auxiliary93.weighted, Pi.sub_apply, F, H]
    ring
  have hdin : integrand = Auxiliary93.mark f - Auxiliary93.closedMark L β f := by
    funext q
    simp only [integrand, w, Auxiliary93.mark, Auxiliary93.closedMark, Auxiliary93.closedFactor, Pi.sub_apply,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.ofReal_sub, Complex.ofReal_one]
    rw [mul_sub, mul_one, neg_mul]
  have hmark := (Auxiliary93.boundary_data hL hβ f hfc he (Auxiliary93.mark f) (fun p => (Auxiliary93.mark_norm f p).le)).1
  have hclosed := (Auxiliary93.boundary_data hL hβ f hfc he _ (Auxiliary93.closedMark_norm L β f)).1
  refine ⟨?_, ?_, ?_, hd ▸ hFi.sub hHi, hdin ▸ hmark.sub hclosed, ?_⟩
  · intro A D
    obtain rfl | ha := A.eq_empty_or_nonempty
    · simp [s, k, attachWeight]
    obtain rfl | hb := D.eq_empty_or_nonempty
    · simp [s, k, attachWeight]
    have hSeries := ((h_alternating_cluster_kernel L hL β hβ θ).1 ⟨A, ha⟩ ⟨D, hb⟩).2.2
    refine (hSeries.mul_right (f (D : Set _))).congr fun z => ?_
    let Dz := D.map (Equiv.addRight z).toEmbedding
    change mFourier z θ * ((∑' u : Auxiliary93.Site, ∑' v : Auxiliary93.Site, attachWeight L A u *
      (twoPointOff L β (A ∪ Dz) u v).toReal * attachWeight L Dz v : ℝ) : ℂ) *
        f (D : Set _) = ((Auxiliary93.kernel L β A (D.image (· + z))).toReal : ℂ) *
          mFourier z θ * f (D : Set _)
    rw [show Dz = D.image (· + z) from Finset.map_eq_image _ _,
      ← Auxiliary93.kernel_real L β A (D.image (· + z)) ha (hb.image _)]
    ring
  · intro g hg A
    rcases hg with h | h <;> subst g
    · obtain ⟨h₁, h₂, _⟩ := Auxiliary93.contact_at hL hβ f hfc he A
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂, _⟩ := Auxiliary93.contact_at hL hβ _ htc ht A
      exact ⟨h₁, h₂⟩
  · intro A
    rw [hK]
    exact (Auxiliary93.block_data hL hβ f hfc he A).1
  · rw [hdin]
    change _ = ∫ q, Auxiliary93.mark f q - Auxiliary93.closedMark L β f q ∂boundaryMeasure L β
    rw [integral_sub hmark hclosed, ← Auxiliary93.contact_square_form hL hβ f hfc he,
      ← Auxiliary93.block_closed_form hL hβ f hfc he hH]
    unfold volumeBiasedComplex
    change (∫ ω, weighted diff ω ∂percolationMeasure L β) / _ = _
    rw [hd]
    change (∫ ω, Auxiliary93.weighted F ω - Auxiliary93.weighted H ω ∂percolationMeasure L β) / _ = _
    rw [integral_sub hFi hHi, sub_div]
    rfl

end Z6

end
