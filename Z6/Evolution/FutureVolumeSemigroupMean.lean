module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeSemigroupMeanAux

/-!
# The future-volume semigroup and its biased mean

base:future-volume
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary52

private theorem measurable_marginal (L : ℕ) (s : ℝ≥0) {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] (f : Set Site → E) :
    AEStronglyMeasurable f (marginal L s) := by
  rw [marginal_atoms, aestronglyMeasurable_sum_measure_iff]
  exact fun B => aestronglyMeasurable_dirac.smul_measure _

private theorem ae_marginal {L : ℕ} {s : ℝ≥0} {P : Set Site → Prop} :
    (∀ᵐ C ∂marginal L s, P C) ↔ ∀ B : Finset Site, wgt L s B ≠ 0 → P B := by
  rw [marginal_atoms, Measure.ae_sum_iff]
  constructor
  · intro h B hB
    simpa using (Measure.ae_ennreal_smul_measure_iff hB).mp (h B)
  · intro h B
    by_cases hB : wgt L s B = 0
    · simp [hB]
    · simpa [Measure.ae_ennreal_smul_measure_iff hB] using h B hB

private theorem integrable_row {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {f : Set Site → ℂ}
    (hf : Integrable f (marginal L t)) {B : Finset Site} (hw : wgt L s B ≠ 0) :
    Integrable f (row L s t B) := by
  rw [marginal_rows L hst ht] at hf
  exact (integrable_smul_measure hw (wgt_finite L s B)).mp
    (hf.mono_measure (Measure.le_sum (fun A => wgt L s A • row L s t A) B))

private theorem complex_mean {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℂ)
    (hf : Integrable (fun q => f q.1) (rootedLaw L t)) :
    Integrable (fun q => finLift (cOp L s t f) q.1) (rootedLaw L s) ∧
    (∫ q, finLift (cOp L s t f) q.1 ∂rootedLaw L s) = ∫ q, f q.1 ∂rootedLaw L t := by
  let F := finLift (cOp L s t f)
  have hfm : Integrable f (marginal L t) :=
    (integrable_map_measure (measurable_marginal L t f) measurable_fst.aemeasurable).mpr hf
  have bound : ∫⁻ C, ‖F C‖ₑ ∂marginal L s ≤ ∫⁻ C, ‖f C‖ₑ ∂marginal L t := by
    rw [marginal_atoms, marginal_rows L hst ht, lintegral_sum_measure, lintegral_sum_measure]
    apply tsum_le_tsum
    intro B
    simp only [lintegral_smul_measure (wgt L s B), lintegral_dirac, smul_eq_mul, F, finLift_coe]
    by_cases hw : wgt L s B = 0
    · simp [hw]
    rw [cOp_row L s t ht (wgt_nonempty hw)]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hFm : Integrable F (marginal L s) :=
    ⟨measurable_marginal L s F, bound.trans_lt hfm.hasFiniteIntegral⟩
  refine ⟨hFm.comp_measurable measurable_fst, ?_⟩
  change (∫ q, F q.1 ∂rootedLaw L s) = _
  rw [← integral_map measurable_fst.aemeasurable (measurable_marginal L s F),
    ← integral_map measurable_fst.aemeasurable (measurable_marginal L t f)]
  change (∫ C, F C ∂marginal L s) = ∫ C, f C ∂marginal L t
  rw [marginal_atoms] at hFm ⊢
  rw [marginal_rows L hst ht] at hfm ⊢
  rw [integral_sum_measure hFm, integral_sum_measure hfm]
  apply tsum_congr
  intro B
  simp only [integral_smul_measure _ (wgt L s B), integral_dirac, F, finLift_coe]
  by_cases hw : wgt L s B = 0
  · simp [hw]
  rw [cOp_row L s t ht (wgt_nonempty hw)]

private theorem row_norm_bound {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Set Site → ℂ) (hf : Integrable f (marginal L t)) :
    eLpNorm (finLift fun B => eLpNorm f p (row L s t B)) p (marginal L s) ≤
      eLpNorm f p (marginal L t) := by
  let N := fun B => eLpNorm f p (row L s t B)
  have hm := measurable_marginal L s (finLift N)
  have hfm := hf.aestronglyMeasurable
  by_cases htop : p = ⊤
  · subst p
    rw [eLpNorm_exponent_top hm, eLpNorm_exponent_top hfm]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    apply ae_marginal.mpr
    intro B hw
    rw [finLift_coe, eNorm_eq_self, show N B = eLpNorm f ⊤ (row L s t B) from rfl,
      eLpNorm_exponent_top (integrable_row hst ht hf hw).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    have h := ae_le_eLpNormEssSup (f := f) (μ := marginal L t)
    rw [marginal_rows L hst ht, Measure.ae_sum_iff] at h
    rw [marginal_rows L hst ht]
    exact (Measure.ae_ennreal_smul_measure_iff hw).mp (h B)
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hpos := ENNReal.toReal_pos h0 htop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop hfm]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [marginal_atoms, marginal_rows L hst ht, lintegral_sum_measure, lintegral_sum_measure]
  apply tsum_le_tsum
  intro B
  simp only [lintegral_smul_measure (wgt L s B), lintegral_dirac, smul_eq_mul, finLift_coe, eNorm_eq_self, N]
  by_cases hw : wgt L s B = 0
  · simp [hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop
    (integrable_row hst ht hf hw).aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpos.ne', ENNReal.rpow_one]

private noncomputable abbrev density (L : ℕ) (s t : ℝ≥0) :=
  finLift (fun A => (seedSpatialMoment L s t 0 A).toReal)

private theorem operator_bound {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Set Site → ℂ) (hf : Integrable f (marginal L t)) :
    eLpNorm (finLift (cOp L s t f)) p (marginal L s) ≤
      eLpNorm (density L s t) ⊤ (marginal L s) ^ (1 - (p⁻¹).toReal) *
        eLpNorm f p (marginal L t) := by
  let d := eLpNorm (density L s t) ⊤ (marginal L s)
  let N := fun B => eLpNorm f p (row L s t B)
  let a := 1 - (p⁻¹).toReal
  have ha : 0 ≤ a := by
    apply sub_nonneg.mpr
    have h : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have hden : ∀ᵐ C ∂marginal L s, ‖density L s t C‖ₑ ≤ d := by
    dsimp only [d]
    rw [eLpNorm_exponent_top (measurable_marginal L s _)]
    exact ae_le_eLpNormEssSup
  have hpoint : ∀ᵐ C ∂marginal L s, ‖finLift (cOp L s t f) C‖ₑ ≤ ‖d ^ a * finLift N C‖ₑ := by
    apply ae_marginal.mpr
    intro B hw
    have hB := wgt_nonempty hw
    have hvol := ae_marginal.mp hden B hw
    have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
    rw [density, finLift_coe, ← row_total L s t hB, Real.eNorm_toReal (row_finite hs ht hB)] at hvol
    rw [finLift_coe, finLift_coe, eNorm_eq_self, cOp_row L s t ht hB]
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (integrable_row hst ht hf hw).aestronglyMeasurable
    have he : 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal = a := by simp [a, one_div]
    calc ‖∫ C, f C ∂row L s t B‖ₑ ≤ ∫⁻ C, ‖f C‖ₑ ∂row L s t B := eNorm_integral_le_lintegral_eNorm _
      _ ≤ eLpNorm f 1 (row L s t B) := lintegral_eNorm_le_eLpNorm_one
      _ ≤ N B * (row L s t B univ) ^ a := he ▸ hcomp
      _ ≤ N B * d ^ a := mul_le_mul_right (ENNReal.rpow_le_rpow hvol ha) _
      _ = _ := mul_comm _ _
  calc _ ≤ eLpNorm (fun C => d ^ a * finLift N C) p (marginal L s) :=
        eLpNorm_mono_eNorm_ae (measurable_marginal L s _) hpoint
    _ = d ^ a * eLpNorm (finLift N) p (marginal L s) :=
        eLpNorm_const_mul_ennreal (measurable_marginal L s _)
    _ ≤ _ := mul_le_mul_right (row_norm_bound hst ht hp f hf) _

private theorem lp_transport {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Set Site → ℂ) (hf : MemLp (fun q => f q.1) p (rootedLaw L t)) :
    (∀ᵐ q ∂rootedLaw L s, ∀ A : Finset Site, (A : Set Site) = q.1 →
      Integrable (fun w => (mass (later A w)).toReal • f (later A w)) (seedLaw L s t)) ∧
    eLpNorm (fun q => finLift (cOp L s t f) q.1) p (rootedLaw L s) ≤
      eLpNorm (fun q => density L s t q.1) ⊤ (rootedLaw L s) ^ (1 - (p⁻¹).toReal) *
        eLpNorm (fun q => f q.1) p (rootedLaw L t) := by
  let := isProbabilityMeasure_rootedLaw ht
  have hi : Integrable f (marginal L t) := (integrable_map_measure (measurable_marginal L t f)
    measurable_fst.aemeasurable).mpr (hf.integrable hp)
  constructor
  · apply ae_of_ae_map (p := fun C => ∀ A : Finset Site, (A : Set Site) = C →
      Integrable (fun w => (mass (later A w)).toReal • f (later A w)) (seedLaw L s t))
      measurable_fst.aemeasurable
    apply ae_marginal.mpr
    intro B hw A hAB
    replace hAB := Finset.coe_inj.mp hAB
    subst A
    exact integrable_seed hst ht (wgt_nonempty hw) (integrable_row hst ht hi hw)
  · have h := operator_bound hst ht hp f hi
    have he {E : Type} [NormedAddCommGroup E] (u : ℝ≥0) (g : Set Site → E) (r : ℝ≥0∞) :
        eLpNorm g r (marginal L u) = eLpNorm (fun q => g q.1) r (rootedLaw L u) :=
      eLpNorm_map_measure (measurable_marginal L u g) measurable_fst.aemeasurable
    rw [he s (finLift (cOp L s t f)) p, he s (density L s t) ⊤, he t f p] at h
    exact h

end Z6.Auxiliary52

namespace Z6

-- The explicit product law gives composition directly at intensity parameters.

set_option linter.unusedVariables false in
/-- The norms use the cluster marginal of the rooted law. -/
theorem future_volume_semigroup_mean_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_chi_bijection : ∀ (L : ℕ) (hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0)
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
  let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
    susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
      ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
  let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
    (chiReal L b / (chiReal L c * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
  let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
  (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
  (∀ f : Set Site → ℝ≥0∞, Measurable f →
    (∀ A : Finset Site, A.Nonempty →
      Ppos βs βt 0 A = 0 ∧
      (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
      ∀ g : Set Site → ℝ≥0∞, Measurable g →
        Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
    (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
      Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
    volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
  (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
    Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
    (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
      ∫ q, f q.1 ∂rootedLaw L βt) ∧
  (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
    MemLp (fun q => f q.1) p (rootedLaw L βt) →
    (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
      Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
        (seedLaw βs βt)) ∧
    eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
      Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) := by
  refine ⟨fun _ hA => Auxiliary52.posOp_one L βs βt hA, ?_, Auxiliary52.complex_mean hst hβt, ?_⟩
  · intro f hf
    exact ⟨fun A _ => Auxiliary52.posOp_rules L βs βt f hf A,
      fun _ hsl hlt _ hA => Auxiliary52.pos_comp L hsl hlt hβt hA f hf,
      Auxiliary52.pos_mean L hst hβt f hf⟩
  · exact fun _ hp f hf => Auxiliary52.lp_transport hst hβt hp f hf

end Z6

end
