module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
import Z6.Proofs.EntryDeletionIncrementKernelAux
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Brackets
import Z6.Foundations.RootedLaw
import Z6.Foundations.UniformIntegrability
import Z6.Foundations.TwoPoint
import Z6.Proofs.MomentGenerator

/-!
# The deletion operator on covariant cluster functions

The exterior row estimate and the two attachment marginals give the norm bound. The auxiliary
module handles rerooting and the lost marks.
-/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary468

variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)} {f g : Set (Fin 6 → ℤ) → ℂ}

private noncomputable def row (L : ℕ) (F : Set Site → Set Site → ℝ≥0∞)
    (A : Finset Site) (ω : Config) :=
  ∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B

private theorem condition_row (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ A, Measurable (row L F A)) :
    (∫⁻ ω, finLift (fun A => ∫⁻ η, row L F A η ∂percolationMeasure L β)
        (cluster ω 0) ∂percolationMeasure L β) =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B) := by
  classical
  let G (ω : Config) (A : Set Site) := ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
    (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B
  let E (A : Finset Site) : Set Config := {ω | cluster ω 0 = ↑A}
  have he (A : Finset Site) :
      (E A).indicator (fun ω => G ω A) =
        fun ω => row L F A ω * (E A).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    by_cases h : ω ∈ E A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one, row,
        Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A h]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have hm' (A : Finset Site) : Measurable ((E A).indicator (fun ω => G ω A)) := by
    rw [he]
    exact (hm _).mul (measurable_const.indicator (measurableSet_cluster_eq 0 _))
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ F, lintegral_comp_cluster_eq_tsum hβ,
    lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ G),
    lintegral_tsum fun A => (hm' A).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [finLift_coe, he, mul_comm]
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun _ h => cluster_conditioning_indep L β A 0 h) _ (hm A)
  have hid (ω) : row L F A (closeAt A ω) = row L F A ω := by
    unfold row
    rw [Auxiliary45.clustersOff_closeAt]
  simp only [hid] at h
  exact h.symm

private noncomputable def square (f : Shape) (K : Set Site) := ‖Auxiliary257.fFin f K‖ₑ ^ 2

private theorem square_inv (hf : IsCovariant θ f) (z : Site) (K : Set Site) :
    square f ((· + z) '' K) = square f K := by
  rw [square, square, Auxiliary257.fFin_cov hf]
  simp [← ofReal_norm, Auxiliary257.norm_mFourier_eq_one]

private theorem row_marginal (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : IsCovariant θ f) :
    (∫⁻ ω, finLift (fun A => ∫⁻ η, row L (fun _ => square f) A η ∂percolationMeasure L β)
      (cluster ω 0) ∂percolationMeasure L β) ≤
    susceptibility L β * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖f (cluster ω 0)‖ₑ ^ 2
      ∂percolationMeasure L β := by
  obtain ⟨hfirst, hsecond⟩ := (attachment_normalization hL hβ).2.2.2.2
  have hm (A : Finset Site) : Measurable (row L (fun _ => square f) A) :=
    Auxiliary45.measurable_tsum_clustersOff A (fun B => (B.encard : ℝ≥0∞) * mergeRate L A B * square f B)
      (fun B hB => by simp [square, Auxiliary257.fFin_of_infinite hB])
  have hrow (A : Finset Site) : row L (fun K _ => square f K) A =
      fun ω => (∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B) * square f A :=
    funext fun _ => ENNReal.tsum_mul_right
  have hm' (A : Finset Site) : Measurable (row L (fun K _ => square f K) A) := by
    rw [hrow]
    exact (Auxiliary57.measurable_exterior_first_rate L A).mul measurable_const
  rw [condition_row hβ _ hm, hsecond (square f) (square_inv hf), ← hfirst,
    ← condition_row hβ _ hm', ← lintegral_const_mul' _ _ (susceptibility_lt_top hβ).ne]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hω
  obtain ⟨A, ha⟩ := hω.exists_finset_coe
  rw [← ha, finLift_coe, hrow, lintegral_mul_const _ (Auxiliary57.measurable_exterior_first_rate L A),
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment, square,
    Auxiliary257.fFin_of_finite A.finite_toSet, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ← mul_assoc, mul_comm (susceptibility L β)]
  exact mul_le_mul_left (Auxiliary45.attachMoment_one_le hL β A) _

private theorem row_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (f : Shape) (A : Finset Site) :
    (A.card : ℝ≥0∞) * ‖op L β f A‖ₑ ^ 2 ≤ susceptibility L β *
      ∫⁻ ω, row L (fun _ => square f) A ω ∂percolationMeasure L β := by
  let χ := susceptibility L β
  let t := ‖op L β f A‖ₑ
  let R := ∫⁻ ω, row L (fun _ => square f) A ω ∂percolationMeasure L β
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have ht : t ≠ ⊤ := eNorm_ne_top
  have hc : 2 * t * χ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ht) hχ
  have hmass : ‖lift (op L β f) A‖ₑ = (A.card : ℝ≥0∞) * t := by
    rw [lift, eNorm_mul, mass_norm A.finite_toSet, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe]
  have hmeas : Measurable fun ω => t ^ 2 *
      ∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B :=
    measurable_const.mul (Auxiliary57.measurable_exterior_first_rate L A)
  have ha : 2 * t * χ * ((A.card : ℝ≥0∞) * t) ≤
      t ^ 2 * ((A.card : ℝ≥0∞) * χ) + χ ^ 2 * R := by
    rw [← hmass, lift_op_integral hβ hG]
    refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
    rw [← lintegral_const_mul' _ _ hc]
    refine (lintegral_mono (fun ω => young_row L f A ω t χ)).trans ?_
    rw [lintegral_add_left hmeas, lintegral_const_mul _ (Auxiliary57.measurable_exterior_first_rate L A),
      Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top hχ)]
    exact add_le_add (mul_le_mul_right (Auxiliary45.attachMoment_one_le hL β A) _) le_rfl
  have hf : χ * ((A.card : ℝ≥0∞) * t ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top hχ (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ht))
  apply (ENNReal.mul_le_mul_iff_right (chi_ne L β) hχ).mp
  apply (ENNReal.add_le_add_iff_left hf).mp
  change χ * (A.card * t ^ 2) + χ * (A.card * t ^ 2) ≤ χ * (A.card * t ^ 2) + χ * (χ * R)
  exact le_trans (le_of_eq (by ring)) (ha.trans_eq (by ring))

private theorem op_square (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hf : f ∈ clusterHilbert L β θ) :
    volumeBiased L β (fun A => ‖op L β f A‖ₑ ^ 2) ≤
      susceptibility L β ^ 2 * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  unfold volumeBiased
  rw [← mul_div_assoc, sq, mul_assoc]
  apply ENNReal.div_le_div_right
  refine le_trans ?_ (mul_le_mul_right (row_marginal hL hβ hf.1) _)
  rw [← lintegral_const_mul' _ _ (susceptibility_lt_top hβ).ne]
  refine lintegral_mono_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hω => ?_)
  obtain ⟨A, ha⟩ := hω.exists_finset_coe
  rw [← ha, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact row_bound hL hβ hG f A

private theorem op_mem (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hf : f ∈ clusterHilbert L β θ) :
    op L β f ∈ clusterHilbert L β θ := by
  exact ⟨op_cov hβ hG hf, (op_square hL hβ hG hf).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (susceptibility_lt_top hβ)) hf.2)⟩

private theorem norm_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hf : f ∈ clusterHilbert L β θ) :
    (volumeBiased L β (fun A => ‖op L β f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (chiReal L β) * (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) := by
  refine (ENNReal.rpow_le_rpow (op_square hL hβ hG hf) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), chiReal_coe,
    ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne,
    show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, ENNReal.pow_rpow_inv_natCast (by decide)]

private abbrev generator {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :=
  moment_generator_of_inputs.{0}
    (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
    (fun _ hl _ hb => attachment_normalization hl hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ

private theorem inner_op (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    clusterInner L β f (op L β g) = clusterInner L β (op L β f) g := by
  have h : clusterInner L β f (contactOperator L β g) =
      clusterInner L β (contactOperator L β f) g := by
    rw [inner_fin f g, inner_fin' f g]
    exact (contactOperator_self_adjoint_of_inputs (fun _ hl _ hb => generator hl hb)
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE) hL hβ θ
      (Auxiliary257.fFin f) (Auxiliary257.fFin g) (Auxiliary257.fFin_cov hf.1) (Auxiliary257.fFin_cov hg.1)
      (fFin_mem hβ hf) (fFin_mem hβ hg)).1
  let c := ((flowG L β * chiReal L β : ℝ) : ℂ)
  calc
    _ = c * clusterInner L β f (contactOperator L β g) := by
      unfold clusterInner volumeBiasedComplex op
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ω
      dsimp [c]
      ring
    _ = c * clusterInner L β (contactOperator L β f) g := by rw [h]
    _ = _ := by
      unfold clusterInner volumeBiasedComplex op
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [map_mul, Complex.conj_ofReal, c]
      ring

end Auxiliary468

/-- There the unnormalized operator is Gχ times contactOperator, and its bracket inner product is χ
times clusterInner. An increment of a pair energy sums over the new ordered pairs, allowing
extended nonnegative kernels. -/
theorem entry_deletion_increment_kernel {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let χ := chiReal L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
    let τ := twoPoint L β
    let X := fourierMark θ
    let inner := clusterInner L β
    let H := clusterHilbert L β θ
    let size := fun f : Set Site → ℂ => (volumeBiased L β fun A => ‖f A‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    let T := fun (f : Set Site → ℂ) A =>
      (flowG L β * χ : ℝ) * contactOperator L β f A
    let D := fun (f : Set Site → ℂ) A =>
      (χ : ℂ) * Jhat * X A * inner X f - T f A
    let lift := fun (f : Set Site → ℂ) A => ((A.encard : ℝ≥0∞).toReal : ℂ) * f A
    let increment := fun (b : Site → ℝ≥0∞) (B C : Finset Site) =>
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)
    (∀ f ∈ H, T f ∈ H ∧ size (T f) ≤ ENNReal.ofReal χ * size f) ∧
    (∀ f ∈ H, ∀ g ∈ H,
      Integrable (fun p => conj (f p.1) * T g p.1) (rootedLaw L β) ∧
      Integrable (fun p => conj (T f p.1) * g p.1) (rootedLaw L β) ∧
      inner f (T g) = inner (T f) g) ∧
    ∀ f ∈ H, ∀ b : Site → ℝ≥0∞, (∀ z, b (-z) = b z) →
      (∀ B C : Finset Site, B ⊆ C →
        ‖lift f C - lift f B‖ₑ ≤ increment b B C) →
      let t := contractedPairKernel L β b
      let b' := J ⋆ᵣ₊ (fun z => susceptibility L β * t 0 * τ z +
        2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)
      (∀ A : Finset Site,
        let diff := fun (y : Site) ω => lift f (cluster ω y) - lift f (clusterOff A ω y)
        Summable (fun y => (attachWeight L A y : ℂ) *
          ∫ ω, diff y ω ∂percolationMeasure L β) ∧
        (∀ y, Integrable (diff y) (percolationMeasure L β)) ∧
        lift (D f) A = ∑' y, (attachWeight L A y : ℂ) *
          ∫ ω, diff y ω ∂percolationMeasure L β) ∧
      (∀ B C : Finset Site, B ⊆ C →
        ‖lift (D f) C - lift (D f) B‖ₑ ≤ increment b' B C) := by
  intro Site χ J Jhat τ X inner H size T D lift increment
  have hG := Auxiliary45.flowG_pos_of_attachment_mean hβ (attachment_normalization hL hβ).2.2.2.1
  refine ⟨fun _ hf => ⟨Auxiliary468.op_mem hL hβ hG hf, Auxiliary468.norm_bound hL hβ hG hf⟩, ?_, ?_⟩
  · intro f hf g hg
    exact ⟨Auxiliary468.pair_int hβ hf (Auxiliary468.op_mem hL hβ hG hg),
      Auxiliary468.pair_int hβ (Auxiliary468.op_mem hL hβ hG hf) hg, Auxiliary468.inner_op hL hβ hf hg⟩
  · intro f hf b hb hinc t b'
    refine ⟨Auxiliary468.del_sum hβ hG hf, ?_⟩
    intro B C hBC
    change ‖Auxiliary468.lift (Auxiliary468.del L β θ f) C - Auxiliary468.lift (Auxiliary468.del L β θ f) B‖ₑ ≤ _
    rw [Auxiliary468.del_eq hβ hG hf, Auxiliary468.del_eq hβ hG hf]
    exact Auxiliary468.delta_bound hβ hb hinc (Auxiliary468.off_int hβ hf) B C hBC

end Z6
