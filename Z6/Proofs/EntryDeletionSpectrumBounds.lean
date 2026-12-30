module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Assembly.PhiBounds
import Z6.Proofs.EntryPairEnergyTreeBound
import Z6.Bridge.Law
import Z6.Foundations.Brackets

/-!
# Deletion spectrum bounds

The power estimates pass to linear combinations of iterates. Symmetry and Cauchy–Schwarz then give
the sharp contraction on each such combination.
-/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary505
noncomputable section

abbrev Site := Fin 6 → ℤ
abbrev M := Set Site → ℂ
abbrev Freq := UnitAddTorus (Fin 6)

variable {L : ℕ} {β : ℝ≥0} {θ : Freq} {f g : M}

-- For a symmetric operator the norms of the iterates are log-convex.
-- Any first ratio above the growth rate would persist at all subsequent steps.
private theorem first_le {a : ℕ → ℝ} {r C : ℝ} (hr : 0 ≤ r) (ha : ∀ n, 0 ≤ a n)
    (hcs : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (hb : ∀ n, a n ≤ C * r ^ n) :
    a 1 ≤ r * a 0 := by
  by_contra! h
  have hp : 0 < a 1 := (mul_nonneg hr (ha 0)).trans_lt h
  have h0 : 0 < a 0 := by
    by_contra! hz
    have := (hcs 0).trans (mul_nonpos_of_nonpos_of_nonneg hz (ha _))
    exact (sq_pos_of_pos hp).not_ge this
  let q := a 1 / a 0
  have hq : r < q := (lt_div_iff₀ h0).mpr h
  have hq0 := hr.trans_lt hq
  have hi (n : ℕ) : 0 < a n ∧ q * a n ≤ a (n + 1) := by
    induction n with
    | zero => exact ⟨h0, (div_mul_cancel₀ _ h0.ne').le⟩
    | succ n ih =>
      have hp' := (mul_pos hq0 ih.1).trans_le ih.2
      refine ⟨hp', le_of_mul_le_mul_left ?_ ih.1⟩
      calc
        a n * (q * a (n + 1)) = (q * a n) * a (n + 1) := by ring
        _ ≤ a (n + 1) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hp'.le
        _ ≤ _ := hcs n
  have hl (n : ℕ) : a 0 * q ^ n ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ q]
      exact (mul_le_mul_of_nonneg_left ih hq0.le).trans (hi n).2
  have hC : 0 < C := h0.trans_le (by simpa using hb 0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos h0 hC) ((div_lt_one hq0).mpr hq)
  rw [div_pow, lt_div_iff₀ hC, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hq0 n), mul_comm _ C] at hn
  exact hn.not_ge ((hl n).trans (hb n))

private def V : M := fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)

private theorem vol_cov : IsCovariant 0 V := by
  intro A _ z
  simp [V, Set.encard_vadd_set, mFourier]

private theorem vol_energy (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ‖V A‖ₑ ^ 2) ≤ ENNReal.ofReal (3 * chiReal L β ^ 4) := by
  have he : volumeBiased L β (fun A => ‖V A‖ₑ ^ 2) =
      volumeMoment L β 3 / susceptibility L β := by
    unfold volumeBiased volumeMoment
    congr 1
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
    simp only [V, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h]
    ring
  have ht : volumeMoment L β 3 ≤ 3 * susceptibility L β ^ 5 := by
    simpa [Nat.doubleFactorial] using volumeMoment_le_tree L β (k := 3) (by decide)
  rw [he]
  apply (ENNReal.div_le_div_right ht _).trans_eq
  rw [show 5 = 4 + 1 from rfl, pow_succ, ← mul_assoc, ENNReal.mul_div_cancel_right
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_pow (Auxiliary214.chiReal_pos' hβ).le, Auxiliary214.ofReal_chiReal hβ, ENNReal.ofReal_ofNat]

private theorem contact_vol (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    contactOperator L β V A = (zetaReal L β : ℂ) * (attachRate L β 2 A : ℂ) := by
  let S := fun ω => ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1
  have hm : Measurable S := Auxiliary49.measurable_pair_sum_off L A
  have he : ∫⁻ ω, S ω ∂percolationMeasure L β = attachMoment L β A 2 :=
    Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L β A
  have ht : (∫⁻ ω, S ω ∂percolationMeasure L β) ≠ ⊤ := by
    rw [he]
    exact ((Auxiliary49.attachMoment_le hL β A 2).trans_lt
      (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2))).ne
  have ha := ae_lt_top' hm.aemeasurable ht
  have hi : (∫ ω, ∑' B : clustersOff A ω,
       ((B.1.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B.1).toReal : ℂ) * V B.1
       ∂percolationMeasure L β) = ((attachMoment L β A 2).toReal : ℂ) := by
    rw [← he, ← integral_toReal hm.aemeasurable ha, ← integral_complex_ofReal]
    refine integral_congr_ae (ha.mono fun ω hω => ?_)
    dsimp only [S] at hω ⊢
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hω.ne), Complex.ofReal_tsum]
    apply tsum_congr
    intro B
    simp only [V, ENNReal.toReal_mul, ENNReal.toReal_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [contactOperator, finLift_coe, hi, attachRate, volumeMoment_two,
    volumeSecondMoment_toReal_eq hβ]
  have hz : (zetaReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Auxiliary214.zetaReal_pos' hβ).ne'
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

private theorem zero_mark {A : Finset Site} (hA : A.Nonempty) : fourierMark 0 A = 1 := by
  have hcard : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [fourierMark, Finset.tsum_subtype' A (fun x => mFourier x 0)]
  simp [mFourier, Set.encard_coe_eq_coe_finsetCard, hcard]

private def eSize (L : ℕ) (β : ℝ≥0) (f : M) :=
  (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)

private def sz (L : ℕ) (β : ℝ≥0) (f : M) := (eSize L β f).toReal

private theorem nonneg (L : ℕ) (β : ℝ≥0) (f : M) : 0 ≤ sz L β f := ENNReal.toReal_nonneg

private theorem sz_sq (L : ℕ) (β : ℝ≥0) (f : M) :
    sz L β f ^ 2 = (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal := by
  rw [sz, eSize, ← ENNReal.toReal_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem size_lp (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : M) :
    eSize L β f = eLpNorm (fun p => f p.1) 2 (rootedLaw L β) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    (Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖f A‖ₑ ^ 2)]
  rfl

private theorem size_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : M) :
    eSize L β (f + g) ≤ eSize L β f + eSize L β g := by
  simp only [size_lp hβ]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem size_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ) (f : M) :
    eSize L β (c • f) = ‖c‖ₑ * eSize L β f := by
  rw [size_lp hβ, size_lp hβ]
  exact eLpNorm_const_smul c (fun p => f p.1) 2 (rootedLaw L β)

private theorem size_fin (hf : f ∈ clusterHilbert L β θ) : eSize L β f ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.2.ne

private theorem mem_of_size (hc : IsCovariant θ f) (he : eSize L β f < ⊤) :
    f ∈ clusterHilbert L β θ := by
  refine ⟨hc, ?_⟩
  have hs := ENNReal.pow_lt_top (n := 2) he
  rw [eSize, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hs
  exact hs

private theorem sz_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ) (f : M) :
    sz L β (c • f) = ‖c‖ * sz L β f := by
  rw [sz, size_mul hβ, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rfl

private theorem mem_add (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    f + g ∈ clusterHilbert L β θ :=
  mem_of_size (Auxiliary140.cov_add hf.1 hg.1) ((size_add hβ f g).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(size_fin hf).lt_top, (size_fin hg).lt_top⟩))

private theorem mem_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ)
    (hf : f ∈ clusterHilbert L β θ) : c • f ∈ clusterHilbert L β θ := by
  refine mem_of_size (Auxiliary140.cov_mul c hf.1) ?_
  rw [size_mul hβ]
  exact ENNReal.mul_lt_top (by simp) (size_fin hf).lt_top

private theorem mem_contact (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) : contactOperator L β f ∈ clusterHilbert L β θ :=
  ⟨Auxiliary140.contact_covariant hL hβ f hf.1 hf.2, (Auxiliary140.contact_sq_le hL hβ f hf.1 hf.2).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf.2)⟩

private theorem mem_mark (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    fourierMark θ ∈ clusterHilbert L β θ := by
  refine ⟨Auxiliary265.isCovariant_fourierMark θ, lt_of_le_of_lt ?_
    (show volumeBiased L β (fun _ => 1) < ⊤ by rw [Auxiliary265.volumeBiased_one hβ]; simp)⟩
  apply Auxiliary265.volumeBiased_mono'
  intro A
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact pow_le_one₀ (by positivity) (ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ A))

-- The product estimate also gives both integrability assertions in the conclusion.
private theorem prod_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : M) :
    volumeBiased L β (fun A => ‖f A‖ₑ * ‖g A‖ₑ) ≤ eSize L β f * eSize L β g := by
  have h := ENNReal.rpow_le_rpow (Auxiliary214.volumeBiased_cs hβ (fun A => ‖f A‖ₑ)
    (fun A => ‖g A‖ₑ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h

private theorem enorm_pair (a b : ℂ) : ‖conj a * b‖ₑ = ‖a‖ₑ * ‖b‖ₑ := by
  rw [eNorm_mul, ← ofReal_norm (x := conj a), Complex.norm_conj, ofReal_norm]

private theorem integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    Integrable (fun p => conj (f p.1) * g p.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simp_rw [enorm_pair]
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖f A‖ₑ * ‖g A‖ₑ)]
  exact (prod_le hβ f g).trans_lt (ENNReal.mul_lt_top (size_fin hf).lt_top (size_fin hg).lt_top)

private theorem cs (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    ‖clusterInner L β f g‖ ≤ sz L β f * sz L β g := by
  have hb := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ (fun A => conj (f A) * g A)
  simp only [ofReal_norm, enorm_pair] at hb
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (size_fin hf) (size_fin hg))
    (hb.trans (prod_le hβ f g))
  rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at he
  exact he

private theorem self (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : M) :
    clusterInner L β f f = ((sz L β f ^ 2 : ℝ) : ℂ) := by
  rw [sz_sq]
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2) (fun K => sq_nonneg _)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ A
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem inner_mul (c : ℂ) (f g : M) :
    clusterInner L β f (c • g) = c * clusterInner L β f g :=
  Auxiliary265.inner_const_mul_right c f g

private theorem inner_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) {u : M}
    (hu : u ∈ clusterHilbert L β θ) (hf : f ∈ clusterHilbert L β θ)
    (hg : g ∈ clusterHilbert L β θ) :
    clusterInner L β u (f + g) = clusterInner L β u f + clusterInner L β u g := by
  have hi (v : M) (hv : v ∈ clusterHilbert L β θ) :
      Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        (conj (u (cluster ω 0)) * v (cluster ω 0))) (percolationMeasure L β) := by
    refine ⟨Auxiliary265.aestronglyMeasurable_comp_cluster hβ
      (fun A => ((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (u A) * v A)), ?_⟩
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun ω => Auxiliary265.enorm_weight_mul_le _ _ _)
      (Auxiliary265.lintegral_cs hβ (fun K => ‖u K‖ₑ) (fun K => ‖v K‖ₑ))) ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (size_fin hu).lt_top (size_fin hv).lt_top)
      (susceptibility_lt_top hβ)
  simp only [clusterInner, volumeBiasedComplex, Pi.add_apply]
  rw [← add_div, ← integral_add (hi f hf) (hi g hg)]
  simp only [mul_add]

private def Jhat (L : ℕ) (θ : Freq) : ℂ := ∑' z, (interaction L z : ℂ) * mFourier z θ

private theorem conj_Jhat (L : ℕ) (θ : Freq) : conj (Jhat L θ) = Jhat L θ := by
  unfold Jhat
  rw [Complex.conj_tsum]
  refine (tsum_congr ?_).trans ((Equiv.neg Site).tsum_eq
    (fun z => (interaction L z : ℂ) * mFourier z θ))
  intro z
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, mFourier_neg, Bridge.interaction_neg]

private def D (L : ℕ) (β : ℝ≥0) (θ : Freq) (f : M) : M := fun A =>
  (chiReal L β : ℂ) * Jhat L θ * fourierMark θ A * clusterInner L β (fourierMark θ) f -
    (flowG L β * chiReal L β : ℝ) * contactOperator L β f A

private theorem form (L : ℕ) (β : ℝ≥0) (θ : Freq) (f : M) :
    D L β θ f = ((chiReal L β : ℂ) * Jhat L θ * clusterInner L β (fourierMark θ) f) •
      fourierMark θ + (-((flowG L β * chiReal L β : ℝ) : ℂ)) • contactOperator L β f := by
  funext A
  simp only [D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)

include hL hβ in
private theorem mem_D (hf : f ∈ clusterHilbert L β θ) : D L β θ f ∈ clusterHilbert L β θ := by
  rw [form]
  exact mem_add hβ (mem_mul hβ _ (mem_mark hβ _)) (mem_mul hβ _ (mem_contact hL hβ hf))

include hL hβ in
private theorem pairing (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    clusterInner L β f (D L β θ g) =
      (chiReal L β : ℂ) * Jhat L θ * clusterInner L β (fourierMark θ) g *
        clusterInner L β f (fourierMark θ) -
      (flowG L β * chiReal L β : ℝ) * clusterInner L β f (contactOperator L β g) := by
  rw [form, inner_add hβ hf (mem_mul hβ _ (mem_mark hβ _))
    (mem_mul hβ _ (mem_contact hL hβ hg)), inner_mul, inner_mul, neg_mul, sub_eq_add_neg]

include hL hβ in
private theorem symm_D (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    clusterInner L β f (D L β θ g) = clusterInner L β (D L β θ f) g := by
  rw [← Auxiliary140.inner_conj L β g, pairing hL hβ hf hg, pairing hL hβ hg hf]
  simp only [map_sub, map_mul, Complex.conj_ofReal, conj_Jhat, Auxiliary140.inner_conj]
  rw [Auxiliary140.contact_symm hL hβ f g hf.1 hg.1 hf.2 hg.2]
  ring

include hL hβ in
private theorem D_add (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    D L β θ (f + g) = D L β θ f + D L β θ g := by
  have hT : contactOperator L β (f + g) = contactOperator L β f + contactOperator L β g :=
    Auxiliary140.contact_add hL hβ f g hf.1 hg.1 hf.2 hg.2
  funext A
  simp only [D, hT, inner_add hβ (mem_mark hβ θ) hf hg, Pi.add_apply]
  ring

private theorem D_mul (L : ℕ) (β : ℝ≥0) (θ : Freq) (c : ℂ) (f : M) :
    D L β θ (c • f) = c • D L β θ f := by
  have hT : contactOperator L β (c • f) = c • contactOperator L β f := Auxiliary140.contact_mul L β c f
  funext A
  simp only [D, hT, inner_mul, Pi.smul_apply, smul_eq_mul]
  ring

include hL hβ in
private theorem mem_iter (hf : f ∈ clusterHilbert L β θ) (n : ℕ) :
    (D L β θ)^[n] f ∈ clusterHilbert L β θ := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_D hL hβ ih

variable {r : ℝ}

private def Controlled (L : ℕ) (β : ℝ≥0) (θ : Freq) (r : ℝ) (f : M) : Prop :=
  f ∈ clusterHilbert L β θ ∧ ∃ C : ℝ, ∀ n : ℕ, sz L β ((D L β θ)^[n] f) ≤ C * r ^ n

include hL hβ in
private theorem Controlled.add (hf : Controlled L β θ r f) (hg : Controlled L β θ r g) :
    Controlled L β θ r (f + g) := by
  obtain ⟨hf, a, ha⟩ := hf
  obtain ⟨hg, b, hb⟩ := hg
  refine ⟨mem_add hβ hf hg, a + b, fun n => ?_⟩
  have hadd : (D L β θ)^[n] (f + g) = (D L β θ)^[n] f + (D L β θ)^[n] g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact D_add hL hβ (mem_iter hL hβ hf n) (mem_iter hL hβ hg n)
  have h1 := size_fin (mem_iter hL hβ hf n)
  have h2 := size_fin (mem_iter hL hβ hg n)
  rw [hadd, add_mul]
  refine le_trans ?_ (add_le_add (ha n) (hb n))
  unfold sz
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (size_add hβ _ _)

include hβ in
private theorem Controlled.mul (c : ℂ) (hf : Controlled L β θ r f) :
    Controlled L β θ r (c • f) := by
  obtain ⟨hf, a, ha⟩ := hf
  refine ⟨mem_mul hβ c hf, ‖c‖ * a, fun n => ?_⟩
  have he : (D L β θ)^[n] (c • f) = c • (D L β θ)^[n] f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, D_mul, Function.iterate_succ_apply']
  rw [he, sz_mul hβ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)

include hL hβ in
private theorem Controlled.next (hf : Controlled L β θ r f) :
    Controlled L β θ r (D L β θ f) := by
  obtain ⟨hf, a, ha⟩ := hf
  refine ⟨mem_D hL hβ hf, a * r, fun n => ?_⟩
  rw [← Function.iterate_succ_apply, mul_assoc, ← pow_succ']
  exact ha _

include hL hβ in
private theorem contraction (hr : 0 ≤ r) (hf : Controlled L β θ r f) :
    sz L β (D L β θ f) ≤ r * sz L β f := by
  obtain ⟨hf, C, hC⟩ := hf
  refine first_le (a := fun n => sz L β ((D L β θ)^[n] f)) hr (fun _ => nonneg _ _ _) ?_ hC
  intro n
  have hu := mem_iter hL hβ hf n
  have h := cs hβ hu (mem_D hL hβ (mem_D hL hβ hu))
  rw [symm_D hL hβ hu (mem_D hL hβ hu), self hβ, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  simpa only [Function.iterate_succ_apply'] using h

include hβ in
private theorem kernel_finite {b : Site → ℝ≥0∞} (hb : ∀ z, b z ≤ 1) :
    (⨆ z, contractedPairKernel L β b z) < ⊤ := by
  refine lt_of_le_of_lt (b := susceptibility L β * susceptibility L β)
    (iSup_le fun z => ?_) (ENNReal.mul_lt_top (susceptibility_lt_top hβ) (susceptibility_lt_top hβ))
  let τ := twoPoint L β
  rw [contractedPairKernel, Auxiliary467.conv_eq]
  calc
    _ ≤ ∑' y, (τ ⋆ᵣ₊ τ) (z - y) :=
      tsum_le_tsum fun y => mul_le_of_le_one_left' (hb y)
    _ = ∑' y, (τ ⋆ᵣ₊ τ) y := (Equiv.subLeft z).tsum_eq _
    _ = _ := by
      simp_rw [Auxiliary467.conv_eq]
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, τ, Auxiliary467.tsum_sub_right, ENNReal.tsum_mul_right,
        tsum_twoPoint]

include hβ in
private theorem of_test {b : Site → ℝ≥0∞} (hr : 0 ≤ r)
    (hf : f ∈ clusterHilbert L β θ) (hb : ∀ z, b z ≤ 1)
    (hp : ∀ n : ℕ, (ENNReal.ofReal (chiReal L β) * volumeBiased L β
      (fun A => ‖(D L β θ)^[n] f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (3 * chiReal L β)) * (⨆ z, contractedPairKernel L β b z) *
        ENNReal.ofReal r ^ n) : Controlled L β θ r f := by
  let B := ENNReal.ofReal (Real.sqrt (3 * chiReal L β)) * (⨆ z, contractedPairKernel L β b z)
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kernel_finite hβ hb)
  have hχ := Auxiliary214.chiReal_pos' hβ
  refine ⟨hf, B.toReal / Real.sqrt (chiReal L β), fun n => ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hB.ne (ENNReal.pow_ne_top
    ENNReal.ofReal_ne_top)) (hp n)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hχ.le, ← Real.sqrt_eq_rpow, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hχ), mul_comm]
  exact h

variable {e : ℝ}

include hL hβ in
private theorem datum (he : 0 ≤ e) (hf : Controlled L β θ (chiReal L β * e) f)
    (hg : g ∈ clusterHilbert L β θ) :
    ‖Jhat L θ * clusterInner L β (fourierMark θ) f * clusterInner L β g (fourierMark θ) -
      (flowG L β : ℂ) * clusterInner L β g (contactOperator L β f)‖ ≤
      e * sz L β g * sz L β f := by
  have hχ := Auxiliary214.chiReal_pos' hβ
  have h := (cs hβ hg (mem_D hL hβ hf.1)).trans (mul_le_mul_of_nonneg_left
    (contraction hL hβ (mul_nonneg hχ.le he) hf) (nonneg _ _ _))
  apply le_of_mul_le_mul_left _ hχ
  conv_lhs => arg 1; rw [← Real.norm_of_nonneg hχ.le, ← Complex.norm_real]
  rw [← norm_mul]
  rw [pairing hL hβ hg hf.1, Complex.ofReal_mul] at h
  convert h using 1
  · congr 1
    ring
  · ring

include hL hβ in
private theorem Controlled.contact (hx : Controlled L β θ r (fourierMark θ))
    (hf : Controlled L β θ r f) : Controlled L β θ r (contactOperator L β f) := by
  let a := ((flowG L β * chiReal L β : ℝ) : ℂ)
  let b := (chiReal L β : ℂ) * Jhat L θ * clusterInner L β (fourierMark θ) f
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Auxiliary243.flowG_pos hL hβ) (Auxiliary214.chiReal_pos' hβ)).ne'
  have heq : contactOperator L β f =
      a⁻¹ • (b • fourierMark θ + (-1 : ℂ) • D L β θ f) := by
    rw [form]
    change _ = a⁻¹ • (b • fourierMark θ + (-1 : ℂ) •
      (b • fourierMark θ + (-a) • contactOperator L β f))
    rw [neg_one_smul, neg_add_rev, neg_smul, neg_neg, add_comm (a • _), add_neg_cancel_left,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [heq]
  exact Controlled.mul hβ _ (Controlled.add hL hβ (Controlled.mul hβ _ hx)
    (Controlled.mul hβ _ (Controlled.next hL hβ hf)))

include hL hβ in
private theorem perp (he : 0 ≤ e) (hf : Controlled L β θ (chiReal L β * e) f)
    (ho : clusterInner L β (fourierMark θ) f = 0) :
    sz L β (contactOperator L β f) ≤ e / flowG L β * sz L β f := by
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have h := contraction hL hβ (mul_nonneg hχ.le he) hf
  rw [form, ho, mul_zero, zero_smul, zero_add, sz_mul hβ, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hG hχ).le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hG]
  apply le_of_mul_le_mul_left _ hχ
  convert h using 1 <;> ring

include hL hβ in
private theorem project (he : 0 ≤ e) (hf : Controlled L β θ (chiReal L β * e) f)
    (hg : g ∈ clusterHilbert L β θ) (ho : clusterInner L β (fourierMark θ) g = 0)
    {c d : ℂ} (heq : g = c • contactOperator L β f + d • fourierMark θ) :
    sz L β g ≤ ‖c‖ * (e / flowG L β) * sz L β f := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hz : clusterInner L β g (fourierMark θ) = 0 := by
    rw [← Auxiliary140.inner_conj, ho, map_zero]
  have h := datum hL hβ he hf hg
  rw [hz, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le] at h
  have hgg : clusterInner L β g g = c * clusterInner L β g (contactOperator L β f) := by
    conv_lhs => arg 4; rw [heq]
    rw [inner_add hβ hg (mem_mul hβ c (mem_contact hL hβ hf.1))
      (mem_mul hβ d (mem_mark hβ θ)), inner_mul, inner_mul, hz, mul_zero, add_zero]
  have hi := congrArg norm hgg
  rw [self hβ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul] at hi
  rcases (nonneg L β g).eq_or_lt with h0 | hp
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg he hG.le)) (nonneg _ _ _)
  apply le_of_mul_le_mul_left _ (mul_pos hG hp)
  calc
    _ = ‖c‖ * (flowG L β * ‖clusterInner L β g (contactOperator L β f)‖) := by
      rw [mul_assoc, ← sq, hi]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq (by field_simp)

include hL hβ in
private theorem mark_bounds (he : 0 ≤ e)
    (hx : Controlled L β θ (chiReal L β * e) (fourierMark θ)) :
    let X := fourierMark θ
    let N := markResidual L β θ
    let A := markVariance L β θ
    0 < phi L β θ ∧ A < ⊤ ∧
    Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
    Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
    ‖markRayleigh L β θ - Jhat L θ * (phi L β θ / flowG L β : ℝ)‖ ≤ e / flowG L β ∧
    ‖clusterInner L β N (contactOperator L β N)‖ ≤ e * A.toReal / flowG L β ∧
    (1 / 2 ≤ flowG L β → A.toReal ≤ 4 * e ^ 2) := by
  intro X N A
  let q := markRayleigh L β θ
  have hG := Auxiliary243.flowG_pos hL hβ
  obtain ⟨_, h1, hl, hu⟩ := phi_bounds hL hβ θ
  have hp := hl.trans_le hu
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  have hxx : clusterInner L β X X = (phi L β θ : ℂ) := Auxiliary265.inner_fourierMark_self hβ θ
  have hs : sz L β X ^ 2 = phi L β θ := Complex.ofReal_injective ((self hβ X).symm.trans hxx)
  have hqx : q * (phi L β θ : ℂ) = clusterInner L β X (contactOperator L β X) :=
    div_mul_cancel₀ _ hp'
  have heq : N = (1 : ℂ) • contactOperator L β X + (-q) • X := by
    funext B
    simp [N, markResidual, X, q, sub_eq_add_neg]
  have htx := Controlled.contact hL hβ hx hx
  have hn : Controlled L β θ (chiReal L β * e) N := heq.symm ▸
    Controlled.add hL hβ (Controlled.mul hβ 1 htx) (Controlled.mul hβ (-q) hx)
  have ho : clusterInner L β X N = 0 := by
    rw [heq, one_smul, inner_add hβ hx.1 htx.1 (mem_mul hβ _ hx.1), inner_mul, hxx,
      neg_mul, hqx, add_neg_cancel]
  refine ⟨hp, hn.1.2, integrable hβ hx.1 htx.1,
    integrable hβ hn.1 (mem_contact hL hβ hn.1), ?_, ?_, ?_⟩
  · have h := datum hL hβ he hx hx.1
    change ‖Jhat L θ * clusterInner L β X X * clusterInner L β X X -
      (flowG L β : ℂ) * clusterInner L β X (contactOperator L β X)‖ ≤ e * sz L β X * sz L β X at h
    rw [hxx, ← hqx, mul_assoc e, ← sq, hs] at h
    have hg' := Complex.ofReal_ne_zero.mpr hG.ne'
    have hid : Jhat L θ * (phi L β θ : ℂ) * phi L β θ - flowG L β * (q * phi L β θ) =
        -((flowG L β * phi L β θ : ℝ) : ℂ) *
          (q - Jhat L θ * (phi L β θ / flowG L β : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [hid, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_pos hG hp).le] at h
    rw [le_div_iff₀ hG]
    apply le_of_mul_le_mul_right _ hp
    convert h using 1
    ring
  · refine (cs hβ hn.1 (mem_contact hL hβ hn.1)).trans
      ((mul_le_mul_of_nonneg_left (perp hL hβ he hn ho) (nonneg _ _ _)).trans_eq ?_)
    rw [show A.toReal = sz L β N ^ 2 from (sz_sq L β N).symm]
    ring
  · intro hg
    have h := project hL hβ he hx hn.1 ho heq
    rw [norm_one, one_mul] at h
    have hb : e / flowG L β ≤ 2 * e := (div_le_iff₀ hG).mpr (by nlinarith)
    change (volumeBiased L β (fun K => ‖N K‖ₑ ^ 2)).toReal ≤ _
    rw [← sz_sq]
    refine (pow_le_pow_left₀ (nonneg _ _ _) h 2).trans ?_
    rw [mul_pow, hs]
    exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans
      ((pow_le_pow_left₀ (div_nonneg he hG.le) hb 2).trans_eq (by ring))

private theorem contact_congr (heq : ∀ A : Finset Site, A.Nonempty → f A = g A) :
    contactOperator L β f = contactOperator L β g := by
  unfold contactOperator
  congr 1
  funext A
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => tsum_congr fun B => ?_)
  obtain ⟨x, _, hx⟩ := B.property
  have hne : B.val.Nonempty := hx.symm ▸ ⟨x, mem_cluster_self _ x⟩
  by_cases h : B.val.Finite
  · have := heq h.toFinset (h.toFinset_nonempty.mpr hne)
    rw [h.coe_toFinset] at this
    rw [this]
  · simp [Set.Infinite.encard_eq h]

include hL hβ in
private theorem vol_bound (he : 0 ≤ e)
    (hx : Controlled L β 0 (chiReal L β * e) (fourierMark 0))
    (hv : Controlled L β 0 (chiReal L β * e) V) :
    eta2 L β < ⊤ ∧
    eSize L β (contactOperator L β (fun B => (finLift (R := ℝ) (centredD2 L β) B : ℂ))) ≤
      ENNReal.ofReal (e / flowG L β * Real.sqrt (eta2 L β).toReal) ∧
    (1 / 2 ≤ flowG L β → 1 / 2 ≤ flowV L β → (eta2 L β).toReal ≤ 48 * e ^ 2) := by
  let X := fourierMark 0
  let c := (zetaReal L β : ℂ)⁻¹
  let m := (volumeBiasedReal L β (finLift (attachRate L β 2)) : ℂ)
  -- Center along the zero mark so the representative stays in the controlled space.
  let Y := c • contactOperator L β V + (-m) • X
  have hz := Auxiliary214.zetaReal_pos' hβ
  have hy : Controlled L β 0 (chiReal L β * e) Y :=
    Controlled.add hL hβ (Controlled.mul hβ c (Controlled.contact hL hβ hx hv))
      (Controlled.mul hβ (-m) hx)
  have hd (A : Finset Site) : (c • contactOperator L β V) A = (attachRate L β 2 A : ℂ) := by
    rw [Pi.smul_apply, smul_eq_mul, contact_vol hL hβ,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz.ne')]
  have heq (A : Finset Site) (hA : A.Nonempty) :
      (finLift (R := ℝ) (centredD2 L β) A : ℂ) = Y A := by
    unfold Y
    rw [finLift_coe, centredD2, Complex.ofReal_sub, Pi.add_apply, hd, Pi.smul_apply,
      smul_eq_mul, show X A = 1 from zero_mark hA, mul_one, sub_eq_add_neg]
  have hη : eta2 L β = volumeBiased L β (fun A => ‖Y A‖ₑ ^ 2) := by
    refine Auxiliary257.volumeBiased_congr hβ fun A hA hn => ?_
    rw [← hA.coe_toFinset, ← heq _ (hA.toFinset_nonempty.mpr hn), finLift_coe, finLift_coe,
      ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hxx : clusterInner L β X X = 1 := by
    rw [self hβ, sz_sq]
    have hi : volumeBiased L β (fun A => ‖X A‖ₑ ^ 2) = volumeBiased L β (fun _ => 1) := by
      refine Auxiliary257.volumeBiased_congr hβ fun A hA hn => ?_
      rw [← hA.coe_toFinset, show X _ = 1 from zero_mark (hA.toFinset_nonempty.mpr hn)]
      simp
    rw [hi, Auxiliary265.volumeBiased_one hβ, ENNReal.toReal_one, Complex.ofReal_one]
  have hmean : clusterInner L β X (c • contactOperator L β V) = m := by
    unfold m
    rw [clusterInner, ← volumeBiasedComplex_ofReal, volumeBiasedComplex, volumeBiasedComplex]
    congr 1
    refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hA => ?_)
    dsimp only
    have hn := hA.toFinset_nonempty.mpr ⟨0, mem_cluster_self ω 0⟩
    rw [← hA.coe_toFinset, show X _ = 1 from zero_mark hn, map_one, one_mul, hd, finLift_coe]
  have ho : clusterInner L β X Y = 0 := by
    unfold Y
    rw [inner_add hβ hx.1 (mem_mul hβ c (mem_contact hL hβ hv.1))
      (mem_mul hβ (-m) hx.1), hmean, inner_mul, hxx, mul_one, add_neg_cancel]
  refine ⟨hη.trans_lt hy.1.2, ?_, ?_⟩
  · rw [contact_congr (f := fun A => (finLift (R := ℝ) (centredD2 L β) A : ℂ)) (g := Y) heq,
      hη, ← sz_sq, Real.sqrt_sq (nonneg _ _ _)]
    exact (ENNReal.ofReal_toReal (size_fin (mem_contact hL hβ hy.1))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (perp hL hβ he hy ho))
  · intro hg hv'
    have hG := Auxiliary243.flowG_pos hL hβ
    have hb : e / flowG L β ≤ 2 * e := (div_le_iff₀ hG).mpr (by nlinarith)
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hvz := (le_div_iff₀ (sq_pos_of_pos hχ)).mp hv'
    have ht : ‖c‖ * chiReal L β ^ 2 ≤ 2 := by
      unfold c
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hz.le,
        inv_mul_le_iff₀ hz]
      linarith
    have hV : sz L β V ^ 2 ≤ 3 * chiReal L β ^ 4 := by
      rw [sz_sq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol_energy hβ)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [hη, ← sz_sq]
    have hp := project hL hβ he hv hy.1 ho (c := c) (d := -m) rfl
    refine (pow_le_pow_left₀ (nonneg _ _ _) hp 2).trans ?_
    rw [mul_pow, mul_pow]
    calc
      _ ≤ (‖c‖ ^ 2 * (2 * e) ^ 2) * (3 * chiReal L β ^ 4) := by
        gcongr
      _ = 12 * e ^ 2 * (‖c‖ * chiReal L β ^ 2) ^ 2 := by ring
      _ ≤ 12 * e ^ 2 * 2 ^ 2 := by gcongr
      _ = _ := by ring

end
end Auxiliary505

open Auxiliary505

theorem entry_deletion_spectrum_bounds_of_inputs
    (h_entry_deletion_operator_spectral_support : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let χ := chiReal L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
    let H := ⨆ z, K z
    let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
    let ρ := χ * (H + 2 * U).toReal
    let T := fun (f : Set Site → ℂ) A =>
      (flowG L β * χ : ℝ) * contactOperator L β f A
    let D := fun θ (f : Set Site → ℂ) A =>
      let X := fourierMark θ
      let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
      (χ : ℂ) * Jhat * X A * clusterInner L β X f - T f A
    let norm := fun f : Set Site → ℂ =>
      (ENNReal.ofReal χ * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let lift := fun (f : Set Site → ℂ) A => ((A.encard : ℝ≥0∞).toReal : ℂ) * f A
    let increment := fun (b : Site → ℝ≥0∞) (B C : Finset Site) =>
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let volSquare : Set Site → ℂ := fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)
    H + 2 * U < ⊤ ∧
    (∀ b : Site → ℝ≥0∞,
      let t := contractedPairKernel L β b
      let b' := J ⋆ᵣ₊ (fun z => susceptibility L β * t 0 * τ z +
        2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)
      let μ := fun z => τ z / susceptibility L β
      (∀ z, contractedPairKernel L β b' z / susceptibility L β =
        K z * t 0 + 2 * (K ⋆ᵣ₊ (fun w => μ w * t w)) z) ∧
      (⨆ z, contractedPairKernel L β b' z) ≤
        susceptibility L β * (H + 2 * U) * (⨆ z, t z)) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ, ∀ b : Site → ℝ≥0∞, (∀ z, b (-z) = b z) →
      (∀ B C : Finset Site, B ⊆ C → ‖lift f C - lift f B‖ₑ ≤ increment b B C) →
      ∀ m : ℕ, norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
        (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
    (∀ θ, ∀ f : Set Site → ℂ, ∀ b : Site → ℝ≥0∞,
      (f = fourierMark θ ∧ b = atom ∨ θ = 0 ∧ f = volSquare ∧ b = fun _ => 1) →
      (∀ m : ℕ,
        norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
          (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
      ∃ spectral : Measure ℝ, IsFiniteMeasure spectral ∧ spectral (Set.Icc (-ρ) ρ)ᶜ = 0 ∧
        ∀ m : ℕ, Integrable (fun x : ℝ => ((x ^ m : ℝ) : ℂ)) spectral ∧
          (χ : ℂ) * clusterInner L β f ((D θ)^[m] f) =
            ∫ x, ((x ^ m : ℝ) : ℂ) ∂spectral) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ,
      clusterInner L β (fourierMark θ) f = 0 → T f = -(D θ f))) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
      let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
      let G := flowG L β
      let err := (H + 2 * U).toReal
      let n₂ := finLift (centredD2 L β)
      H + 2 * U < ⊤ ∧ 0 < G ∧ eta2 L β < ⊤ ∧
      (volumeBiased L β fun A => ‖contactOperator L β (fun B => (n₂ B : ℂ)) A‖ₑ ^ 2) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal (err / G * Real.sqrt (eta2 L β).toReal) ∧
      ∀ θ : UnitAddTorus (Fin 6),
        let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let X := fourierMark θ
        let N := markResidual L β θ
        let A := markVariance L β θ
        0 < phi L β θ ∧ A < ⊤ ∧
        Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
        Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
        ‖markRayleigh L β θ - Jhat * (phi L β θ / G : ℝ)‖ ≤ err / G ∧
        ‖clusterInner L β N (contactOperator L β N)‖ ≤ err * A.toReal / G ∧
        (1 / 2 ≤ G → 1 / 2 ≤ flowV L β → A + eta2 L β ≤ ENNReal.ofReal (C * err ^ 2)) := by
  refine ⟨52, by norm_num, ?_⟩
  intro L hL β hβ J τ τ2 H U G err n₂
  obtain ⟨hfin, _, _, htest, _⟩ := h_entry_deletion_operator_spectral_support L hL β hβ
  have he : 0 ≤ err := ENNReal.toReal_nonneg
  have hr := mul_nonneg (Auxiliary214.chiReal_pos' hβ).le he
  have hx (θ : Freq) : Controlled L β θ (chiReal L β * err) (fourierMark θ) := by
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    exact of_test hβ hr (mem_mark hβ θ) (b := atom) (fun z => by by_cases hz : z = 0 <;> simp [atom, hz])
      (htest θ (fourierMark θ) atom (Or.inl ⟨rfl, rfl⟩)).1
  have hv : Controlled L β 0 (chiReal L β * err) V :=
    of_test hβ hr ⟨vol_cov, (vol_energy hβ).trans_lt ENNReal.ofReal_lt_top⟩
      (b := fun _ => 1) (fun _ => le_rfl)
      (htest 0 V (fun _ => 1) (Or.inr ⟨rfl, rfl, rfl⟩)).1
  obtain ⟨hη, hnorm, hηb⟩ := vol_bound hL hβ he (hx 0) hv
  refine ⟨hfin, Auxiliary243.flowG_pos hL hβ, hη, hnorm, ?_⟩
  intro θ Jhat X N A
  obtain ⟨hp, ha, hi, hi', hq, hn, hab⟩ := mark_bounds hL hβ he (hx θ)
  refine ⟨hp, ha, hi, hi', hq, hn, ?_⟩
  intro hg hv'
  have ht : A + eta2 L β ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha.ne, hη.ne⟩
  refine (ENNReal.ofReal_toReal ht).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [ENNReal.toReal_add ha.ne hη.ne]
  exact (add_le_add (hab hg) (hηb hg hv')).trans_eq (by ring)

end Z6
