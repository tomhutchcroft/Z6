module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Defs.EntryItems
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Polynomial attachment tests on the initial history -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary140

private abbrev S := Fin 6 → ℤ
private abbrev M := Set S → ℂ

section Hilbert

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def markE (L : ℕ) (β : ℝ≥0) (f : M) : ℝ≥0∞ :=
  eLpNorm (fun q => f q.1) 2 (rootedLaw L β)

private theorem mark_meas (F : Set S × S → ℂ) :
    AEStronglyMeasurable F (rootedLaw L β) :=
  (Auxiliary257.aemeasurable_rootedLaw L β F).aestronglyMeasurable

private theorem markE_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : M) :
    markE L β f = (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold markE
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) (mark_meas _)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖f A‖ₑ ^ 2)]

private theorem markE_sq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : M) :
    markE L β f ^ 2 = volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  rw [markE_eq hβ, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem markE_le_iff (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : M} {a : ℝ}
    (ha : 0 ≤ a) : markE L β f ≤ ENNReal.ofReal a ↔
      volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) ≤ ENNReal.ofReal (a ^ 2) := by
  rw [ENNReal.ofReal_pow ha, ← markE_sq hβ]
  constructor
  · exact fun h => pow_le_pow_left' h 2
  · intro h
    have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at hh
    exact hh

private theorem markE_add (f g : M) :
    markE L β (fun A => f A + g A) ≤ markE L β f + markE L β g :=
  eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem markE_mul (a : ℂ) (f : M) :
    markE L β (fun A => a * f A) = ‖a‖ₑ * markE L β f := by
  let F : Set S × S → ℂ := fun q => f q.1
  have he : (fun q : Set S × S => a * f q.1) = a • F := by
    funext q
    simp [F, smul_eq_mul]
  unfold markE
  rw [he]
  exact eLpNorm_const_smul a F 2 (rootedLaw L β)

private theorem mark_product (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : M) :
    volumeBiased L β (fun A => ‖f A‖ₑ * ‖g A‖ₑ) ≤ markE L β f * markE L β g := by
  have h := ENNReal.rpow_le_rpow (Auxiliary214.volumeBiased_cs hβ (fun A => ‖f A‖ₑ)
    (fun A => ‖g A‖ₑ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← markE_eq hβ f, ← markE_eq hβ g] at h
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h

private theorem enorm_pair (f g : M) (A : Set S) :
    ‖conj (f A) * g A‖ₑ = ‖f A‖ₑ * ‖g A‖ₑ := by
  rw [eNorm_mul, ← ofReal_norm (x := conj (f A)), Complex.norm_conj, ofReal_norm]

private theorem rooted_pair_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : M}
    (hf : markE L β f < ⊤) (hg : markE L β g < ⊤) :
    Integrable (fun q => conj (f q.1) * g q.1) (rootedLaw L β) := by
  refine ⟨mark_meas _, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simp_rw [enorm_pair]
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖f A‖ₑ * ‖g A‖ₑ)]
  exact (mark_product hβ f g).trans_lt (ENNReal.mul_lt_top hf hg)

private theorem weighted_pair_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : M}
    (hf : markE L β f < ⊤) (hg : markE L β g < ⊤) :
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * g (cluster ω 0))) (percolationMeasure L β) := by
  refine ⟨Auxiliary265.aestronglyMeasurable_comp_cluster hβ
    (fun A => ((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (f A) * g A)),
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (lintegral_mono (g := fun ω => ((cluster ω 0).encard : ℝ≥0∞) *
      (‖f (cluster ω 0)‖ₑ * ‖g (cluster ω 0)‖ₑ)) fun ω => ?_).trans_lt ?_
  · rw [eNorm_mul, enorm_pair, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  · rw [Auxiliary265.lintegral_eq_nsq_mul hβ (fun A => ‖f A‖ₑ * ‖g A‖ₑ)]
    exact ENNReal.mul_lt_top ((mark_product hβ f g).trans_lt (ENNReal.mul_lt_top hf hg))
      (susceptibility_lt_top hβ)

private theorem inner_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g h : M}
    (hf : markE L β f < ⊤) (hg : markE L β g < ⊤) (hh : markE L β h < ⊤) :
    clusterInner L β f (fun A => g A + h A) =
      clusterInner L β f g + clusterInner L β f h := by
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (weighted_pair_integrable hβ hf hg)
    (weighted_pair_integrable hβ hf hh)]
  congr 2
  funext ω
  ring

private theorem inner_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : M} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : markE L β f ≤ ENNReal.ofReal a)
    (hg : markE L β g ≤ ENNReal.ofReal b) :
    ‖clusterInner L β f g‖ ≤ a * b := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb)).mp
  rw [ENNReal.ofReal_mul ha]
  refine (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ (fun A => conj (f A) * g A)).trans ?_
  simp only [ofReal_norm, enorm_pair]
  exact (mark_product hβ f g).trans (mul_le_mul' hf hg)

private theorem inner_self (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : M) :
    clusterInner L β f f = ((markE L β f).toReal ^ 2 : ℝ) := by
  rw [← ENNReal.toReal_pow, markE_sq hβ]
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ A
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem normalize_moment (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : volumeMoment L β (k + 1) ≤ ENNReal.ofReal
      (D * chiReal L β * zetaReal L β ^ k)) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal D := by
  have hζ := Auxiliary214.zetaReal_pos' hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  let Z := ENNReal.ofReal (zetaReal L β) ^ k
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ k ∂percolationMeasure L β) =
      volumeMoment L β (k + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ k), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  have h' : volumeMoment L β (k + 1) ≤ ENNReal.ofReal D * susceptibility L β * Z := by
    convert h using 1
    dsimp only [Z]
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hζ.le,
      ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (mul_nonneg hD hχ.le)]
  rw [volumeBiased, hint]
  refine (ENNReal.div_le_div_right (ENNReal.div_le_div_right h' Z) _).trans_eq ?_
  rw [ENNReal.mul_div_cancel_right hZ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.mul_div_cancel_right (Auxiliary265.susceptibility_ne_zero' _ _) (susceptibility_lt_top hβ).ne]

private theorem fourth_moment (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) {f : M} {U : ℝ} (hU : 0 ≤ U)
    (hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (4 * m)) ≤
      ENNReal.ofReal U)
    (hf : ∀ A : Finset S, A.Nonempty → ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m) :
    volumeBiased L β (fun A => ‖f A‖ₑ ^ 4) ≤ ENNReal.ofReal (16 * (1 + U)) := by
  have hp : volumeBiased L β (fun A => ‖f A‖ₑ ^ 4) ≤
      volumeBiased L β (fun A => 16 * (1 + ENNReal.ofReal (normalizedVolume L β A) ^ (4 * m))) := by
    unfold volumeBiased
    apply ENNReal.div_le_div_right
    apply lintegral_mono_ae
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hω
    obtain ⟨A, hA⟩ := hω.exists_finset_coe
    have ha : A.Nonempty := ⟨0, by rw [← Finset.mem_coe, hA]; exact mem_cluster_self ω 0⟩
    rw [← hA]
    apply mul_le_mul_right
    let x := normalizedVolume L β (A : Set S) ^ m
    have hx : 0 ≤ x := pow_nonneg (Auxiliary214.normalizedVolume_nonneg hβ _) _
    have h4 : ‖f (A : Set S)‖ ^ 4 ≤ 16 * (1 + x ^ 4) := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf A ha) 4).trans
      rcases le_total x 1 with h | h
      · exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x) (show 1 + x ≤ 2 by linarith) 4).trans
          (by nlinarith [pow_nonneg hx 4])
      · calc
          (1 + x) ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ 16 * (1 + x ^ 4) := by rw [mul_pow]; norm_num
    have hz : 0 ≤ normalizedVolume L β (A : Set S) := Auxiliary214.normalizedVolume_nonneg hβ _
    have h4' := ENNReal.ofReal_le_ofReal h4
    rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by norm_num) (pow_nonneg hx 4), ENNReal.ofReal_one,
      show x ^ 4 = normalizedVolume L β (A : Set S) ^ (4 * m) by
        rw [Nat.mul_comm, pow_mul],
      ENNReal.ofReal_pow hz, ENNReal.ofReal_ofNat] at h4'
  refine hp.trans ?_
  rw [volumeBiased_const_mul hβ, Auxiliary265.volumeBiased_add' hβ, Auxiliary265.volumeBiased_one hβ,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) hU, ENNReal.ofReal_one]
  norm_num only [ENNReal.ofReal_ofNat]
  gcongr

private theorem second_moment_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : M} {U : ℝ}
    (hU : 0 ≤ U) (hf : volumeBiased L β (fun A => ‖f A‖ₑ ^ 4) ≤ ENNReal.ofReal U) :
    markE L β f ≤ ENNReal.ofReal (1 + U) := by
  apply (markE_le_iff hβ (by positivity)).2
  calc
    _ ≤ volumeBiased L β (fun A => 1 + ‖f A‖ₑ ^ 4) := by
      refine Auxiliary265.volumeBiased_mono' fun A => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) 4)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (‖f A‖ ^ 2 - 1)]
    _ ≤ ENNReal.ofReal (1 + U) := by
      rw [Auxiliary265.volumeBiased_add' hβ, Auxiliary265.volumeBiased_one hβ,
        ENNReal.ofReal_add zero_le_one hU, ENNReal.ofReal_one]
      gcongr
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

private noncomputable def truncate (r : ℝ) (g : M) : M := fun A =>
  if ‖g A‖ ≤ r⁻¹ then g A else 0

private noncomputable def exceed (r : ℝ) (g : M) : M := fun A =>
  if ‖g A‖ ≤ r⁻¹ then 0 else g A

private theorem truncate_split (r : ℝ) (g : M) :
    (fun A => truncate r g A + exceed r g A) = g := by
  funext A
  by_cases h : ‖g A‖ ≤ r⁻¹ <;> simp [truncate, exceed, h]

private theorem truncate_bound {r : ℝ} (hr : 0 < r) (g : M) (A : Set S) :
    ‖truncate r g A‖ ≤ r⁻¹ := by
  by_cases h : ‖g A‖ ≤ r⁻¹ <;> simp [truncate, h, inv_nonneg.mpr hr.le]

private theorem truncate_cov {θ : UnitAddTorus (Fin 6)} {g : M} (hg : IsCovariant θ g) (r : ℝ) :
    IsCovariant θ (truncate r g) ∧ IsCovariant θ (exceed r g) := by
  have hs (A : Set S) (hA : A.Finite) (z : S) :
      ‖g (z +ᵥ A)‖ = ‖g A‖ := by
    rw [hg A hA z, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul]
  constructor <;> intro A hA z <;> simp only [truncate, exceed, hs A hA z] <;>
    by_cases hr : ‖g A‖ ≤ r⁻¹ <;> simp [hr, hg A hA z]

private theorem truncate_l2 (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : M} (r : ℝ) :
    markE L β (truncate r g) ≤ markE L β g := by
  rw [markE_eq hβ, markE_eq hβ]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine Auxiliary265.volumeBiased_mono' fun A => ?_
  by_cases h : ‖g A‖ ≤ r⁻¹ <;> simp [truncate, h]

private theorem exceed_l2 (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : M} {r D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D)
    (h4 : volumeBiased L β (fun A => ‖g A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2)) :
    markE L β (exceed r g) ≤ ENNReal.ofReal (D * r) := by
  apply (markE_le_iff hβ (mul_nonneg hD hr.le)).2
  have hl : ∀ A, ‖exceed r g A‖ₑ ^ 2 ≤ ENNReal.ofReal (r ^ 2) * ‖g A‖ₑ ^ 4 := by
    intro A
    by_cases h : ‖g A‖ ≤ r⁻¹
    · simp [exceed, h]
    · have h1 : 1 ≤ r * ‖g A‖ := by
        rw [mul_comm, ← div_le_iff₀ hr, one_div]
        exact (lt_of_not_ge h).le
      simp only [exceed, h, ite_false, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg r)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖g A‖ ^ 2 = 1 ^ 2 * ‖g A‖ ^ 2 := by ring
        _ ≤ (r * ‖g A‖) ^ 2 * ‖g A‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h1 _) (sq_nonneg _)
        _ = _ := by ring
  refine (Auxiliary265.volumeBiased_mono' hl).trans ?_
  rw [volumeBiased_const_mul hβ, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  exact mul_le_mul_left h4 _

private theorem mass_lt_top (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : M}
    (hf : markE L β f < ⊤) :
    (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) < ⊤ := by
  rw [← markE_sq hβ]
  exact ENNReal.pow_lt_top hf

private theorem finite_bound {f : M} {a : ℝ} (hf : markE L β f ≤ ENNReal.ofReal a) :
    markE L β f < ⊤ := hf.trans_lt ENNReal.ofReal_lt_top

private theorem contact_l2 (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} {f : M} (hfc : IsCovariant θ f) {H a : ℝ}
    (hH : 0 ≤ H) (hG : (flowG L β)⁻¹ ≤ H) (ha : 0 ≤ a)
    (hf : markE L β f ≤ ENNReal.ofReal a) :
    markE L β (contactOperator L β f) ≤ ENNReal.ofReal (H * a) := by
  apply (markE_le_iff hβ (mul_nonneg hH ha)).2
  refine (contact_sq_le hL hβ f hfc (mass_lt_top hβ (finite_bound hf))).trans ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hH]
  exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hG) 2) ((markE_le_iff hβ ha).1 hf)

private theorem inner_contact_add (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} {f g h : M} {H a b : ℝ}
    (hH : 0 ≤ H) (hG : (flowG L β)⁻¹ ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgc : IsCovariant θ g) (hhc : IsCovariant θ h) (hf : markE L β f < ⊤)
    (hg : markE L β g ≤ ENNReal.ofReal a) (hh : markE L β h ≤ ENNReal.ofReal b) :
    clusterInner L β f (contactOperator L β (fun A => g A + h A)) =
      clusterInner L β f (contactOperator L β g) + clusterInner L β f (contactOperator L β h) := by
  rw [contact_add hL hβ g h hgc hhc (mass_lt_top hβ (finite_bound hg))
    (mass_lt_top hβ (finite_bound hh))]
  exact inner_add hβ hf (finite_bound (contact_l2 hL hβ hgc hH hG ha hg))
    (finite_bound (contact_l2 hL hβ hhc hH hG hb hh))

private theorem markE_fourier (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    markE L β (fourierMark θ) = ENNReal.ofReal (Real.sqrt (phi L β θ)) := by
  have hn : markE L β (fourierMark θ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply (markE_le_iff hβ zero_le_one).2
    simp only [one_pow, ENNReal.ofReal_one]
    refine (Auxiliary265.volumeBiased_mono' (fun A => ?_)).trans_eq (Auxiliary265.volumeBiased_one hβ)
    rw [← ofReal_norm]
    exact (pow_le_pow_left' (ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ A)) 2).trans_eq (one_pow _)
  have he := congrArg Complex.re ((inner_self hβ (fourierMark θ)).symm.trans
    (Auxiliary265.inner_fourierMark_self hβ θ))
  simp only [Complex.ofReal_re] at he
  have hr : (markE L β (fourierMark θ)).toReal = Real.sqrt (phi L β θ) := by
    rw [← he, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [← hr, ENNReal.ofReal_toReal (hn.trans_lt ENNReal.one_lt_top).ne]

end Hilbert
end Auxiliary140

open Auxiliary140
end Z6
end
