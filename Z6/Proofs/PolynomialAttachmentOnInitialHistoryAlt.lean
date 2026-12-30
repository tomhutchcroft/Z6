module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Defs.EntryItems
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAltAux

/-! # Polynomial attachment tests on the initial history -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2979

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

private theorem block_l2_orthogonal (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {w R a : ℝ} {f : M}
    (ho : clusterInner L β (normalizedMark L β θ) f = 0)
    (hfc : IsCovariant θ f) (ha : 0 < a)
    (hf : markE L β f ≤ ENNReal.ofReal a)
    (herr : F22.clusterOperatorNorm L β θ
      (fun h => markedBlock L β (fun _ _ _ _ => 1) h - w • markProjection L β θ h) ≤ ENNReal.ofReal R) :
    markE L β (markedBlock L β (fun _ _ _ _ => 1) f) ≤ ENNReal.ofReal (a * R) := by
  let f₁ : M := fun A => ((a⁻¹ : ℝ) : ℂ) * f A
  have h1 : markE L β f₁ ≤ 1 := by
    rw [show f₁ = (fun A => ((a⁻¹ : ℝ) : ℂ) * f A) from rfl, markE_mul]
    refine (mul_le_mul_right hf _).trans_eq ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  let v : clusterHilbert L β θ := ⟨f₁,
    cov_mul _ hfc, by simpa only [eNorm_eq_nnNorm] using mass_lt_top hβ (h1.trans_lt ENNReal.one_lt_top)⟩
  have hv : (volumeBiased L β (fun A => ‖v.1 A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [← markE_eq hβ]
    exact h1
  have hproj : markProjection L β θ f₁ = 0 := by
    funext A
    simp [markProjection, f₁, Auxiliary265.inner_const_mul_right, ho]
  have hB : markE L β (markedBlock L β (fun _ _ _ _ => 1) f₁) ≤ ENNReal.ofReal R := by
    refine le_trans ?_ herr
    unfold F22.clusterOperatorNorm
    refine le_iSup_of_le v (le_iSup_of_le hv ?_)
    rw [markE_eq hβ]
    simp only [show v.1 = f₁ from rfl, hproj, smul_zero, sub_zero, le_refl]
  have hunscale : markedBlock L β (fun _ _ _ _ => 1) f =
      fun A => (a : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f₁ A := by
    have hs : (fun A => (a : ℂ) * f₁ A) = f := by
      funext A
      dsimp only [f₁]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
    rw [← Auxiliary265.markedBlock_const_mul, hs]
  rw [hunscale, markE_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha.le,
    ENNReal.ofReal_mul ha.le]
  exact mul_le_mul_right hB _

private theorem contact_orthogonal (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {f : M} (hfc : IsCovariant θ f)
    {H D q r c w : ℝ} (hH : 1 ≤ H) (hG : (flowG L β)⁻¹ ≤ H) (hD : 1 ≤ D)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1)
    (hf : markE L β f ≤ ENNReal.ofReal (2 * D))
    (ho : clusterInner L β (normalizedMark L β θ) f = 0)
    (herr : F22.clusterOperatorNorm L β θ
      (fun h => markedBlock L β (fun _ _ _ _ => 1) h - w • markProjection L β θ h) ≤
      ENNReal.ofReal (H * q ^ 2))
    (hboundary : ‖clusterInner L β f (contactOperator L β (contactOperator L β f) -
        markedBlock L β (fun _ _ _ _ => 1) f)‖ ≤
      (H * (q * r) ^ 2) * ((1 + D) / (c * r)) ^ 2) :
    markE L β (contactOperator L β f) ≤ ENNReal.ofReal (4 * H * (D + 1) * (q / c)) := by
  let T := contactOperator L β
  let B := markedBlock L β (fun _ _ _ _ => 1)
  have hH0 : 0 ≤ H := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hTf := contact_l2 hL hβ hfc hH0 hG (by positivity : 0 ≤ 2 * D) hf
  have hTfc := contact_covariant hL hβ f hfc (mass_lt_top hβ (finite_bound hf))
  have hTTf := contact_l2 hL hβ hTfc hH0 hG (by positivity : 0 ≤ H * (2 * D)) hTf
  have hBf : markE L β (B f) ≤ ENNReal.ofReal (2 * D * (H * q ^ 2)) :=
    block_l2_orthogonal hβ θ ho hfc (by positivity) hf herr
  have hqle : q ≤ q / c := (le_div_iff₀ hc).2 (mul_le_of_le_one_right hq.le hc1)
  have hNegB : markE L β (fun A => (-1 : ℂ) * B f A) < ⊤ := by
    rw [markE_mul]
    exact ENNReal.mul_lt_top (by simp) (finite_bound hBf)
  have hadd := inner_add hβ (finite_bound hf) (finite_bound hTTf) hNegB
  have hsplit : clusterInner L β f (T (T f) - B f) =
      clusterInner L β f (T (T f)) - clusterInner L β f (B f) := by
    calc
      _ = clusterInner L β f (fun A => T (T f) A + (-1 : ℂ) * B f A) := by
        congr 1
        funext A
        simp only [Pi.sub_apply, neg_one_mul, sub_eq_add_neg]
      _ = _ := by
        rw [hadd, Auxiliary265.inner_const_mul_right (-1) f (B f), neg_one_mul, sub_eq_add_neg]
  have hself := contact_symm hL hβ f (T f) hfc hTfc
    (mass_lt_top hβ (finite_bound hf)) (mass_lt_top hβ (finite_bound hTf))
  have hreal : (markE L β (T f)).toReal ^ 2 ≤
      (2 * D) * (2 * D * (H * q ^ 2)) + (H * (q * r) ^ 2) * ((1 + D) / (c * r)) ^ 2 := by
    have he : clusterInner L β (T f) (T f) = clusterInner L β f (B f) +
        clusterInner L β f (T (T f) - B f) := by rw [hsplit, ← hself]; ring
    have hb := inner_bound hβ (by positivity : 0 ≤ 2 * D) (by positivity) hf hBf
    calc
      _ = ‖clusterInner L β (T f) (T f)‖ := by
        rw [inner_self hβ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ _ := by
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add hb hboundary)
  have hcombine : (2 * D) * (2 * D * (H * q ^ 2)) + (H * (q * r) ^ 2) * ((1 + D) / (c * r)) ^ 2 ≤
      (4 * H * (D + 1) * (q / c)) ^ 2 := by
    let u := q / c
    have hu : 0 ≤ u := by positivity
    have hEq : (q * r) * ((1 + D) / (c * r)) = (1 + D) * u := by
      dsimp [u]
      field_simp
    have hpowq : q ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hq.le hqle _
    calc
      _ = H * ((2 * D) ^ 2 * q ^ 2 + ((q * r) * ((1 + D) / (c * r))) ^ 2) := by ring
      _ ≤ H * ((2 * D) ^ 2 * u ^ 2 + ((1 + D) * u) ^ 2) := by rw [hEq]; gcongr
      _ = (H * ((2 * D) ^ 2 + (1 + D) ^ 2)) * u ^ 2 := by ring
      _ ≤ (4 * H * (D + 1)) ^ 2 * u ^ 2 := by
        have hA : (2 * D) ^ 2 + (1 + D) ^ 2 ≤ (4 * (D + 1)) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (calc
          _ ≤ H * (4 * (D + 1)) ^ 2 := mul_le_mul_of_nonneg_left hA hH0
          _ ≤ H ^ 2 * (4 * (D + 1)) ^ 2 := by gcongr; nlinarith
          _ = _ := by ring) (sq_nonneg _)
      _ = _ := by ring
  apply (ENNReal.toReal_le_toReal (finite_bound hTf).ne ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp (hreal.trans hcombine)

private theorem endpoint_pairing (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {H D q r c w : ℝ} (hH : 1 ≤ H) (hG : (flowG L β)⁻¹ ≤ H)
    (hD : 1 ≤ D) (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ q) (hr1 : r ≤ 1)
    (hc : 0 < c) (hcφ : c ≤ phi L β θ) (hφ1 : phi L β θ ≤ 1)
    (hVar : markVariance L β θ ≤ ENNReal.ofReal (H * q ^ 2))
    (herr : F22.clusterOperatorNorm L β θ
      (fun h => markedBlock L β (fun _ _ _ _ => 1) h - w • markProjection L β θ h) ≤
      ENNReal.ofReal (H * q ^ 2))
    (hboundary : ∀ (h : M) (F : ℝ), IsCovariant θ h → 0 ≤ F →
      (∀ A : Finset S, A.Nonempty → ‖h A‖ ≤ F) →
      ‖clusterInner L β h (contactOperator L β (contactOperator L β h) -
        markedBlock L β (fun _ _ _ _ => 1) h)‖ ≤ H * (q * r) ^ 2 * F ^ 2)
    (hσ : ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re : ℂ) =
      clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)))
    (f g : M) (hgC : IsCovariant θ g)
    (hf : markE L β f ≤ ENNReal.ofReal D) (hg : markE L β g ≤ ENNReal.ofReal D)
    (hg4 : volumeBiased L β (fun A => ‖g A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2)) :
    let X := fourierMark θ
    let T := contactOperator L β
    let I := clusterInner L β
    Integrable (fun p => conj (f p.1) * T g p.1) (rootedLaw L β) ∧
    Integrable (fun p => conj (f p.1) * X p.1) (rootedLaw L β) ∧
    Integrable (fun p => conj (X p.1) * g p.1) (rootedLaw L β) ∧
    ‖I f (T g) - (F22.scalarAttachmentRatio L β θ : ℂ) * I f X * I X g‖ ≤
      10 * H * (D + 1) ^ 2 / c * q := by
  intro X T I
  let φ := phi L β θ
  let s := Real.sqrt φ
  let R := markRayleigh L β θ
  let N := markResidual L β θ
  let a := F22.scalarAttachmentRatio L β θ
  let g₁ := truncate r g
  let g₂ := exceed r g
  let α := I X g₁ / (φ : ℂ)
  let g₀ : M := fun A => g₁ A + (-α) * X A
  let F := (1 + D) / (c * r)
  have hH0 : 0 ≤ H := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hφ : 0 < φ := hc.trans_le hcφ
  have hs : 0 < s := Real.sqrt_pos.2 hφ
  have hss : s ^ 2 = φ := Real.sq_sqrt hφ.le
  have hs1 : s ≤ 1 := (Real.sqrt_le_sqrt hφ1).trans_eq Real.sqrt_one
  have hc1 : c ≤ 1 := hcφ.trans hφ1
  have hcs : c ≤ s := hcφ.trans (by change φ ≤ s; rw [← hss]; nlinarith)
  have hcrs : c * r ≤ s := (mul_le_of_le_one_right hc.le hr1).trans hcs
  have hxC : IsCovariant θ X := Auxiliary265.isCovariant_fourierMark θ
  have hx : markE L β X ≤ ENNReal.ofReal s := (markE_fourier hβ θ).le
  have hTX := contact_l2 hL hβ hxC hH0 hG hs.le hx
  have htG := contact_l2 hL hβ hgC hH0 hG hD0 hg
  refine ⟨rooted_pair_integrable hβ (finite_bound hf) (finite_bound htG),
    rooted_pair_integrable hβ (finite_bound hf) (finite_bound hx),
    rooted_pair_integrable hβ (finite_bound hx) (finite_bound hg), ?_⟩
  have hg₁ : markE L β g₁ ≤ ENNReal.ofReal D := (truncate_l2 hβ r).trans hg
  have hg₂ : markE L β g₂ ≤ ENNReal.ofReal (D * r) := exceed_l2 hβ hr hD0 hg4
  obtain ⟨hg₁C, hg₂C⟩ := truncate_cov hgC r
  have hα : ‖α‖ ≤ D / s := by
    dsimp only [α, I]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    calc
      _ ≤ (s * D) / φ := div_le_div_of_nonneg_right (inner_bound hβ hs.le hD0 hx hg₁) hφ.le
      _ = _ := by rw [← hss]; field_simp
  have hαc : ‖α‖ ≤ D / c := hα.trans (div_le_div_of_nonneg_left hD0 hc hcs)
  have hαX (ε : ℂ) (hε : ‖ε‖ ≤ D / s) :
      markE L β (fun A => ε * X A) ≤ ENNReal.ofReal D := by
    rw [markE_mul, ← ofReal_norm]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hε) hx).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hs.ne'])
  have hnα := hαX (-α) (by simpa only [norm_neg] using hα)
  have hα' := hαX α hα
  have hg₀ : markE L β g₀ ≤ ENNReal.ofReal (2 * D) := by
    refine ((markE_add g₁ (fun A => (-α) * X A)).trans (add_le_add hg₁ hnα)).trans_eq ?_
    rw [← ENNReal.ofReal_add hD0 hD0, two_mul]
  have hg₀C : IsCovariant θ g₀ := cov_add hg₁C (cov_mul (-α) hxC)
  have hoX : I X g₀ = 0 := by
    have he := inner_add hβ (finite_bound hx) (finite_bound hg₁) (finite_bound hnα)
    change I X g₀ = I X g₁ + I X (fun A => (-α) * X A) at he
    rw [he]
    dsimp only [I, X]
    rw [Auxiliary265.inner_const_mul_right, Auxiliary265.inner_fourierMark_self hβ θ]
    dsimp only [α]
    have hp : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
    rw [neg_mul, div_mul_cancel₀ _ hp, add_neg_cancel]
  have ho : I (normalizedMark L β θ) g₀ = 0 := by
    dsimp only [I]
    rw [Auxiliary265.normalizedMark_eq, Auxiliary265.inner_const_mul_left,
      show clusterInner L β (fourierMark θ) g₀ = 0 from hoX, mul_zero]
  have hF : 0 ≤ F := by positivity
  have hg₀Sup (A : Finset S) (_ : A.Nonempty) : ‖g₀ A‖ ≤ F := by
    have hsum : ‖g₀ A‖ ≤ r⁻¹ + D / s := (norm_add_le _ _).trans (add_le_add
      (truncate_bound hr g A) (by
        rw [norm_mul, norm_neg]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ A)).trans hα))
    refine hsum.trans ?_
    calc
      _ ≤ 1 / (c * r) + D / (c * r) := by
        rw [← one_div]
        exact add_le_add (div_le_div_of_nonneg_left zero_le_one (mul_pos hc hr)
          (mul_le_of_le_one_left hr.le hc1)) (div_le_div_of_nonneg_left hD0 (mul_pos hc hr) hcrs)
      _ = F := (add_div _ _ _).symm
  have ht₀ := contact_orthogonal hL hβ θ hg₀C hH hG hD hq hr hc hc1 hg₀ ho herr
    (hboundary g₀ F hg₀C hF hg₀Sup)
  have ht₂ := contact_l2 hL hβ hg₂C hH0 hG (mul_nonneg hD0 hr.le) hg₂
  have hn : markE L β N ≤ ENNReal.ofReal (H * q) := (markE_le_iff hβ (by positivity)).2
    (hVar.trans (ENNReal.ofReal_le_ofReal (by rw [mul_pow]; gcongr; nlinarith)))
  have hR : ‖R‖ ≤ H := by
    change ‖I X (T X) / (φ : ℂ)‖ ≤ H
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    apply (div_le_iff₀ hφ).2
    exact (inner_bound hβ hs.le (by positivity : 0 ≤ H * s) hx hTX).trans_eq
      (by rw [← hss]; ring)
  have haR : (a : ℂ) = R / (φ : ℂ) := by
    unfold a F22.scalarAttachmentRatio
    rw [Complex.ofReal_div, Complex.ofReal_pow, hσ, show R = I X (T X) / (φ : ℂ) from rfl,
      div_div, pow_two]
  have hparts : (fun A => g₀ A + α * X A) = g₁ := by
    funext A
    dsimp only [g₀]
    ring
  have hsplit := inner_contact_add hL hβ hH0 hG hD0 (mul_nonneg hD0 hr.le)
    hg₁C hg₂C (finite_bound hf) hg₁ hg₂
  have hsplit₀ := inner_contact_add hL hβ hH0 hG (by positivity : 0 ≤ 2 * D) hD0
    hg₀C (cov_mul α hxC) (finite_bound hf) hg₀ hα'
  have hsXg := inner_add hβ (finite_bound hx) (finite_bound hg₁) (finite_bound hg₂)
  have hRX : markE L β (fun A => R * X A) < ⊤ := by
    rw [markE_mul]
    exact ENNReal.mul_lt_top (by simp) (finite_bound hx)
  have hsplitN := inner_add hβ (finite_bound hf) (finite_bound hn) hRX
  have htXeq : (fun A => N A + R * X A) = T X := by
    funext A
    exact sub_add_cancel (T X A) (R * X A)
  rw [truncate_split r g] at hsplit hsXg
  rw [hparts, contact_mul, Auxiliary265.inner_const_mul_right] at hsplit₀
  rw [htXeq, Auxiliary265.inner_const_mul_right] at hsplitN
  have herror : I f (T g) - (a : ℂ) * I f X * I X g =
      I f (T g₀) + I f (T g₂) + α * I f N - (a : ℂ) * I f X * I X g₂ := by
    change I f (T g) = I f (T g₁) + I f (T g₂) at hsplit
    change I X g = I X g₁ + I X g₂ at hsXg
    change I f (T g₁) = I f (T g₀) + α * I f (T X) at hsplit₀
    change I f (T X) = I f N + R * I f X at hsplitN
    rw [hsplit, hsplit₀, hsplitN, hsXg, haR]
    dsimp only [α]
    ring
  have hNerror : ‖α * I f N‖ ≤ H * D ^ 2 * (q / c) := by
    rw [norm_mul]
    exact (mul_le_mul hαc (inner_bound hβ hD0 (by positivity : 0 ≤ H * q) hf hn)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htail_rank : ‖(a : ℂ) * I f X * I X g₂‖ ≤ H * D ^ 2 * r := by
    rw [norm_mul, norm_mul, haR, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    have h₁ := inner_bound hβ hD0 hs.le hf hx
    have h₂ := inner_bound hβ hs.le (mul_nonneg hD0 hr.le) hx hg₂
    calc
      _ ≤ H / φ * (D * s) * (s * (D * r)) := by gcongr
      _ = H * D ^ 2 * r := by rw [← hss]; field_simp
  have hfirst := inner_bound hβ hD0 (by positivity : 0 ≤ 4 * H * (D + 1) * (q / c)) hf ht₀
  have hsecond := inner_bound hβ hD0 (by positivity : 0 ≤ H * (D * r)) hf ht₂
  change ‖I f (T g) - (a : ℂ) * I f X * I X g‖ ≤ _
  rw [herror]
  calc
    _ ≤ ‖I f (T g₀)‖ + ‖I f (T g₂)‖ + ‖α * I f N‖ + ‖(a : ℂ) * I f X * I X g₂‖ :=
      (norm_sub_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ D * (4 * H * (D + 1) * (q / c)) + D * (H * (D * r)) + H * D ^ 2 * (q / c) +
        H * D ^ 2 * r := by
      dsimp only [I, T]
      exact add_le_add (add_le_add (add_le_add hfirst hsecond) hNerror) htail_rank
    _ ≤ _ := by
      have hru : r ≤ q / c := hrq.trans ((le_div_iff₀ hc).2 (mul_le_of_le_one_right hq.le hc1))
      calc
        _ ≤ D * (4 * H * (D + 1) * (q / c)) + D * (H * (D * (q / c))) +
            H * D ^ 2 * (q / c) + H * D ^ 2 * (q / c) := by gcongr
        _ = (H * (4 * D * (D + 1) + 3 * D ^ 2)) * (q / c) := by ring
        _ ≤ (10 * H * (D + 1) ^ 2) * (q / c) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hpoly : 4 * D * (D + 1) + 3 * D ^ 2 ≤ 10 * (D + 1) ^ 2 := by nlinarith
          exact (mul_le_mul_of_nonneg_left hpoly hH0).trans_eq (by ring)
        _ = _ := by ring

end Hilbert
end Auxiliary2979

open Auxiliary2979
theorem polynomial_attachment_on_initial_history_of_inputs
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
      (_hfCov : IsCovariant θ f) (_hgCov : IsCovariant θ g)
      (_hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
      (_hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let delta := contactOperator L β (contactOperator L β g) - B g
      (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
        markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
      Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
      ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (m : ℕ) (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ) :
  ∃ N : ℕ, ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ j ∈ Set.Ioo 0 j₀, ∀ L : ℕ, 1 ≤ L → ∀ β₀ β : ℝ≥0,
    β₀ ≤ β → (β : ℝ≥0∞) < criticalIntensity L →
    flowTime L β - flowTime L β₀ = K * Real.log (1 / j) →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ b ∈ Set.Icc β₀ β,
      j / H ≤ flowLambda L b ∧ flowLambda L b ≤ H * j ∧
      H⁻¹ ≤ flowG L b ∧ flowG L b ≤ H ∧ H⁻¹ ≤ flowV L b ∧ flowV L b ≤ H ∧
      |gRate L b| + |vRate L b| + |uRate L b| ≤ H * j ∧
      |timeDeriv L (flowLambda L) b| ≤ H * j ^ 2 ∧
      eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        volumeMoment L b n ≤ ENNReal.ofReal (Mv n * chiReal L b * zetaReal L b ^ (n - 1)) ∧
        twoPointMoment L b (2 * n) + sigmaMoment L b (2 * n) ≤ Ms n * corrLength L b ^ (2 * n)) ∧
      boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
      (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H ∧
      (∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        err b k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
        op b k (B b) ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, op b k (B b) ≤ 33 / 32) ∧
      (∫⁻ k, hsB b k ∂nuMeasure L b) ≤ ENNReal.ofReal (H / flowG L b ^ 4)) →
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
    torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let X := fourierMark θ
    let inner := clusterInner L β
    let cov := IsCovariant θ
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g →
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
    Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
    ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * j ^ (1 / 600 : ℝ) := by
  let U := max 0 (Mv (4 * m + 1))
  let D := 1 + 16 * (1 + U)
  have hU : 0 ≤ U := le_max_left _ _
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  refine ⟨4 * m + 1, 1, le_rfl, 10 * H * (D + 1) ^ 2, by positivity,
    1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro j hj L hL β₀ β hβ₀ hβ _ _ _ op B ψ err hsB hist θ c hc hcφ hfreq ω a X inner cov
  obtain ⟨_, _, hGlow, _, _, _, _, _, hVar, hMom, hBd, _, hErr, _, _, _⟩ :=
    hist β ⟨hβ₀, le_rfl⟩
  let q := j ^ (1 / 600 : ℝ)
  let r := j ^ (1 / 100 : ℝ)
  have hj1 : j ≤ 1 := hj.2.le.trans (by norm_num)
  have hq : 0 < q := Real.rpow_pos_of_pos hj.1 _
  have hr : 0 < r := Real.rpow_pos_of_pos hj.1 _
  have hrq : r ≤ q := Real.rpow_le_rpow_of_exponent_ge hj.1 hj1 (by norm_num)
  have hr1 : r ≤ 1 := Real.rpow_le_one hj.1.le hj1 (by norm_num)
  have hqpow : q ^ 2 = j ^ ((1 / 600 : ℝ) * 2) := by
    simpa only [q, Real.rpow_two] using (Real.rpow_mul hj.1.le (1 / 600) 2).symm
  have hbdpow : j ^ (3 / 5 : ℝ) ≤ (q * r) ^ 2 := by
    dsimp only [q, r]
    rw [← Real.rpow_add hj.1, ← Real.rpow_mul_natCast hj.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge hj.1 hj1 (by norm_num)
  have hG : (flowG L β)⁻¹ ≤ H := by
    have hpos : 0 < flowG L β := (inv_pos.mpr hH0).trans_le hGlow
    simpa only [inv_inv] using (inv_le_inv₀ hpos (inv_pos.mpr hH0)).2 hGlow
  have hvar : markVariance L β θ ≤ ENNReal.ofReal (H * q ^ 2) := by
    have hv := (le_iSup (markVariance L β) θ).trans
      ((le_add_of_nonneg_left (bot_le : 0 ≤ eta1 L β + eta2 L β)).trans hVar)
    refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      H * j = H * j ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ H * q ^ 2 := by
        rw [hqpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hj.1 hj1 (by norm_num)) hH0.le
  have herror : F22.clusterOperatorNorm L β θ
      (fun f => B β f - (ψ β θ ^ 2) • markProjection L β θ f) ≤ ENNReal.ofReal (H * q ^ 2) := by
    refine (hErr θ hfreq).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hqpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj.1 hj1 (by norm_num)) hH0.le
  have hbdy (f : M) (F : ℝ) (hfC : IsCovariant θ f) (hF : 0 ≤ F)
      (hf : ∀ A : Finset S, A.Nonempty → ‖f A‖ ≤ F) :
      ‖clusterInner L β f (contactOperator L β (contactOperator L β f) - B β f)‖ ≤
        H * (q * r) ^ 2 * F ^ 2 := by
    let Fnn : ℝ≥0 := ⟨F, hF⟩
    have hpair := (h_bounded_marks_boundary_pairing L hL β hβ θ f f Fnn Fnn hfC hfC hf hf).2.2.2
    refine hpair.trans ?_
    change (boundaryMass L β).toReal * F * F ≤ _
    rw [mul_assoc, ← pow_two]
    have hbReal := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hH0.le (Real.rpow_nonneg hj.1.le _)) hBd
    exact mul_le_mul_of_nonneg_right
      (hbReal.trans (mul_le_mul_of_nonneg_left hbdpow hH0.le)) (sq_nonneg F)
  have hZ := normalize_moment hβ (4 * m) U hU (by
    refine ((hMom (4 * m + 1) (by omega) le_rfl).1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Auxiliary214.chiReal_pos' hβ).le)
      (pow_nonneg (Auxiliary214.zetaReal_pos' hβ).le _))
  obtain ⟨hσs, hσ⟩ := sigma_pairing hL hβ θ
  have hφ1 := (phi_bounds_of_inputs (fun _ _ hb k => fourier_mark_norm hb k) hL hβ θ).2.1
  refine ⟨hσs, ?_⟩
  intro f g hfC hgC hfg
  have hf4 := fourth_moment hβ m hU hZ (fun A hA => (le_max_left _ _).trans (hfg A hA))
  have hg4 := fourth_moment hβ m hU hZ (fun A hA => (le_max_right _ _).trans (hfg A hA))
  have hg4' := hg4.trans (ENNReal.ofReal_le_ofReal (show 16 * (1 + U) ≤ D ^ 2 by dsimp [D]; nlinarith))
  have ha : a β = F22.scalarAttachmentRatio L β θ := by simp [a, ω, F22.scalarAttachmentRatio]
  rw [ha]
  exact endpoint_pairing hL hβ θ hH hG hD hq hr hrq hr1 hc hcφ hφ1 hvar herror hbdy hσ f g hgC
    (second_moment_le hβ (by positivity) hf4) (second_moment_le hβ (by positivity) hg4) hg4'

end Z6
end
