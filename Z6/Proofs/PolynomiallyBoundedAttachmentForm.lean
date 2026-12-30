module
public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.CommonBoundarySmallRateOverlap
import all Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import Z6.Assembly.AttachmentNormalization
import all Z6.Proofs.EntryDeletionSpectrumBounds
import all Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Assembly.ChiBijection
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Assembly.GhostHittingScoreDerivativeBound

/-!
# Polynomially bounded attachment tests

Truncate in mark norm using fixed moments, then apply the bounded-mark components with the
standing entry profiles.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2974
namespace PolynomiallyBoundedAttachmentForm

open Auxiliary140
private abbrev Test := Set (Fin 6 → ℤ) → ℂ
variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
private noncomputable def remainder (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (a : ℂ) (f g : Test) : ℂ :=
  clusterInner L β f (contactOperator L β g) -
    a * clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g

private theorem schur (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) {a : ℂ}
    (ha : a = clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) /
      (phi L β θ : ℂ) ^ 2)
    {u v H : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hH : 0 ≤ H) (hG : (flowG L β)⁻¹ ≤ H)
    {f g : Test} (hgc : IsCovariant θ g)
    (hf : markE L β f ≤ ENNReal.ofReal u) (hg : markE L β g ≤ ENNReal.ofReal v) :
    ‖remainder L β θ a f g‖ ≤ 2 * H * u * v := by
  let s := Real.sqrt (phi L β θ)
  have hs : 0 < s := Real.sqrt_pos.mpr hφ
  have hsq : s ^ 2 = phi L β θ := Real.sq_sqrt hφ.le
  have hx : markE L β (fourierMark θ) ≤ ENNReal.ofReal s := (markE_fourier hβ θ).le
  have htx := contact_l2 hL hβ (Auxiliary265.isCovariant_fourierMark θ) hH hG hs.le hx
  have htg := contact_l2 hL hβ hgc hH hG hv hg
  have h₁ := inner_bound hβ hu (mul_nonneg hH hv) hf htg
  have h₂ : ‖a * clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ ≤
      H * u * v := by
    rw [norm_mul, norm_mul, ha, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    calc
      _ ≤ s * (H * s) / phi L β θ ^ 2 * (u * s) * (s * v) := by
        gcongr
        · exact inner_bound hβ hs.le (mul_nonneg hH hs.le) hx htx
        · exact inner_bound hβ hu hs.le hf hx
        · exact inner_bound hβ hs.le hv hx hg
      _ = H * u * v := by rw [← hsq]; field_simp
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem inner_add_fst (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g v : Test} (hf : markE L β f < ⊤) (hg : markE L β g < ⊤) (hv : markE L β v < ⊤) :
    clusterInner L β (fun A => f A + g A) v = clusterInner L β f v + clusterInner L β g v := by
  rw [← inner_conj, inner_add hβ hv hf hg, map_add, inner_conj, inner_conj]

private theorem tail_at (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) {a : ℂ}
    (ha : a = clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) /
      (phi L β θ : ℂ) ^ 2)
    {D r s H : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (hH : 0 ≤ H) (hG : (flowG L β)⁻¹ ≤ H)
    {f g : Test} (hgc : IsCovariant θ g)
    (hf : markE L β f ≤ ENNReal.ofReal D) (hg : markE L β g ≤ ENNReal.ofReal D)
    (hf₂ : markE L β (exceed r f) ≤ ENNReal.ofReal (D * s))
    (hg₂ : markE L β (exceed r g) ≤ ENNReal.ofReal (D * s)) :
    ‖remainder L β θ a f g‖ ≤ ‖remainder L β θ a (truncate r f) (truncate r g)‖ +
      4 * D ^ 2 * (H * s) := by
  have hf₁ := (truncate_l2 hβ r).trans hf
  have hg₁ := (truncate_l2 hβ r).trans hg
  obtain ⟨hgc₁, hgc₂⟩ := truncate_cov hgc r
  have hdr := mul_nonneg hD hs.le
  have hx := finite_bound (markE_fourier hβ θ).le
  have ht := finite_bound (contact_l2 hL hβ hgc hH hG hD hg)
  have e₁ := inner_add_fst hβ (finite_bound hf₁) (finite_bound hf₂) ht
  have e₂ := inner_add_fst hβ (finite_bound hf₁) (finite_bound hf₂) hx
  have e₃ := inner_contact_add hL hβ hH hG hD hdr hgc₁ hgc₂ (finite_bound hf₁) hg₁ hg₂
  have e₄ := inner_add hβ hx (finite_bound hg₁) (finite_bound hg₂)
  rw [truncate_split] at e₁ e₂ e₃ e₄
  have eq : remainder L β θ a f g =
      remainder L β θ a (truncate r f) (truncate r g) +
        (remainder L β θ a (exceed r f) g + remainder L β θ a (truncate r f) (exceed r g)) := by
    unfold remainder
    rw [e₁, e₂, e₃, e₄]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
  exact (add_le_add (schur hL hβ hφ ha hdr hD hH hG hgc hf₂ hg)
    (schur hL hβ hφ ha hD hdr hH hG hgc₂ hf₁ hg₂)).trans_eq (by ring)

private theorem tail (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : 0 < phi L β θ) {a : ℂ}
    (ha : a = clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) /
      (phi L β θ : ℂ) ^ 2)
    {D r H : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hH : 0 ≤ H) (hG : (flowG L β)⁻¹ ≤ H)
    {f g : Test} (hgc : IsCovariant θ g)
    (hf : markE L β f ≤ ENNReal.ofReal D) (hg : markE L β g ≤ ENNReal.ofReal D)
    (hf4 : volumeBiased L β (fun A => ‖f A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2))
    (hg4 : volumeBiased L β (fun A => ‖g A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2)) :
    ‖remainder L β θ a f g‖ ≤ ‖remainder L β θ a (truncate r f) (truncate r g)‖ +
      4 * D ^ 2 * (H * r) := by
  exact tail_at hL hβ hφ ha hD hr hH hG hgc hf hg (exceed_l2 hβ hr hD hf4)
    (exceed_l2 hβ hr hD hg4)

/-- Extend the deletion spectrum estimate to two arbitrary covariant tests with bounded fourth
moments. Neither the operating frequency nor the truncation level enters the constant. -/
private noncomputable abbrev n (L : ℕ) (β : ℝ≥0) (f : Test) :=
  Real.sqrt ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal)

private theorem n_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Test} {D : ℝ} (hD : 0 ≤ D) (hf : markE L β f ≤ ENNReal.ofReal D) :
    n L β f ≤ D := by
  have e := ENNReal.toReal_le_of_le_ofReal (sq_nonneg D) ((markE_le_iff hβ hD).mp hf)
  exact (Real.sqrt_le_sqrt e).trans_eq (Real.sqrt_sq hD)

private theorem ortho (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Test} {c r D : ℝ} (hc : 0 < c) (hcφ : c ≤ phi L β θ) (hc1 : c ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hD : 0 ≤ D) (hf : markE L β f ≤ ENNReal.ofReal D) :
    let t := truncate r f
    n L β (t - markProjection L β θ t) ≤ 2 * D ∧
    ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      ‖(t - markProjection L β θ t) A‖ ≤ (1 + D) / (c * r) := by
  intro t
  let X := normalizedMark L β θ
  let α := clusterInner L β X t
  have hφ := hc.trans_le hcφ
  have hs := Real.sqrt_pos.mpr hφ
  have hcs : c ≤ Real.sqrt (phi L β θ) :=
    (Real.le_sqrt hc.le hφ.le).mpr (by nlinarith)
  have hx : markE L β X ≤ ENNReal.ofReal 1 := by
    apply (markE_le_iff hβ zero_le_one).mpr
    rw [one_pow, ENNReal.ofReal_one]
    exact (Auxiliary265.nsq_normalizedMark hβ θ hφ).le
  have ht : markE L β t ≤ ENNReal.ofReal D := (truncate_l2 hβ r).trans hf
  have hα : ‖α‖ ≤ D := (inner_bound hβ zero_le_one hD hx ht).trans_eq (one_mul _)
  constructor
  · have hαx : markE L β (fun A => (-α) * X A) ≤ ENNReal.ofReal D := by
      rw [markE_mul, ← ofReal_norm, norm_neg]
      rw [ENNReal.ofReal_one] at hx
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hα) hx).trans_eq (mul_one _)
    rw [show t - markProjection L β θ t = (fun A => t A + (-α) * X A) by
      funext A; simp only [Pi.sub_apply, markProjection, α, X, neg_mul, sub_eq_add_neg]]
    refine n_le hβ (by positivity) (((markE_add _ _).trans (add_le_add ht hαx)).trans_eq ?_)
    rw [← ENNReal.ofReal_add hD hD, two_mul]
  · intro A _
    have hp : ‖markProjection L β θ t A‖ ≤ D / (c * r) := by
      change ‖α * (fourierMark θ A / (Real.sqrt (phi L β θ) : ℂ))‖ ≤ _
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, ← mul_div_assoc]
      exact div_le_div₀ hD ((mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ A)).trans hα)
        (mul_pos hc hr) ((mul_le_of_le_one_right hc.le hr1).trans hcs)
    have hb : ‖t A‖ ≤ 1 / (c * r) := (truncate_bound hr f _).trans (by
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hc hr)
        (mul_le_of_le_one_left hr.le hc1))
    exact (norm_sub_le _ _).trans ((add_le_add hb hp).trans_eq (add_div _ _ _).symm)

private noncomputable def cost (B D k : ℝ) : ℝ :=
  B * (D * D + (2 * D) * (2 * D) + 2 * D * (1 + D)) + 4 * D ^ 2 * k⁻¹

private theorem scalar {B D k d c H : ℝ} (hB : 0 < B) (hD : 0 ≤ D) (hk : 0 < k)
    (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hH : H ≤ (k * d ^ (0.287 : ℝ))⁻¹) :
    let r := d ^ (0.295 : ℝ)
    B * (Real.sqrt d / Real.sqrt c * D * D + d ^ (1 / 576 : ℝ) * (2 * D) * (2 * D) +
      d ^ (3 / 10 : ℝ) * (2 * D) * ((1 + D) / (c * r))) + 4 * D ^ 2 * (H * r) ≤
      cost B D k / c * d ^ (1 / 600 : ℝ) := by
  intro r
  let q := d ^ (1 / 600 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  have hq' : q ≤ q / c := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hq.le hc1)
  have h₁ : Real.sqrt d / Real.sqrt c ≤ q / c := by
    rw [Real.sqrt_eq_rpow]
    exact div_le_div₀ hq.le (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hc
      ((Real.le_sqrt hc.le hc.le).mpr (by nlinarith))
  have h₂ : d ^ (1 / 576 : ℝ) ≤ q / c :=
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (1 / 600 : ℝ) ≤ 1 / 576)).trans hq'
  have h₃ : d ^ (3 / 10 : ℝ) ≤ q * r := by
    dsimp only [q, r]
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have h₄ : H * r ≤ k⁻¹ * (q / c) := by
    calc
      _ ≤ (k * d ^ (0.287 : ℝ))⁻¹ * r := mul_le_mul_of_nonneg_right hH hr.le
      _ = k⁻¹ * d ^ (0.295 - 0.287 : ℝ) := by
        rw [mul_inv, Real.rpow_sub hd]; dsimp only [r]; ring
      _ ≤ k⁻¹ * (q / c) := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_ge hd hd1
          (by norm_num : (1 / 600 : ℝ) ≤ 0.295 - 0.287)).trans hq') (by positivity)
  calc
    _ ≤ B * (q / c * D * D + q / c * (2 * D) * (2 * D) +
        (q * r) * (2 * D) * ((1 + D) / (c * r))) + 4 * D ^ 2 * (k⁻¹ * (q / c)) := by
      gcongr
    _ = cost B D k / c * q := by
      unfold cost
      field_simp

private theorem transfer (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c d B k D : ℝ} (hc : 0 < c) (hcφ : c ≤ phi L β θ)
    (hB : 0 < B) (hk : 0 < k) (hD : 0 ≤ D) (hd : 0 < d) (hd1 : d ≤ 1)
    (hG : k * d ^ (0.287 : ℝ) ≤ flowG L β) (hH : 0 ≤ (flowG L β)⁻¹)
    {a : ℂ} (ha : a = clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) /
      (phi L β θ : ℂ) ^ 2)
    {f g : Test} (hfc : IsCovariant θ f) (hgc : IsCovariant θ g)
    (hf : markE L β f ≤ ENNReal.ofReal D) (hg : markE L β g ≤ ENNReal.ofReal D)
    (hf4 : volumeBiased L β (fun A => ‖f A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2))
    (hg4 : volumeBiased L β (fun A => ‖g A‖ₑ ^ 4) ≤ ENNReal.ofReal (D ^ 2))
    (hb : d ^ (0.295 : ℝ) < c →
      ∀ u v : Test, IsCovariant θ u → IsCovariant θ v →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖u A‖ ≤ (d ^ (0.295 : ℝ))⁻¹) →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖v A‖ ≤ (d ^ (0.295 : ℝ))⁻¹) →
      let Q (w : Test) := w - markProjection L β θ w
      ∀ F ≥ (0 : ℝ), (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖Q v A‖ ≤ F) →
        ‖remainder L β θ a u v‖ ≤ B *
          (Real.sqrt d / Real.sqrt c * n L β u * n L β v +
           d ^ (1 / 576 : ℝ) * n L β (Q u) * n L β (Q v) +
           d ^ (3 / 10 : ℝ) * n L β (Q u) * F)) :
    ‖remainder L β θ a f g‖ ≤ cost B D k / c * d ^ (1 / 600 : ℝ) := by
  let r := d ^ (0.295 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hr1 : r ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hc1 : c ≤ 1 := hcφ.trans (ENNReal.ofReal_le_one.mp
    ((Auxiliary265.nsq_fourierMark hβ θ).1.symm.le.trans (Auxiliary265.nsq_fourierMark_le_one hβ θ)))
  have hφ := hc.trans_le hcφ
  have hH' := one_div_le_one_div_of_le (by positivity) hG
  rw [one_div, one_div] at hH'
  rcases le_or_gt c r with hsmall | hlarge
  · refine (schur hL hβ hφ ha hD hD hH le_rfl hgc hf hg).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hpow : (flowG L β)⁻¹ * c ≤ k⁻¹ * d ^ (1 / 600 : ℝ) := by
      calc
        _ ≤ (k * d ^ (0.287 : ℝ))⁻¹ * r := mul_le_mul hH' hsmall hc.le (by positivity)
        _ = k⁻¹ * d ^ (0.295 - 0.287 : ℝ) := by
          rw [mul_inv, Real.rpow_sub hd]; dsimp only [r]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity)
    calc
      _ = 2 * D ^ 2 * ((flowG L β)⁻¹ * c) := by ring
      _ ≤ 2 * D ^ 2 * (k⁻¹ * d ^ (1 / 600 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold cost
        exact le_add_of_nonneg_of_le (by positivity) (by gcongr; norm_num)
  have h₁ := (truncate_l2 hβ r).trans hf
  have h₂ := (truncate_l2 hβ r).trans hg
  have h₃ := (ortho hβ hc hcφ hc1 hr hr1 hD hf).1
  obtain ⟨h₄, hsup⟩ := ortho hβ hc hcφ hc1 hr hr1 hD hg
  have hcut := hb hlarge (truncate r f) (truncate r g)
    (truncate_cov hfc r).1 (truncate_cov hgc r).1
    (fun A _ => truncate_bound hr f A) (fun A _ => truncate_bound hr g A)
    _ (by positivity) hsup
  refine (tail hL hβ hφ ha hD hr hH le_rfl hgc hf hg hf4 hg4).trans ?_
  refine le_trans (add_le_add hcut le_rfl) (le_trans ?_ (scalar hB hD hk hd hd1 hc hc1 hH'))
  have hn₁ := n_le hβ hD h₁
  have hn₂ := n_le hβ hD h₂
  dsimp only [n] at *
  gcongr

private theorem pb_mono {L : ℕ} {δ M s₀ T T' : ℝ} (h : ProvisionalBounds L δ M s₀ T)
    (hT : T' ≤ T) : ProvisionalBounds L δ M s₀ T' :=
  ⟨h.1, h.2.1, h.2.2.1, fun β hβ hb hs ht => h.2.2.2 β hβ hb hs (ht.trans hT)⟩

theorem cycle_mono {Klook : ℝ} {mMax : ℕ} {C Cmark : ℝ} {Cform : ℕ → ℝ} {L : ℕ}
    (H : EntryCycleProfiles Klook mMax C Cmark Cform L) :
    EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro β hβ h1 h2
  obtain ⟨a, b, c, d, e, f, g, h⟩ := H β hβ h1 h2
  exact ⟨a, b, c, d, e, f, g, fun m hm => h m (hm.trans (Nat.zero_le _))⟩

section Stopped

variable
    (h_bounded_attachment_form_components : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let op := F22.clusterOperatorNorm L
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let d := flowLambda L β
        ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
          torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let X := fourierMark θ
        let inner := clusterInner L β
        let cov := IsCovariant θ
        let projMark := markProjection L β θ
        let ortho (f : Set (Fin 6 → ℤ) → ℂ) := f - projMark f
        let n (f : Set (Fin 6 → ℤ) → ℂ) := Real.sqrt ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal)
        let bounded (f : Set (Fin 6 → ℤ) → ℂ) (F : ℝ) := ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g → (∃ F, bounded f F) → (∃ H, bounded g H) →
        let T := contactOperator L β
        let Ak := (markVariance L β θ).toReal
        let cross := C / Real.sqrt c * Real.sqrt Ak * n f * n g
        (∀ f' ∈ [f, projMark f, ortho f], ∀ g' ∈ [g, projMark g, ortho g],
          Integrable (fun q => conj (f' q.1) * T g' q.1) (rootedLaw L β)) ∧
        inner (projMark f) (T (projMark g)) = (a β : ℂ) * inner f X * inner X g ∧
        ‖inner (projMark f) (T (ortho g))‖ ≤ cross ∧ ‖inner (ortho f) (T (projMark g))‖ ≤ cross ∧
        (∀ H₀ ≥ (0 : ℝ), bounded (ortho g) H₀ →
          volumeBiased L β (fun A => ‖T (ortho g) A‖ₑ ^ 2) ≤
            op β θ (both β θ) * ENNReal.ofReal (n (ortho g) ^ 2) +
            boundaryMass L β * ENNReal.ofReal (H₀ ^ 2) ∧
          ‖inner f (T g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C *
            (Real.sqrt d / Real.sqrt c * n f * n g + d ^ (1 / 576 : ℝ) * n (ortho f) * n (ortho g) +
              d ^ (3 / 10 : ℝ) * n (ortho f) * H₀)))
    (h_stopped_normalized_volume_moments : ∀
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_first_second_attach_rate_bounds : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧
        0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹)

include h_bounded_attachment_form_components h_stopped_normalized_volume_moments
  h_stopped_scale_window h_first_second_attach_rate_bounds

/-- Quantitative form on the stopped history with entry profiles. -/
theorem history_bound (m : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∀ (Cb CopAbs Klook Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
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
    ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * d ^ (1 / 600 : ℝ) := by
  intro Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨B, hB, LB, hbound⟩ := h_bounded_attachment_form_components
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨U, hU, LU, hmom⟩ := h_stopped_normalized_volume_moments
    (4 * m + 1) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨k, hk, _, _, _, _, _, _, LW, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨LJ, hLJ, hj⟩ := Auxiliary265.exists_entryJ_small c₀ 1 zero_lt_one
  let D := 1 + 16 * (1 + U)
  have hD : 0 < D := by unfold D; positivity
  have hD4 : 16 * (1 + U) ≤ D ^ 2 := by dsimp [D]; nlinarith
  refine ⟨cost B D k, by unfold cost; positivity, max (max LB LU) (max LW LJ), ?_⟩
  intro L hL T hist hop hcy β hβ hs ht d θ c hc hcφ hfreq ω a X inner cov
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
  obtain ⟨hLB, hLU⟩ := max_le_iff.mp h₁
  obtain ⟨hLW, hLJ'⟩ := max_le_iff.mp h₂
  have hL1 := hLJ.trans hLJ'
  obtain ⟨hb, hmax⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hβ hs ht
  have hd : 0 < d := (Auxiliary269.stopped_facts hL1 hβ hb).2.1
  have hd1 : d ≤ 1 := hmax.trans (hj L hLJ')
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL1]
  have hG := ((hwin L hLW T hist).2.2 β hβ hs' ht).2.2.2.1
  have hH : 0 ≤ (flowG L β)⁻¹ := by
    obtain ⟨h₃, h₄⟩ := (h_first_second_attach_rate_bounds L hL1 β hβ {0}
      (Finset.singleton_nonempty _)).2
    exact h₃.trans h₄
  have hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (4 * m)) ≤
      ENNReal.ofReal U := by
    obtain ⟨_, hz, he⟩ := hmom L hLU T hist β hβ hs ht (4 * m + 1) (by omega) le_rfl
    exact he.le.trans (ENNReal.ofReal_le_ofReal hz)
  obtain ⟨hσ, he⟩ := sigma_pairing hL1 hβ θ
  have ha : (a β : ℂ) = inner X (contactOperator L β X) / (phi L β θ : ℂ) ^ 2 := by
    dsimp only [a, ω]
    rw [Real.toNNReal_coe, Complex.ofReal_div, Complex.ofReal_pow, he]
  refine ⟨hσ, fun f g hfc hgc hfg => ?_⟩
  have hf4 := fourth_moment hβ m (f := f) hU.le hv (fun A hA => (le_max_left _ _).trans (hfg A hA))
  have hg4 := fourth_moment hβ m (f := g) hU.le hv (fun A hA => (le_max_right _ _).trans (hfg A hA))
  have hf := second_moment_le hβ (by positivity) hf4
  have hg := second_moment_le hβ (by positivity) hg4
  have hx := finite_bound (markE_fourier hβ θ).le
  have htg := contact_l2 hL1 hβ hgc hH le_rfl hD.le hg
  refine ⟨rooted_pair_integrable hβ (finite_bound hf) (finite_bound htg),
    rooted_pair_integrable hβ (finite_bound hf) hx, rooted_pair_integrable hβ hx (finite_bound hg), ?_⟩
  refine transfer hL1 hβ hc hcφ hB hk hD.le hd hd1 hG hH ha hfc hgc hf hg
    (hf4.trans (ENNReal.ofReal_le_ofReal hD4)) (hg4.trans (ENNReal.ofReal_le_ofReal hD4)) ?_
  intro _ u v huc hvc hub hvb _ F hF hsup
  have h := hbound L hLB (flowTime L β) ⟨pb_mono hist.1 ht, hist.2⟩ hop hcy β hβ hs le_rfl θ c hc
    hcφ hfreq
  exact ((h.2 u v huc hvc ⟨_, hub⟩ ⟨_, hvb⟩).2.2.2.2 F hF hsup).2

end Stopped

end PolynomiallyBoundedAttachmentForm
end Auxiliary2974

/-- The standing entry bundle supplies the entry history, the operator profiles and (at order 0) the
cycle profiles that the bounded-mark input consumes; the contraction tolerance bound is the first
premise. -/
theorem polynomially_bounded_attachment_form_of_inputs
    (h_bounded_attachment_form_components : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let op := F22.clusterOperatorNorm L
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let d := flowLambda L β
        ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
          torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let X := fourierMark θ
        let inner := clusterInner L β
        let cov := IsCovariant θ
        let projMark := markProjection L β θ
        let ortho (f : Set (Fin 6 → ℤ) → ℂ) := f - projMark f
        let n (f : Set (Fin 6 → ℤ) → ℂ) := Real.sqrt ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal)
        let bounded (f : Set (Fin 6 → ℤ) → ℂ) (F : ℝ) := ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g → (∃ F, bounded f F) → (∃ H, bounded g H) →
        let T := contactOperator L β
        let Ak := (markVariance L β θ).toReal
        let cross := C / Real.sqrt c * Real.sqrt Ak * n f * n g
        (∀ f' ∈ [f, projMark f, ortho f], ∀ g' ∈ [g, projMark g, ortho g],
          Integrable (fun q => conj (f' q.1) * T g' q.1) (rootedLaw L β)) ∧
        inner (projMark f) (T (projMark g)) = (a β : ℂ) * inner f X * inner X g ∧
        ‖inner (projMark f) (T (ortho g))‖ ≤ cross ∧ ‖inner (ortho f) (T (projMark g))‖ ≤ cross ∧
        (∀ H₀ ≥ (0 : ℝ), bounded (ortho g) H₀ →
          volumeBiased L β (fun A => ‖T (ortho g) A‖ₑ ^ 2) ≤
            op β θ (both β θ) * ENNReal.ofReal (n (ortho g) ^ 2) +
            boundaryMass L β * ENNReal.ofReal (H₀ ^ 2) ∧
          ‖inner f (T g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C *
            (Real.sqrt d / Real.sqrt c * n f * n g + d ^ (1 / 576 : ℝ) * n (ortho f) * n (ortho g) +
              d ^ (3 / 10 : ℝ) * n (ortho f) * H₀)))
    (h_stopped_normalized_volume_moments : ∀
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_first_second_attach_rate_bounds : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧
        0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹)

    (m : ℕ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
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
    ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * d ^ (1 / 600 : ℝ) := by
  refine ⟨1, one_pos, fun τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨C, hC, L₀, H⟩ := Auxiliary2974.PolynomiallyBoundedAttachmentForm.history_bound
    h_bounded_attachment_form_components h_stopped_normalized_volume_moments
    h_stopped_scale_window h_first_second_attach_rate_bounds m δ M c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform
  refine ⟨C, hC, L₀, ?_⟩
  intro L hL T hstand β hβ hs ht d θ c hc hcφ hfreq ω a X inner cov
  exact H L hL T hstand.1 hstand.2.2.2.2.1
    (Auxiliary2974.PolynomiallyBoundedAttachmentForm.cycle_mono hstand.2.2.2.2.2.2.2) β hβ hs ht θ c hc hcφ hfreq

end Z6

end
