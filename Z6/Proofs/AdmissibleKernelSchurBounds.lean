module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.FutureFourierMarkTransportAux
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.AdmissibleKernelSchurBoundsAux
import Z6.Proofs.MixedContactMassIncrementAux

/-! # Schur bounds for the admissible mixed kernel -/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Classical
open Auxiliary77 (Site Shape shift)
open Set

private theorem finite_slice_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {b : ℝ} (hb : 0 ≤ b) (h : (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal b)
    (s : Finset ι) : ∑ i ∈ s, f i ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
  exact (sum_le_tsum s (f := fun i => ENNReal.ofReal (f i))).trans h

private theorem schur_form {ι : Type*} (w v : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (J : ι → ι → ℂ) (Q : ι → ι → ℝ) (hJ : ∀ a b, ‖J a b‖ ≤ Q a b)
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hrow : ∀ a, 0 < w a →
      (∑' b, ENNReal.ofReal (v b * Q a b)) ≤ ENNReal.ofReal R)
    (hcol : ∀ b, 0 < v b →
      (∑' a, ENNReal.ofReal (w a * Q a b)) ≤ ENNReal.ofReal S)
    (f g : ι →₀ ℂ) :
    ‖f.sum (fun a z => g.sum fun b y => (w a * v b : ℝ) • (conj z * J a b * y))‖ ≤
      Real.sqrt (R * S) * (Real.sqrt (f.sum fun a z => w a * ‖z‖ ^ 2) *
        Real.sqrt (g.sum fun b y => v b * ‖y‖ ^ 2)) := by
  classical
  let m (a b : ι) := w a * v b * Q a b
  have hm (a b : ι) : 0 ≤ m a b :=
    mul_nonneg (mul_nonneg (hw _) (hv _)) ((norm_nonneg _).trans (hJ _ _))
  let F (a b : ι) := m a b * ‖f a‖ ^ 2
  let H (a b : ι) := m a b * ‖g b‖ ^ 2
  let I (a b : ι) := m a b * ‖f a‖ * ‖g b‖
  let p := f.support ×ˢ g.support
  have hf (a b : ι) : 0 ≤ F a b := mul_nonneg (hm _ _) (sq_nonneg _)
  have hg (a b : ι) : 0 ≤ H a b := mul_nonneg (hm _ _) (sq_nonneg _)
  have hI := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul p
    (f := fun ab => F ab.1 ab.2) (g := fun ab => H ab.1 ab.2) (r := fun ab => I ab.1 ab.2)
    (fun ab _ => hf _ _) (fun ab _ => hg _ _) (fun _ _ => by dsimp [F, H, I]; ring_nf; rfl)
  have hF : (∑ ab ∈ p, F ab.1 ab.2) ≤ R * f.sum (fun a z => w a * ‖z‖ ^ 2) := by
    rw [Finset.sum_product, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [F, m]
    rw [show (∑ b ∈ g.support, w a * v b * Q a b * ‖f a‖ ^ 2) =
        (w a * ‖f a‖ ^ 2) * ∑ b ∈ g.support, v b * Q a b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring]
    rcases (hw a).eq_or_lt with ha | ha
    · simp [← ha]
    · rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left
        (finite_slice_le (fun b => mul_nonneg (hv _) ((norm_nonneg _).trans (hJ _ _)))
          hR (hrow a ha) _) (mul_nonneg (hw _) (sq_nonneg _))
  have hH : (∑ ab ∈ p, H ab.1 ab.2) ≤ S * g.sum (fun b y => v b * ‖y‖ ^ 2) := by
    rw [Finset.sum_product, Finset.sum_comm, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [H, m]
    rw [show (∑ a ∈ f.support, w a * v b * Q a b * ‖g b‖ ^ 2) =
        (v b * ‖g b‖ ^ 2) * ∑ a ∈ f.support, w a * Q a b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring]
    rcases (hv b).eq_or_lt with hb | hb
    · simp [← hb]
    · rw [mul_comm S]
      exact mul_le_mul_of_nonneg_left
        (finite_slice_le (fun a => mul_nonneg (hw _) ((norm_nonneg _).trans (hJ _ _)))
          hS (hcol b hb) _) (mul_nonneg (hv _) (sq_nonneg _))
  have hsumf : 0 ≤ f.sum (fun a z => w a * ‖z‖ ^ 2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hsumg : 0 ≤ g.sum (fun a z => v a * ‖z‖ ^ 2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hv a) (sq_nonneg _)
  rw [← Real.sqrt_mul hsumf, ← Real.sqrt_mul (mul_nonneg hR hS)]
  refine le_trans (b := ∑ ab ∈ p, I ab.1 ab.2) ?_ (Real.le_sqrt_of_sq_le ?_)
  · simp only [Finsupp.sum, p, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw _) (hv _)),
      norm_mul, norm_mul, Complex.norm_conj]
    dsimp [I, m]
    calc
      _ ≤ (w a * v b) * (‖f a‖ * Q a b * ‖g b‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ a b) (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (hw a) (hv b))
      _ = _ := by ring
  · have h := hI.trans (mul_le_mul hF hH (Finset.sum_nonneg fun ab _ => hg _ _)
      (mul_nonneg hR hsumf))
    convert h using 1
    ring

private theorem schur_and_square {ι : Type*} (w v : ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (J : ι → ι → ℂ) (Q : ι → ι → ℝ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hJ : ∀ a b, ‖J a b‖ ≤ Q a b) (hentry : ∀ a b, ‖J a b‖ ≤ M)
    (hrow : ∀ a, 0 < w a → (∑' b, ENNReal.ofReal (v b * Q a b)) ≤ ENNReal.ofReal R)
    (hcol : ∀ b, 0 < v b → (∑' a, ENNReal.ofReal (w a * Q a b)) ≤ ENNReal.ofReal R) :
    (⨆ f : ι →₀ ℂ, ⨆ g : ι →₀ ℂ,
      ‖f.sum (fun a z => g.sum fun b y => (w a * v b : ℝ) • (conj z * J a b * y))‖ₑ /
        ENNReal.ofReal (Real.sqrt (f.sum fun a z => w a * ‖z‖ ^ 2) *
          Real.sqrt (g.sum fun a z => v a * ‖z‖ ^ 2))) ≤ ENNReal.ofReal R ∧
    ∀ a, 0 < w a → (∑' b, ENNReal.ofReal (v b) * ‖J a b‖ₑ ^ 2) ≤ ENNReal.ofReal (M * R) := by
  constructor
  · refine iSup_le fun f => iSup_le fun g => ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hR]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.sqrt_mul hR, Real.mul_self_sqrt hR] using
      schur_form w v hw hv J Q hJ hR hR hrow hcol f g
  · intro a ha
    rw [ENNReal.ofReal_mul hM]
    refine (tsum_le_tsum fun b => ?_).trans ((ENNReal.tsum_mul_left).trans_le
      (mul_le_mul_right (hrow a ha) _))
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hv b),
      ← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul (hentry a b) (hJ a b) (norm_nonneg _) hM
    nlinarith only [mul_le_mul_of_nonneg_left h (hv b)]

private theorem incidence_coe (L : ℕ) (A B : Shape) (p : Site → Site → ℝ≥0∞)
    (hp : ∀ u v, p u v ≠ ⊤) :
    ENNReal.ofReal (∑' u : Site, ∑' v : Site,
      attachWeight L A.1 u * (p u v).toReal * attachWeight L B.1 v) =
      ∑' u : Site, ∑' v : Site, Auxiliary153.J L A u * p u v * Auxiliary153.J L B v := by
  let f (u v : Site) := attachWeight L A.1 u * (p u v).toReal * attachWeight L B.1 v
  have hn (u v : Site) : 0 ≤ f u v := mul_nonneg
    (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg) (Auxiliary257.attachWeight_nonneg ..)
  have hr (u : Site) : Summable (f u) := summable_of_ne_finset_zero (s := Auxiliary77.attachCandidates L B.1)
    fun v hv => by simp [f, Auxiliary77.attachWeight_zero_of_notMem L B.1 v hv]
  have hs : Summable (fun u => ∑' v, f u v) := summable_of_ne_finset_zero
    (s := Auxiliary77.attachCandidates L A.1) fun u hu => by simp [f, Auxiliary77.attachWeight_zero_of_notMem L A.1 u hu]
  change ENNReal.ofReal (∑' u, ∑' v, f u v) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun u => tsum_nonneg (hn u)) hs]
  simp_rw [ENNReal.ofReal_tsum_of_nonneg (hn _) (hr _)]
  exact tsum_congr fun u => tsum_congr fun v => by
    simp only [f, ENNReal.ofReal_mul (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Auxiliary257.attachWeight_nonneg ..), ENNReal.ofReal_toReal (hp u v), Auxiliary153.J]

private theorem norm_from_contact {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → Shape → ℝ)
    (hF : ∀ A B, 0 ≤ F A B ∧ F A B ≤ Auxiliary77.contact L t A B)
    (k : UnitAddTorus (Fin 6)) (A B : Shape) :
    let K (l : UnitAddTorus (Fin 6)) :=
      (∑' z : Site, mFourier z l * (F A (shift B z) : ℂ)) /
        ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ)
    ‖K k‖ ≤ (K 0).re ∧
      (K 0).re ≤ ((∑' z : Site,
          mFourier z 0 * markedContactKernel L t (fun _ _ _ _ => 1) A.1 (shift B z).1) /
        ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ)).re ∧
      ENNReal.ofReal ((K 0).re) = (∑' z : Site, ENNReal.ofReal (F A (shift B z))) /
        ENNReal.ofReal (chiReal L t * A.1.card * B.1.card) := by
  dsimp only
  have hd : 0 < chiReal L t * (A.1.card : ℝ) * (B.1.card : ℝ) :=
    mul_pos (mul_pos (chiReal_pos (by simpa using ht)) (Nat.cast_pos.mpr A.2.card_pos))
      (Nat.cast_pos.mpr B.2.card_pos)
  have hsum := (Auxiliary77.majorant_summable ht A B).of_nonneg_of_le
    (fun z => Auxiliary77.contact_nonneg L t _ _) (Auxiliary77.contact_shift_le L t A B)
  have hs := hsum.of_nonneg_of_le (fun z => (hF A (shift B z)).1)
    (fun z => (hF A (shift B z)).2)
  have hnorm (z : Site) : ‖mFourier z k * (F A (shift B z) : ℂ)‖ = F A (shift B z) := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hF A (shift B z)).1]
  have he (z : Site) : mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by simp [mFourier]
  have hcontact (C : Shape) : markedContactKernel L t (fun _ _ _ _ => 1) A.1 C.1 =
      (Auxiliary77.contact L t A C : ℂ) := by
    rw [Auxiliary257.markedContactKernel_one]
    exact congrArg Complex.ofReal (Auxiliary93.kernel_real L t A.1 C.1 A.2 C.2)
  simp_rw [he, one_mul, hcontact, ← Complex.ofReal_tsum, ← Complex.ofReal_div, Complex.ofReal_re]
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
    apply div_le_div_of_nonneg_right _ hd.le
    exact (norm_tsum_le_tsum_norm (hs.congr fun z => (hnorm z).symm)).trans_eq (tsum_congr hnorm)
  · exact ⟨div_le_div_of_nonneg_right (hs.tsum_le_tsum (fun z => (hF A (shift B z)).2) hsum) hd.le,
      by rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_tsum_of_nonneg
        (fun z => (hF A (shift B z)).1) hs]⟩

private theorem chi_pos {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L b := chiReal_pos (by simpa using hb)

private theorem rate_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Shape) :
    attachMoment L b A.1 1 =
      ENNReal.ofReal (flowG L b * chiReal L b * A.1.card * attachRate L b 1 A.1) := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chi_pos hb
  have hc : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hfin : attachMoment L b A.1 1 ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (susceptibility_lt_top hb).ne)
    (Auxiliary49.attachMoment_one_le hL b A.1)
  rw [attachRate, volumeMoment_one, ← chiReal_coe]
  rw [show flowG L b * chiReal L b * A.1.card *
      ((attachMoment L b A.1 1).toReal / (flowG L b * A.1.card * chiReal L b)) =
      (attachMoment L b A.1 1).toReal by field_simp]
  exact (ENNReal.ofReal_toReal hfin).symm

private theorem rate_times {L : ℕ} {t : ℝ≥0} (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (B : Shape) :
    (attachMoment L t B.1 1).toReal / (chiReal L t * B.1.card) =
      flowG L t * attachRate L t 1 B.1 := by
  have h₁ := (Auxiliary243.flowG_pos hL ht).ne'
  have h₂ := (chi_pos ht).ne'
  have h₃ := (Nat.cast_pos.mpr B.2.card_pos : (0 : ℝ) < B.1.card).ne'
  rw [attachRate, volumeMoment_one, ← chiReal_coe]
  field_simp

private theorem scale_rows {G Gs Gb θ r q : ℝ} (hG : 0 < G) (hGs : 0 < Gs) (hGb : 0 < Gb)
    (hθ : 0 < θ) (hq : 0 < q) (hq' : q ≤ 5/4) (hhi : Gs ≤ 2*G) (hbi : Gb ≤ 2*G)
    (hgap : θ/2 ≤ 1-r*q) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    2 * Gs * Gb * θ * x / (1-r*q) ≤ 32 * G^2 ∧
      θ * Gs * q * (Gs * x) / (1-r*q) ≤ 32 * G^2 := by
  have hp : 0 < 1-r*q := by linarith
  have hn := div_nonneg hθ.le hp.le
  have hh := (div_le_iff₀ hp).mpr (show θ ≤ 2*(1-r*q) by linarith)
  constructor
  · rw [show 2 * Gs * Gb * θ * x / (1-r*q) = 2 * Gs * Gb * (θ / (1-r*q)) * x by ring]
    calc
      _ ≤ 2 * (2*G) * (2*G) * 2 * 2 := by gcongr
      _ = _ := by ring
  · rw [show θ * Gs * q * (Gs * x) / (1-r*q) = (θ / (1-r*q)) * Gs * q * (Gs*x) by ring]
    calc
      _ ≤ 2 * (2*G) * (5/4) * (2*G*2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg G]

private theorem clock_ratio {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    Real.exp (-(flowTime L t - flowTime L s)) = chiReal L s / chiReal L t := by
  rw [neg_sub, flowTime, flowTime, Real.exp_sub, Real.exp_log (chi_pos hs), Real.exp_log (chi_pos ht)]

private theorem geometric {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal r ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
  simp_rw [← ENNReal.ofReal_pow hr]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg hr _) (summable_geometric_of_lt_one hr hr₁),
    tsum_geometric_of_lt_one hr hr₁]

private theorem terminal_row {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s < t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (B : Shape)
    (H : Finset Site) (hBH : B.1 ⊆ H) {θ : ℝ}
    (hθ : θ = chiReal L s / chiReal L t) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hU : ((seedSpatialMoment L s t 0 B.1).toReal - θ) / (1 - θ) ≤ 2) :
    (∑' Y : Shape, (Y.1.card : ℝ≥0∞) * Auxiliary93.shapeProb L t H Y.1 *
        (Auxiliary93.closedFactor L (t - s) B.1 Y.1 * mergeRate L B.1 Y.1)) ≤
      B.1.card * ENNReal.ofReal (2 * (1 - θ) / (θ * ((t : ℝ) - s))) := by
  let Δ := (t : ℝ) - s
  let hit (A : Set Site) := ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L B.1 A).toReal)))
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hm : Monotone hit := by
    intro A C hAC
    apply ENNReal.ofReal_le_ofReal
    have hW := ENNReal.toReal_mono (Auxiliary57.mergeRate_lt_top L B.1 C).ne
      (Auxiliary2966.mergeRate_mono L B.1 hAC)
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hW hΔ.le))) _
  have hh (Y : Shape) : Auxiliary93.closedFactor L (t - s) B.1 Y.1 * mergeRate L B.1 Y.1 ≤
      hit Y.1 / ENNReal.ofReal Δ := by
    conv_lhs =>
      arg 2
      rw [← ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L B.1 Y.1).ne]
    rw [Auxiliary93.closedFactor, NNReal.coe_sub hst.le, ← show Δ = (t : ℝ) - s from rfl,
      neg_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    let w := (mergeRate L B.1 Y.1).toReal
    dsimp only [hit]
    rw [← ENNReal.ofReal_div_of_pos hΔ]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hΔ).2
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Δ * w)) (Real.exp_pos (-(Δ*w))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hx
    change Real.exp (-(Δ * w)) * w * Δ ≤ _
    linarith only [hx, show (Δ * w + 1) * Real.exp (-(Δ*w)) =
      Real.exp (-(Δ*w)) * w * Δ + Real.exp (-(Δ*w)) by ring]
  let V := ∫⁻ ω, ∑' A : clustersOff B.1 ω, (A.1.encard : ℝ≥0∞) * hit A.1 ∂percolationMeasure L t
  have hV : V ≠ ⊤ := (by
    simpa only [V, hit, Δ, NNReal.coe_sub hst.le] using Auxiliary57.exterior_total_lt_top
      (b := s) hL ht B.1 : V < ⊤).ne
  have hsc := Auxiliary57.seedSpatialMoment_zero_eq_exterior L s t B.1 B.2
  have hc : 0 < (B.1.card : ℝ) := Nat.cast_pos.mpr B.2.card_pos
  have hf : (seedSpatialMoment L s t 0 B.1).toReal = θ + θ / B.1.card * V.toReal := by
    rw [hsc]
    simp only [NNReal.coe_sub hst.le]
    change (susceptibility L s / (susceptibility L t * (B.1.card : ℝ≥0∞)) *
      ((B.1.card : ℝ≥0∞) + V)).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.natCast_ne_top _) hV, ENNReal.toReal_natCast, ← chiReal_coe, ← chiReal_coe]
    rw [hθ]
    field_simp
  have hVr : V.toReal ≤ B.1.card * (2 * (1 - θ) / θ) := by
    rw [hf] at hU
    have hu := (div_le_iff₀ (sub_pos.mpr hθ₁)).mp hU
    have := (le_div_iff₀ hθ₀).mpr (show V.toReal * θ ≤ B.1.card * (2 * (1 - θ)) by
      have h := mul_le_mul_of_nonneg_right hu hc.le
      field_simp at h
      nlinarith only [h])
    simpa only [mul_div_assoc] using this
  calc
    _ ≤ ∑' Y : Shape, (Y.1.card : ℝ≥0∞) * Auxiliary93.shapeProb L t H Y.1 *
        (hit Y.1 / ENNReal.ofReal Δ) := tsum_le_tsum fun Y => mul_le_mul_right (hh Y) _
    _ = (∑' Y : Shape, Auxiliary93.shapeProb L t H Y.1 * (Y.1.card * hit Y.1)) /
        ENNReal.ofReal Δ := by
      simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
      congr 1
      exact tsum_congr fun Y => by ac_rfl
    _ ≤ V / ENNReal.ofReal Δ := ENNReal.div_le_div_right
      ((Auxiliary153.shape_mass_mono ht hBH hm).trans_eq (Auxiliary153.shape_mass_integral ht B.1 hit)) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_div_of_pos hΔ,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hΔ).mpr
      convert hVr using 1
      change (B.1.card : ℝ) * (2 * (1 - θ) / (θ * Δ)) * Δ = _
      field_simp

private theorem rate_shift (L : ℕ) (b : ℝ≥0) (A : Shape) (z : Site) :
    attachRate L b 1 (shift A z).1 = attachRate L b 1 A.1 := by
  rw [Auxiliary153.shift_image, Auxiliary149.attach_one_shift]

private theorem contract_anchored {L : ℕ} {b t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (A : Shape)
    (M : Shape → ℝ) (Z : Shape → ℝ≥0∞)
    (hM : ∀ B, ENNReal.ofReal (M B) ≤ (∑' z : Site, Z (shift B z)) / (susceptibility L t * A.1.card * B.1.card)) :
    (∑' B, ENNReal.ofReal (Auxiliary77.weight L b a B * M B)) ≤
      ((∑' B : Shape, B.1.card * Auxiliary93.shapeProb L b ∅ B.1 * Z B) / susceptibility L b) /
        (susceptibility L t * A.1.card) := by
  rw [← Auxiliary153.shape_sum hb a Z, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun B => ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ Auxiliary77.weight L b a B from ENNReal.toReal_nonneg)]
  change ENNReal.ofReal ((Auxiliary77.rawWeight L b a B).toReal) * _ ≤ _
  rw [ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hb a B)]
  have he := mul_le_mul_right (hM B) (Auxiliary77.rawWeight L b a B)
  rw [div_eq_mul_inv, ENNReal.mul_inv (a := susceptibility L t * A.1.card) (b := B.1.card)
    (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.mul_ne_top (susceptibility_lt_top ht).ne (ENNReal.natCast_ne_top _)))] at he
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using he

private theorem normalized_path {L : ℕ} {s b t : ℝ≥0} (hL : 1 ≤ L)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Shape) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    ((attachMoment L s A.1 1 * ENNReal.ofReal c * ENNReal.ofReal p⁻¹) / susceptibility L b) /
        (susceptibility L t * A.1.card) =
      ENNReal.ofReal (flowG L s * chiReal L s * attachRate L s 1 A.1 * c /
        (chiReal L b * chiReal L t * p)) := by
  have hχ (u : ℝ≥0) (hu : (u : ℝ≥0∞) < criticalIntensity L) :
      susceptibility L u = ENNReal.ofReal (chiReal L u) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hu).ne]
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hG := Auxiliary243.flowG_pos hL hs
  have hD : 0 ≤ attachRate L s 1 A.1 :=
    div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hG.le hA.le) ENNReal.toReal_nonneg)
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hG.le (chi_pos hs).le) hA.le) hD
  rw [rate_eq hL hs, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (mul_nonneg hn hc),
    hχ b hb, hχ t ht, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (chi_pos ht).le,
    ← ENNReal.ofReal_div_of_pos (chi_pos hb),
    ← ENNReal.ofReal_div_of_pos (mul_pos (chi_pos ht) hA)]
  congr 1
  field_simp

set_option linter.unusedVariables false in
/-- A connection is counted by an existence event in the earlier exterior partition with independent
sprinkling. Multiple witnessing paths contribute only once. -/
theorem admissible_kernel_schur_bounds_of_inputs
    (h_mixed_contact_path_series_domination : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Site := Fin 6 → ℤ
        let Shape := {A : Finset Site // A.Nonempty}
        let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
        ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
        let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
          if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
        let D (A : Set Site) := finLift (attachRate L βs 1) A
        let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
          rootBracket L βs (fun ω A =>
            ∑' p : cycleTuples (n+1) ω A,
              (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
                (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
            ENNReal.ofReal (cycleUnitT L βs n)
        let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
          ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
        let sprinklingLaw := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
        let occurs (B : Shape) (ω : Bond → Bool) := ∃ x ∈ B.1, cluster ω x = (B.1 : Set Site)
        let hit (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
          let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B.1 ≤ 1 + Real.exp (-h) / 4
          let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
            p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
          ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ Relation.ReflTransGen edge B E
        let part (allGood : Bool) (A C : Shape) (u v : Site) :=
          let good := sprinklingLaw {p | hit A C u v p}
          if allGood then good else twoPointOff L β (A.1 ∪ C.1) u v - good
        let J (A : Shape) (u : Site) := ENNReal.ofReal (attachWeight L A.1 u)
        let db := (β : ℝ≥0∞) - (βs : ℝ≥0∞)
        let upper (allGood : Bool) (A C : Shape) (u v : Site) := ∑' n : ℕ, ∑' B : Fin (n + 1) → Shape,
          let last := B (Fin.last n)
          let H := Finset.univ.biUnion (fun i => (B i).1)
          let admissible (i : Fin (n + 1)) := D (B i).1 ≤ 1 + Real.exp (-h) / 4
          let pathWeight := db ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1
          let joint := percolationMeasure L βs {ω | occurs A ω ∧ ∀ i, occurs (B i) ω}
          let endpoint := percolationMeasure L β {ω | ∃ x ∈ C.1, clusterOff H ω x = (C.1 : Set Site)}
          let W := mergeRate L last.1 C.1
          if Function.Injective B ∧ Disjoint H (A.1 ∪ C.1) ∧ u ∈ (B 0).1 ∧
              (∀ i : Fin n, admissible i.castSucc) then
            J A u * pathWeight * joint * endpoint * J C v *
            (if allGood then
              if admissible (Fin.last n) ∧ v ∈ last.1 then
                ENNReal.ofReal (1 - Real.exp (-(db * W).toReal)) / (db * W) else 0
             else if ¬admissible (Fin.last n) then futureJoinProb L βs β last.1 v else 0)
          else 0
        let total (allGood : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
          (∑' z : Site, ∑' u : Site, ∑' v : Site, J A u * J (shift C z) v * part allGood A (shift C z) u v) /
          ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
        let ϑ := Real.exp (-h)
        let Gs := flowG L βs
        let y := chiReal L βs
        let Gbar := (1 - ϑ) / (db.toReal * y)
        let r := ENNReal.ofReal (db.toReal * Gs * y)
        let F := finLift fun A => (seedSpatialMoment L βs β 0 A).toReal
        let U (A : Set Site) := (F A - ϑ) / (1 - ϑ)
        (∀ (ok : Bool) (A C : Shape) (u v : Site),
          percolationMeasure L βs {ω | occurs A ω} * percolationMeasure L β {ω | occurs C ω} *
            J A u * J C v * part ok A C u v ≤ upper ok A C u v) ∧
        total true ≤ ENNReal.ofReal (Gs * Gbar * ϑ) * ∑' m : ℕ, r ^ m *
          mass (m+1) (fun p => if prefixOK p (m+1) then ENNReal.ofReal (U (p (Fin.last (m+1)))) else 0) ∧
        total false ≤ ENNReal.ofReal Gs * ∑' m : ℕ, r ^ m * mass (m+1) (fun p =>
          let last := p (Fin.last (m+1))
          if prefixOK p m ∧ 1 + ϑ / 4 < D last then ENNReal.ofReal (F last) else 0))
    (h_peeling_actual_contact_paths : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Site := Fin 6 → ℤ
        let D (A : Set Site) := finLift (attachRate L βs 1) A
        let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
          rootBracket L βs (fun ω A =>
            ∑' p : cycleTuples (n+1) ω A,
              (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
                (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
            ENNReal.ofReal (cycleUnitT L βs n)
        let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
          ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
        ∀ n : ℕ, 1 ≤ n → ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          mass n (fun p => if prefixOK p (n - 1) then f (p (Fin.last n)) else 0) ≤
            ENNReal.ofReal ((1 + Real.exp (-h) / 4) ^ (n - 1)) *
              volumeBiased L βs (fun A => ENNReal.ofReal (D A) * f A) ∧
          mass n (fun p => if prefixOK p n then 1 else 0) ≤ ENNReal.ofReal
            (1 + C * Real.sqrt d * ∑ j ∈ Finset.range (n - 1), (1 + Real.exp (-h) / 4) ^ j))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_mixed_contact_translation_kernel_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (βs β : ℝ≥0)
    (hst : βs < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        open Classical in
        let Site := Fin 6 → ℤ
        let Shape := {A : Finset Site // A.Nonempty}
        let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
        let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
          mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
        let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
          ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
        let rate (b : ℝ≥0) (A : Shape) := (attachMoment L b A.1 1).toReal / (chiReal L b * A.1.card)
        ∀ k : UnitAddTorus (Fin 6), (∀ A C : Shape, Summable (term β k A C) ∧
          ‖mixed β k A C‖ ≤ (mixed β 0 A C).re ∧
          (mixed β 0 A C).re ≤ min (rate β A) (rate β C)) ∧
        ∀ f ∈ clusterHilbert L β k, ∀ A : Shape,
          let row (C : Finset Site) := if h : C.Nonempty then mixed β k A ⟨C,h⟩ * f C else 0
          Integrable (fun q => finLift row q.1) (rootedLaw L β) ∧
          volumeBiasedComplex L β (fun _ C => finLift row C) =
            (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f (A.1 : Set Site))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let Gs := flowG L βs
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let r := ((β : ℝ) - βs) * Gs * chiReal L βs
    let Gbar := (1 - ϑ) / (((β : ℝ) - βs) * chiReal L βs)
    let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
    let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
        ENNReal.ofReal (nrm s f * nrm t g)
    (∀ A, 0 < w βs A → (∑' C, ENNReal.ofReal (w β C * (plus 0 A C).re)) ≤
      ENNReal.ofReal (2 * Gs * Gbar * ϑ * D A / (1 - r * q))) ∧
    (∀ C, 0 < w β C → (∑' A, ENNReal.ofReal (w βs A * (plus 0 A C).re)) ≤
      ENNReal.ofReal (ϑ * Gs * q * (Gs * D C) / (1 - r * q))) ∧
    ∀ k, (∀ A B, ‖plus k A B‖ ≤ 2 * G) ∧
      op βs β (plus k) ≤ ENNReal.ofReal (C * G ^ 2) ∧
      ∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
        ENNReal.ofReal ((C * G ^ (3 / 2 : ℝ)) ^ 2) := by
  classical
  -- The fixed-endpoint path estimates in the auxiliary module give both contractions.
  clear h_mixed_contact_path_series_domination h_peeling_actual_contact_paths
  obtain ⟨_, _, _, _, Cw, hCw, _, _, N, hwindow⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, herr⟩ := Auxiliary149.small_window_error Cw hCw
  obtain ⟨N', hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  refine ⟨32, by norm_num, max 1 (max N N'), ?_⟩
  intro L hL T history s t hst ht ht₀ htT h d hlog S Sh sh a ha w θ Gs G D U q law good F plus r Gb nrm op
  have hL₁ : 1 ≤ L := by omega
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hχs := chi_pos hs
  have hχt := chi_pos ht
  have hG := Auxiliary243.flowG_pos hL₁ ht
  have hGs := Auxiliary243.flowG_pos hL₁ hs
  have hθ : 0 < θ := Real.exp_pos _
  have hratio : θ = chiReal L s / chiReal L t := clock_ratio hs ht
  let Δ := (t : ℝ) - s
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have htime {b b' : ℝ≥0} (hbb' : b ≤ b') (hb' : b' ≤ t) : flowTime L b ≤ flowTime L b' :=
    Auxiliary269.time_mono hbb' (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hb').trans_lt ht)).ne
  have hwin := (hwindow L (by omega) T history).2
  obtain ⟨_, _, _, hclose, v, _, hv₀, hvtime⟩ := hwin.1 t ht ht₀ htT
  have hs₀ : entryS0 L / 2 ≤ flowTime L s := by dsimp [h] at hlog; linarith
  have hsp : 0 < s := by
    have h := (hwin.2 s hs hs₀ ((htime hst.le le_rfl).trans htT)).1
    exact_mod_cast (show (0 : ℝ) < s by linarith only [h])
  obtain ⟨b, hb, hmean⟩ := Auxiliary149.clock_mean_value hL₁ hst hsp ht
  have hmean : 1 - θ = Δ * chiReal L s * flowG L b := hmean
  have hbG := Auxiliary243.flowG_pos hL₁ ((ENNReal.coe_le_coe.mpr hb.2).trans_lt ht)
  have hGb : Gb = flowG L b := by change (1-θ)/(Δ * chiReal L s) = _; rw [hmean]; field_simp
  have hGb₀ : 0 < Gb := hGb ▸ hbG
  have hθ₁ : θ < 1 := by linarith only [hmean, mul_pos (mul_pos hΔ hχs) hbG]
  have hd : 0 < d := flowLambda_pos hL₁ (by exact_mod_cast hsp.trans hst) (by simpa using ht)
  have hθd : Real.sqrt d ≤ θ := by
    rw [← show Real.exp (-(Real.log (1 / d) / 2)) = Real.sqrt d by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd, Real.log_div one_ne_zero hd.ne', Real.log_one]
      congr 1; ring]
    exact Real.exp_le_exp.mpr (neg_le_neg hlog)
  obtain ⟨he₀, he, _⟩ := herr d θ hd
    ((Auxiliary269.lambda_le_of_stopped hL₁ history ht ht₀ htT).2.trans (hsmall L (by omega) hL₁)) hθd
  let e := Cw * d * Real.log (1 / d)
  have hcomp (b' : ℝ≥0) (hbs : b' ∈ Icc s t) : |flowG L b' / G - 1| ≤ e :=
    (hclose b' hbs.2 (by dsimp [h] at hlog; linarith only [htime hbs.1 hbs.2, hlog])).2.1
  have hq : 0 < q := by dsimp only [q]; linarith
  have hq' : q ≤ 5 / 4 := by dsimp only [q]; linarith
  have hrg : r = (1 - θ) * (Gs / Gb) := by
    change Δ * Gs * chiReal L s = _; rw [hmean, hGb]; field_simp
  have hGb' : |Gb / G - 1| ≤ e := hGb ▸ hcomp b hb
  have hGs' := hcomp s ⟨le_rfl, hst.le⟩
  obtain ⟨_, _, hgap, _, _⟩ := Auxiliary149.window_prefactor hG hGs hGb₀ hθ hθ₁ he₀ he hGs' hGb' hrg
  change θ / 2 ≤ 1 - r*q at hgap
  have hhi : Gs ≤ 2 * G := (div_le_iff₀ hG).mp (by linarith only [(abs_le.mp hGs').2, he, hθ₁])
  have hbi : Gb ≤ 2 * G := (div_le_iff₀ hG).mp (by linarith only [(abs_le.mp hGb').2, he, hθ₁])
  have hgap₀ : 0 < 1-r*q := by linarith only [hgap, hθ]
  have hgeom : (∑' n : ℕ, ((((t - s : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (Gs * chiReal L s * q))) ^ n) = ENNReal.ofReal (1-r*q)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hst.le, ← ENNReal.ofReal_mul hΔ.le]
    rw [show ((t : ℝ) - s) * (Gs * chiReal L s * q) = r*q by dsimp only [r]; ring]
    exact geometric (mul_nonneg (mul_nonneg (mul_nonneg hΔ.le hGs.le) hχs.le) hq.le) (by linarith)
  have hD (X : Shape) : 0 ≤ D X := div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hGs.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  have hgw (X : Shape) (hx : D X ≤ q) : attachMoment L s X.1 1 ≤
      X.1.card * ENNReal.ofReal (Gs * chiReal L s * q) := by
    rw [rate_eq hL₁ hs, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hGs.le hχs.le) (Nat.cast_nonneg X.1.card))
    change Gs * chiReal L s * X.1.card * D X ≤ _
    linarith only [h, show (X.1.card : ℝ) * (Gs * chiReal L s * q) =
      Gs * chiReal L s * X.1.card * q by ring]
  let P (B : Shape) := U B ≤ 2
  let E := Auxiliary153.contact L s t D q P
  let E' := Auxiliary153.contact L s t D q (fun _ => True)
  let J (A B : Shape) := ENNReal.ofReal (F A B)
  have hp (A B : Shape) (u v : Site) := Auxiliary153.good_le_twoPoint (L := L) hst.le D q (A.1 ∪ B.1) P u v
  have hdata (A B : Shape) : (0 ≤ F A B ∧ F A B ≤ Auxiliary77.contact L t A B) ∧ J A B ≤ E A B := by
    dsimp only [J, F]
    split_ifs
    · let p (u v : Site) := law {p | good A B u v p}
      have he := incidence_coe L A B p (fun _ _ => measure_ne_top _ _)
      have he' := incidence_coe L A B (twoPointOff L t (A.1 ∪ B.1)) (fun _ _ => measure_ne_top _ _)
      have hl : E A B ≤ ENNReal.ofReal (Auxiliary77.contact L t A B) := by
        rw [show ENNReal.ofReal (Auxiliary77.contact L t A B) = _ from he']
        exact tsum_le_tsum fun u => tsum_le_tsum fun v =>
          mul_le_mul_left (mul_le_mul_right (hp A B u v) _) _
      refine ⟨⟨tsum_nonneg fun u => tsum_nonneg fun v =>
        mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
          (Auxiliary257.attachWeight_nonneg ..), ?_⟩, le_of_eq he⟩
      exact (ENNReal.ofReal_le_ofReal_iff (Auxiliary77.contact_nonneg ..)).mp (he.trans_le hl)
    · exact ⟨⟨le_rfl, Auxiliary77.contact_nonneg ..⟩, by simp⟩
  have hJ (A B : Shape) := (hdata A B).2
  have hnorm (k) (A B : Shape) := norm_from_contact ht F (fun A B => (hdata A B).1) k A B
  have hw (b' : ℝ≥0) (B : Shape) : 0 ≤ w b' B := ENNReal.toReal_nonneg
  let χ := susceptibility L t
  have hχ (b' : ℝ≥0) (hb' : (b' : ℝ≥0∞) < criticalIntensity L) :
      susceptibility L b' = ENNReal.ofReal (chiReal L b') := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb').ne]
  have hzero (A B : Shape) : ENNReal.ofReal ((plus 0 A B).re) =
      (∑' z : Site, J A (shift B z)) / (χ * A.1.card * B.1.card) := by
    have h := (hnorm 0 A B).2.2
    rw [ENNReal.ofReal_mul (mul_nonneg hχt.le (Nat.cast_nonneg A.1.card)),
      ENNReal.ofReal_mul hχt.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← hχ t ht] at h
    exact h
  have hrow (A : Shape) : (∑' B, ENNReal.ofReal (w t B * (plus 0 A B).re)) ≤
      ENNReal.ofReal (2 * Gs * Gb * θ * D A / (1 - r*q)) := by
    have hC := contract_anchored ht ht a A (fun B => (plus 0 A B).re) (E A)
      (fun B => (hzero A B).trans_le (ENNReal.div_le_div_right (tsum_le_tsum fun z => hJ A (shift B z)) _))
    refine hC.trans ((ENNReal.div_le_div_right (ENNReal.div_le_div_right
      (Auxiliary153.contact_row hL₁ hs hst.le D q P _ _ hgw
        (fun B H hBH _ hP => terminal_row hL₁ hst ht B H hBH hratio hθ hθ₁ hP) A) _) _).trans_eq ?_)
    rw [hgeom, normalized_path hL₁ hs ht ht A
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ₁.le)) (mul_nonneg hθ.le hΔ.le)) hgap₀]
    congr 1
    change Gs * chiReal L s * D A * (2 * (1 - θ) / (θ * Δ)) /
      (chiReal L t * chiReal L t * (1 - r*q)) = 2 * Gs * ((1-θ)/(Δ * chiReal L s)) * θ * D A / (1-r*q)
    rw [hratio]
    field_simp
  have hcol (B : Shape) : (∑' A, ENNReal.ofReal (w s A * (plus 0 A B).re)) ≤
      ENNReal.ofReal (θ * Gs * q * (Gs * D B) / (1 - r*q)) := by
    have hC := contract_anchored ht hs a B (fun A => (plus 0 A B).re) (E' B) (fun A => by
      rw [hzero A B, mul_right_comm χ, ((Equiv.neg Site).tsum_eq (fun z => E' B (shift A z))).symm]
      refine ENNReal.div_le_div_right (tsum_le_tsum fun z => ?_) _
      have htr := Auxiliary153.contact_shift_le L s t D q (rate_shift L s) (shift B z) A (-z)
      rw [Auxiliary77.shift_shift, add_neg_cancel, Auxiliary77.shift_zero] at htr
      exact (hJ A (shift B z)).trans ((Auxiliary153.contact_reverse_le L s t D q P A (shift B z)).trans htr))
    refine hC.trans ((ENNReal.div_le_div_right (ENNReal.div_le_div_right
      (Auxiliary153.contact_row hL₁ hs le_rfl D q (fun _ => True) _
        (ENNReal.ofReal (Gs * chiReal L s * q)) hgw
        (fun B H hBH hB _ => by
          simpa [Auxiliary93.closedFactor, Auxiliary153.W, mul_comm, mul_left_comm, mul_assoc] using
            (Auxiliary153.attach_bound hs B hBH).trans (hgw B hB)) B) _) _).trans_eq ?_)
    rw [hgeom, normalized_path hL₁ hs hs ht B (mul_nonneg (mul_nonneg hGs.le hχs.le) hq.le) hgap₀]
    congr 1
    rw [hratio]
    dsimp only [Gs, D]
    field_simp
  have hdrop (A B : Shape) (hd : ¬ D A ≤ 2 ∨ ¬ D B ≤ 2 ∨ ¬ attachRate L t 1 B.1 ≤ 2) (k) :
      plus k A B = 0 := by
    have hz (z : Site) : F A (shift B z) = 0 := by
      change (if D A ≤ 2 ∧ attachRate L s 1 (shift B z).1 ≤ 2 ∧
        attachRate L t 1 (shift B z).1 ≤ 2 then _ else 0) = 0
      rw [rate_shift L s, rate_shift L t]
      exact ite_eq_right (fun h => hd.elim (fun hA => hA h.1) (fun h' =>
        h'.elim (fun hB => hB h.2.1) (fun hB => hB h.2.2)))
    change (∑' z : Site, mFourier z k * (F A (shift B z) : ℂ)) / _ = 0
    simp only [hz, Complex.ofReal_zero, mul_zero, tsum_zero, zero_div]
  have hscl (A : Shape) (hx : D A ≤ 2) :=
    scale_rows hG hGs hGb₀ hθ hq hq' hhi hbi hgap (D A) (hD A) hx
  have hrow' (A : Shape) (_ : 0 < w s A) : (∑' B, ENNReal.ofReal (w t B * (plus 0 A B).re)) ≤
      ENNReal.ofReal (32 * G^2) := by
    by_cases hA : D A ≤ 2
    · exact (hrow A).trans (ENNReal.ofReal_le_ofReal (hscl A hA).1)
    · simp only [hdrop A _ (Or.inl hA) 0, Complex.zero_re, mul_zero, ENNReal.ofReal_zero, tsum_zero, zero_le]
  have hcol' (B : Shape) (_ : 0 < w t B) : (∑' A, ENNReal.ofReal (w s A * (plus 0 A B).re)) ≤
      ENNReal.ofReal (32 * G^2) := by
    by_cases hB : D B ≤ 2
    · exact (hcol B).trans (ENNReal.ofReal_le_ofReal (hscl B hB).2)
    · simp only [hdrop _ B (Or.inr (Or.inl hB)) 0, Complex.zero_re, mul_zero, ENNReal.ofReal_zero, tsum_zero, zero_le]
  refine ⟨fun A _ => hrow A, fun B _ => hcol B, fun k => ?_⟩
  have hent (A B : Shape) : ‖plus k A B‖ ≤ 2 * G := by
    by_cases hB : attachRate L t 1 B.1 ≤ 2
    · have hb := ((h_mixed_contact_translation_kernel_bound L hL₁ s t hst ht k).1 A B).2.2
      refine (hnorm k A B).1.trans ((hnorm k A B).2.1.trans (hb.trans ((min_le_right _ _).trans ?_)))
      change (attachMoment L t B.1 1).toReal / (chiReal L t * B.1.card) ≤ 2 * G
      rw [rate_times hL₁ ht]
      simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hB hG.le
    · rw [hdrop A B (Or.inr (Or.inr hB)) k, norm_zero]
      exact mul_nonneg (by norm_num) hG.le
  have hS := schur_and_square (w s) (w t) (hw s) (hw t) (plus k)
    (fun A B => (plus 0 A B).re) (show 0 ≤ 32*G^2 from mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) hG.le) (fun A B => (hnorm k A B).1) hent hrow' hcol'
  refine ⟨hent, hS.1, fun A hA => (hS.2 A hA).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_pow, ← Real.rpow_mul_natCast hG.le, show (3/2 : ℝ) * (2 : ℕ) = 3 by norm_num]
  norm_num only [Real.rpow_ofNat]
  dsimp only [G]
  nlinarith only [pow_nonneg hG.le 3]

end Z6
