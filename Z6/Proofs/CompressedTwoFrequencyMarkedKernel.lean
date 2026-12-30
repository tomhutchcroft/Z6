module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Evolution.PhiBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Compression of the two-frequency marked kernel -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary1208

open Auxiliary265 (volumeBiased_mono' nsq_add_le nsq_const_mul inner_add_right norm_inner_le
  inner_const_mul_left inner_const_mul_right)
open Auxiliary140 (contact_covariant contact_sq_le contact_symm inner_conj cov_mul cov_add)

variable {L : ℕ} {β : ℝ≥0}

private noncomputable abbrev n (L : ℕ) (β : ℝ≥0) (f : Mark) := Real.sqrt (sq L β f).toReal

private theorem nsq_le_mul {f g : Mark} {a : ℝ} (ha : 0 ≤ a) (hg : sq L β g < ⊤)
    (h : sq L β f ≤ ENNReal.ofReal (a ^ 2) * sq L β g) :
    sq L β f < ⊤ ∧ n L β f ≤ a * n L β g := by
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := a ^ 2)) hg
  refine ⟨h.trans_lt ht, ?_⟩
  have hr := ENNReal.toReal_mono ht.ne h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a)] at hr
  calc
    _ ≤ Real.sqrt (a ^ 2 * (sq L β g).toReal) := Real.sqrt_le_sqrt hr
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem sq_le_of_n_le {f g : Mark} {a : ℝ}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤)
    (h : n L β f ≤ a * n L β g) :
    sq L β f ≤ ENNReal.ofReal (a ^ 2) * sq L β g := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  simp only [n, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hs
  rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_toReal hg.ne, ← ENNReal.ofReal_mul (sq_nonneg a)]
  exact ENNReal.ofReal_le_ofReal hs

private theorem n_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    sq L β (fun A => f A + g A) < ⊤ ∧
      n L β (fun A => f A + g A) ≤ 2 * (n L β f + n L β g) := by
  have h : sq L β (fun A => f A + g A) ≤ 2 * sq L β f + 2 * sq L β g :=
    nsq_add_le hβ f g
  have htwo : (2 : ℝ≥0∞) < ⊤ := by simp
  have ht := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top htwo hf, ENNReal.mul_lt_top htwo hg⟩
  refine ⟨h.trans_lt ht, ?_⟩
  have hr := ENNReal.toReal_mono ht.ne h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hf.ne)
    (ENNReal.mul_ne_top (by simp) hg.ne)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  dsimp only [n]
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := sq L β f)),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a := sq L β g)),
    mul_nonneg (Real.sqrt_nonneg (sq L β f).toReal) (Real.sqrt_nonneg (sq L β g).toReal)]

private theorem n_mono {f g : Mark} (hg : sq L β g < ⊤) (h : sq L β f ≤ sq L β g) :
    n L β f ≤ n L β g :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono hg.ne h)

private theorem cs (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    ‖clusterInner L β f g‖ ≤ n L β f * n L β g := by
  simpa only [n, Real.sqrt_eq_rpow, Auxiliary265.nsq, sq, eNorm_eq_nnNorm] using
    norm_inner_le hβ hf.ne hg.ne

private theorem size_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) :
    sq L β (fun A => f A * g A) ≤ ENNReal.ofReal (b ^ 2) * sq L β g := by
  rw [sq_sum hβ, sq_sum hβ, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm, eNorm_mul, mul_pow, ENNReal.ofReal_pow hb]
  have hA : ‖f A.1‖ₑ ≤ ENNReal.ofReal b := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf A)
  gcongr

private theorem cov_sub {θ : Freq} {f g : Mark} (hf : IsCovariant θ f) (hg : IsCovariant θ g) :
    IsCovariant θ (fun A => f A - g A) := by
  intro A hA z
  simp only [hf A hA z, hg A hA z, mul_sub]

private theorem fourier_add_frequency (x : Site) (θ θ' : Freq) :
    mFourier x (θ + θ') = mFourier x θ * mFourier x θ' := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

private theorem fourier_zero_frequency (x : Site) : mFourier x (0 : Freq) = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [fourier_apply, smul_zero, AddCircle.toCircle_zero]
  rfl

private theorem cov_prod {θ₁ θ₂ : Freq} {f g : Mark} (hf : IsCovariant (θ₁ - θ₂) f)
    (hg : IsCovariant θ₂ g) : IsCovariant θ₁ (fun A => f A * g A) := by
  intro A hA z
  simp only [hf A hA z, hg A hA z]
  rw [mul_mul_mul_comm, ← fourier_add_frequency, sub_add_cancel]

private theorem mark_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    sq L β (normalizedMark L β θ) ≤ 1 := by
  rcases (Auxiliary265.nsq_fourierMark hβ θ).2.eq_or_lt with h | h
  · simp [Auxiliary265.normalizedMark_eq, ← h, volumeBiased]
  · exact (Auxiliary265.nsq_normalizedMark hβ θ h).le

private theorem mark_cov (θ : Freq) : IsCovariant θ (normalizedMark L β θ) := by
  rw [Auxiliary265.normalizedMark_eq]
  exact cov_mul _ (Auxiliary265.isCovariant_fourierMark _)

private theorem rayleigh_conj (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) : conj (markRayleigh L β θ) = markRayleigh L β θ := by
  let x := fourierMark θ
  have hs : sq L β x < ⊤ := (Auxiliary265.nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top
  change conj (clusterInner L β x (contactOperator L β x) / (phi L β θ : ℂ)) = _
  rw [map_div₀, Complex.conj_ofReal, inner_conj,
    ← contact_symm hL hβ x x (Auxiliary265.isCovariant_fourierMark θ) (Auxiliary265.isCovariant_fourierMark θ) hs hs]
  rfl

private theorem inner_self (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    ‖clusterInner L β f f‖ = n L β f ^ 2 := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun A => ‖f A‖ ^ 2) (fun _ => sq_nonneg _)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  have he : clusterInner L β f f = ((sq L β f).toReal : ℂ) := by
    change _ = ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal : ℂ)
    rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
    congr 1
    funext _ A
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.sq_sqrt ENNReal.toReal_nonneg]

private noncomputable abbrev cut (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (f : Mark) : Mark :=
  fun A => if boundaryOverlapWeight L β A ≤ a then f A else 0

private theorem cut_le (a : ℝ≥0∞) (f : Mark) : sq L β (cut L β a f) ≤ sq L β f := by
  apply volumeBiased_mono'
  intro A
  by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp [cut, h]

private theorem cut_cov (a : ℝ≥0∞) {θ : Freq} {f : Mark} (hf : IsCovariant θ f) :
    IsCovariant θ (cut L β a f) := by
  intro A hA z
  have he : boundaryOverlapWeight L β (z +ᵥ A) = boundaryOverlapWeight L β A := by
    simp only [boundaryOverlapWeight, translationClass_vadd]
  simp only [cut, he, hf A hA z]
  by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp only [h, ite_true, ite_false, mul_zero]

private theorem inner_cut (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) {f g : Mark} (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    clusterInner L β f (cut L β a g) = clusterInner L β (cut L β a f) g := by
  rw [inner_sum hβ hf ((cut_le a g).trans_lt hg), inner_sum hβ ((cut_le a f).trans_lt hf) hg]
  exact tsum_congr fun A => by by_cases h : boundaryOverlapWeight L β A.1 ≤ a <;> simp [cut, h]

private theorem sq_const_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ) (f : Mark) :
    sq L β (fun A => c * f A) = ‖c‖ₑ ^ 2 * sq L β f :=
  nsq_const_mul hβ c f

private theorem sq_neg (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    sq L β (fun A => -f A) = sq L β f := by
  simpa only [neg_one_mul, eNorm_neg, eNorm_one, one_pow, one_mul] using sq_const_mul hβ (-1) f

private theorem inner_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g u : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) (hu : sq L β u < ⊤) :
    clusterInner L β u (fun A => f A - g A) = clusterInner L β u f - clusterInner L β u g := by
  have hn : sq L β (fun A => (-1 : ℂ) * g A) < ⊤ := by
    rw [sq_const_mul hβ, eNorm_neg, eNorm_one, one_pow, one_mul]
    exact hg
  have he : (fun A => f A - g A) = (fun A => f A + (-1 : ℂ) * g A) := by
    funext A
    rw [neg_one_mul, sub_eq_add_neg]
  rw [he, inner_add_right hβ hu.ne hf.ne hn.ne, inner_const_mul_right, neg_one_mul, sub_eq_add_neg]

private theorem conj_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g u : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) (hu : sq L β u < ⊤) :
    clusterInner L β (fun A => f A - g A) u = clusterInner L β f u - clusterInner L β g u := by
  rw [← inner_conj L β u, inner_sub hβ hf hg hu, map_sub, inner_conj, inner_conj]

private theorem sub_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    sq L β (fun A => f A - g A) < ⊤ := by
  have hn : sq L β (fun A => -g A) < ⊤ := (sq_neg hβ g).trans_lt hg
  simpa only [← sub_eq_add_neg] using (n_add hβ hf hn).1

private theorem n_const_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ) (f : Mark) :
    n L β (fun A => c * f A) = ‖c‖ * n L β f := by
  simp only [n, sq_const_mul hβ, eNorm_eq_nnNorm, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, coe_nnNorm, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

private theorem n_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    n L β (fun A => f A - g A) ≤ 2 * (n L β f + n L β g) := by
  have hn : sq L β (fun A => -g A) < ⊤ := (sq_neg hβ g).trans_lt hg
  have he : n L β (fun A => -g A) = n L β g := by rw [n, sq_neg hβ]
  simpa only [he, ← sub_eq_add_neg] using (n_add hβ hf hn).2

private theorem contact_fin (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {f : Mark} (hc : IsCovariant θ f) (hf : sq L β f < ⊤) :
    sq L β (contactOperator L β f) < ⊤ :=
  (contact_sq_le hL hβ f hc hf).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf)

private noncomputable abbrev absMark (f : Mark) : Mark := fun A => (‖f A‖ : ℂ)

private theorem absMark_cov {θ : Freq} {f : Mark} (hf : IsCovariant θ f) : IsCovariant 0 (absMark f) := by
  intro A hA z
  simp only [absMark, hf A hA z, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul,
    fourier_zero_frequency]

private theorem contact_domination (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {f : Mark} (hc : IsCovariant θ f) (hf : sq L β f < ⊤) (A : Shape) :
    ‖contactOperator L β f A.1‖ₑ ≤ ‖contactOperator L β (absMark f) A.1‖ₑ := by
  let g := absMark f
  have he (C : Set Site) : ‖g C‖ₑ = ‖f C‖ₑ := by
    simp [g, ← ofReal_norm, Complex.norm_real]
  have hg : sq L β g < ⊤ := by simpa only [sq, he] using hf
  have hgf := Auxiliary140.energy_finite hβ g hg
  have hgc := Auxiliary140.cov_finset (absMark_cov hc)
  rw [(Auxiliary140.contact_at hL hβ f (Auxiliary140.cov_finset hc) (Auxiliary140.energy_finite hβ f hf) A.1).2.2,
    (Auxiliary140.contact_at hL hβ g hgc hgf A.1).2.2]
  have hp : 0 < flowG L β * chiReal L β * A.1.card :=
    mul_pos (mul_pos (Auxiliary243.flowG_pos hL hβ) (Auxiliary140.chi_pos hβ)) (Nat.cast_pos.mpr A.2.card_pos)
  rw [Auxiliary140.enorm_div_real _ hp, Auxiliary140.enorm_div_real _ hp]
  apply ENNReal.div_le_div_right
  refine (Auxiliary140.norm_row_le hL β f A.1).trans_eq ?_
  have hfinite := Auxiliary93.edge_row_finite hL β A.1 (fun C => ‖g C‖ₑ) (Auxiliary140.normCov hgc)
    (Auxiliary140.mass_norm_finite hβ g hgf)
  simp_rw [he] at hfinite
  rw [Auxiliary140.row, show (fun C : Finset Site => ((Auxiliary93.edge L β A.1 C).toReal : ℂ) * g C) =
    (fun C => (((Auxiliary93.edge L β A.1 C).toReal * ‖f C‖ : ℝ) : ℂ)) by
      funext C; push_cast; rfl, ← Complex.ofReal_tsum]
  simp_rw [← toReal_eNorm (f _), ← ENNReal.toReal_mul]
  rw [← ENNReal.tsum_toReal_eq (fun C => ENNReal.mul_ne_top (Auxiliary93.edge_ne_top hL β _ _) eNorm_ne_top),
    Auxiliary93.enorm_real _ hfinite.ne]

private theorem n_contact_cut (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) {θ : Freq} {v : Mark} (hv : v ∈ clusterHilbert L β θ) :
    sq L β (contactOperator L β (cut L β a v)) ≤
      sq L β (contactOperator L β (cut L β a (absMark v))) := by
  have he : absMark (cut L β a v) = cut L β a (absMark v) := by
    funext A
    by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp [cut, h]
  rw [sq_sum hβ, sq_sum hβ]
  refine tsum_le_tsum fun A => mul_le_mul_right (pow_le_pow_left' ?_ 2) _
  rw [← he]
  exact contact_domination hL hβ (cut_cov a hv.1) ((cut_le a v).trans_lt hv.2) A

private noncomputable abbrev rankRight (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (θ : Freq) (v : Mark) : Mark :=
  fun A => markRayleigh L β θ * markProjection L β θ (cut L β a v) A

private theorem rank_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) (θ : Freq) (v : Mark) : sq L β (rankRight L β a θ v) < ⊤ := by
  change sq L β (fun A => markRayleigh L β θ *
    (clusterInner L β (normalizedMark L β θ) (cut L β a v) * normalizedMark L β θ A)) < ⊤
  rw [sq_const_mul hβ, sq_const_mul hβ]
  exact ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top (by finiteness)
    ((mark_fin hβ θ).trans_lt ENNReal.one_lt_top))

private theorem zero_rayleigh (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    markRayleigh L β 0 = 1 := by
  have hφ : phi L β 0 = 1 := by
    rw [Auxiliary23.phi_eq_tsum hβ 0]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, Complex.one_re, mul_one]
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe]
    exact div_self (Auxiliary140.chi_pos hβ).ne'
  rw [markRayleigh, hφ, Complex.ofReal_one, div_one, volumeBiasedComplex]
  trans (volumeBiasedReal L β (finLift (attachRate L β 1)) : ℂ)
  · rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [Auxiliary75.cluster_finite hβ] with ω hf
    rw [Auxiliary75.mark_zero _ hf ⟨0, mem_cluster_self ω 0⟩]
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    rw [← hs, finLift_coe, Auxiliary75.contact_zero hL hβ]
    simp
  · rw [(marked_attachment_means hL hβ).2.2, Complex.ofReal_one]

private theorem zero_rank_norm (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) {v : Mark} (hv : sq L β v < ⊤) :
    n L β (rankRight L β a 0 v) ≤ n L β v := by
  have hr := zero_rayleigh hL hβ
  have hu := mark_fin hβ (0 : Freq)
  have huf := hu.trans_lt ENNReal.one_lt_top
  have hu1 : n L β (normalizedMark L β 0) ≤ 1 := by
    unfold n
    rw [Real.sqrt_le_one]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
  change n L β (fun A => markRayleigh L β 0 *
    (clusterInner L β (normalizedMark L β 0) (cut L β a v) * normalizedMark L β 0 A)) ≤ _
  rw [n_const_mul hβ, n_const_mul hβ, hr, norm_one, one_mul]
  calc
    _ ≤ (n L β (normalizedMark L β 0) * n L β (cut L β a v)) * n L β (normalizedMark L β 0) :=
      mul_le_mul_of_nonneg_right (cs hβ huf ((cut_le a v).trans_lt hv)) (Real.sqrt_nonneg _)
    _ ≤ (1 * n L β v) * 1 := by
      gcongr
      exact n_mono hv (cut_le a v)
    _ = _ := by simp

private theorem uniform_contact (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {a : ℝ≥0∞} {c e : ℝ} (hc : 0 ≤ c) (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (hzero : ∀ v ∈ clusterHilbert L β 0,
      sq L β (fun A => contactOperator L β (cut L β a v) A - rankRight L β a 0 v A) ≤
        ENNReal.ofReal ((c * e) ^ 2) * sq L β v)
    {θ : Freq} {v : Mark} (hv : v ∈ clusterHilbert L β θ) :
    n L β (contactOperator L β (cut L β a v)) ≤ 2 * (c + 1) * n L β v := by
  let g := absMark v
  have heq : sq L β g = sq L β v := by
    simp [g, sq, ← ofReal_norm, Complex.norm_real]
  have hg : g ∈ clusterHilbert L β 0 := by
    refine ⟨absMark_cov hv.1, ?_⟩
    change sq L β g < ⊤
    rw [heq]
    exact hv.2
  let T := contactOperator L β (cut L β a g)
  let R := rankRight L β a 0 g
  have hh := nsq_le_mul (mul_nonneg hc he₀) hg.2 (hzero g hg)
  have hr := zero_rank_norm hL hβ a hg.2
  have ha := n_add hβ hh.1 (rank_fin hβ a 0 g)
  have hsplit : (fun A => (T A - R A) + R A) = T := funext fun A => sub_add_cancel _ _
  rw [hsplit] at ha
  have hK : c * e ≤ c := by simpa using mul_le_mul_of_nonneg_left he₁ hc
  calc
    _ ≤ n L β T := n_mono ha.1 (n_contact_cut hL hβ a hv)
    _ ≤ 2 * (n L β (fun A => T A - R A) + n L β R) := ha.2
    _ ≤ 2 * (c * n L β g + n L β g) := by
      gcongr
      exact hh.2.trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
    _ = _ := by rw [show n L β g = n L β v from congrArg (fun x : ℝ≥0∞ => Real.sqrt x.toReal) heq]; ring

private theorem product_compression (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {a : ℝ≥0∞} {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e)
    (hT : ∀ {θ : Freq} (w : Mark), w ∈ clusterHilbert L β θ →
      n L β (contactOperator L β (cut L β a w)) ≤ D * n L β w)
    {θ₁ θ₂ : Freq}
    (hE₁ : ∀ w ∈ clusterHilbert L β θ₁,
      sq L β (fun A => contactOperator L β (cut L β a w) A - rankRight L β a θ₁ w A) ≤
        ENNReal.ofReal (e ^ 2) * sq L β w)
    (hE₂ : ∀ w ∈ clusterHilbert L β θ₂,
      sq L β (fun A => contactOperator L β (cut L β a w) A - rankRight L β a θ₂ w A) ≤
        ENNReal.ofReal (e ^ 2) * sq L β w)
    {E : ℝ} (hE : 0 ≤ E) (heE : e ≤ E)
    {f v : Mark} {b : ℝ≥0} (hf : ∀ A : Shape, ‖f A.1‖ ≤ b)
    (hfc : IsCovariant (θ₁ - θ₂) f) (hv : v ∈ clusterHilbert L β θ₂) :
    let P := cut L β a (contactOperator L β (fun A =>
      f A * contactOperator L β (cut L β a v) A))
    let s := markRayleigh L β θ₁ * markRayleigh L β θ₂ *
      clusterInner L β (normalizedMark L β θ₁) (fun A => f A * normalizedMark L β θ₂ A)
    let R := fun A => s * cut L β a (normalizedMark L β θ₁) A *
      clusterInner L β (cut L β a (normalizedMark L β θ₂)) v
    sq L β (fun A => P A - R A) ≤
      ENNReal.ofReal (((D + 2 * (D + E)) * b * e) ^ 2) * sq L β v := by
  let Q := cut L β a
  let W (w : Mark) := contactOperator L β (Q w)
  let S (θ : Freq) := rankRight L β a θ
  let u := normalizedMark L β
  let r := markRayleigh L β
  let M (w : Mark) : Mark := fun A => f A * w A
  intro P s R
  have hW {θ : Freq} {w : Mark} (hw : w ∈ clusterHilbert L β θ) :
      W w ∈ clusterHilbert L β θ := by
    have hq : sq L β (Q w) < ⊤ := (cut_le a w).trans_lt hw.2
    exact ⟨contact_covariant hL hβ _ (cut_cov a hw.1) hq,
      contact_fin hL hβ (cut_cov a hw.1) hq⟩
  have hM {w : Mark} (hw : sq L β w < ⊤) := nsq_le_mul b.coe_nonneg hw
    (size_bound hβ b.coe_nonneg hf (g := w))
  have hnorm {θ : Freq} {w : Mark} (hw : w ∈ clusterHilbert L β θ)
      (hh : sq L β (fun A => W w A - S θ w A) ≤ ENNReal.ofReal (e ^ 2) * sq L β w) :
      n L β (S θ w) ≤ 2 * (D + E) * n L β w := by
    have hew := nsq_le_mul he hw.2 hh
    have hs := n_sub hβ (hW hw).2 hew.1
    have heq : (fun A => W w A - (W w A - S θ w A)) = S θ w :=
      funext fun A => sub_sub_cancel _ _
    rw [heq] at hs
    calc
      _ ≤ 2 * (n L β (W w) + n L β (fun A => W w A - S θ w A)) := hs
      _ ≤ 2 * (D * n L β w + E * n L β w) := by
        gcongr
        · exact hT w hw
        · exact hew.2.trans (mul_le_mul_of_nonneg_right heE (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hMw : M (W v) ∈ clusterHilbert L β θ₁ :=
    ⟨cov_prod hfc (hW hv).1, (hM (hW hv).2).1⟩
  have hP0 : contactOperator L β (M (W v)) ∈ clusterHilbert L β θ₁ :=
    ⟨contact_covariant hL hβ _ hMw.1 hMw.2, contact_fin hL hβ hMw.1 hMw.2⟩
  have hP : P ∈ clusterHilbert L β θ₁ := ⟨cut_cov a hP0.1, (cut_le a _).trans_lt hP0.2⟩
  let z := M (S θ₂ v)
  have hz : sq L β z < ⊤ := (hM (rank_fin hβ a θ₂ v)).1
  have hrank : R = Q (fun A => (r θ₁ * clusterInner L β (u θ₁) z) * u θ₁ A) := by
    have hz' : z = fun A => (r θ₂ * clusterInner L β (u θ₂) (Q v)) * M (u θ₂) A := by
      funext A
      dsimp only [z, S, rankRight, markProjection, M, u, r, Q]
      ring
    funext A
    rw [hz', inner_const_mul_right, inner_cut hβ a ((mark_fin hβ θ₂).trans_lt ENNReal.one_lt_top) hv.2]
    dsimp only [R, s, Q, cut]
    split <;> ring
  have hu1 := (mark_fin hβ θ₁).trans_lt ENNReal.one_lt_top
  have hR0 : sq L β (fun A => (r θ₁ * clusterInner L β (u θ₁) z) * u θ₁ A) < ⊤ := by
    rw [sq_const_mul hβ]
    exact ENNReal.mul_lt_top (by finiteness) hu1
  have hR : R ∈ clusterHilbert L β θ₁ := by
    rw [hrank]
    exact ⟨cut_cov a (cov_mul _ (mark_cov θ₁)), (cut_le a _).trans_lt hR0⟩
  let w : Mark := fun A => P A - R A
  have hw : w ∈ clusterHilbert L β θ₁ := ⟨cov_sub hP.1 hR.1, sub_finite hβ hP.2 hR.2⟩
  have hQw := (cut_le a w).trans_lt hw.2
  have hpairP : clusterInner L β w P = clusterInner L β (W w) (M (W v)) := by
    change clusterInner L β w (Q (contactOperator L β (M (W v)))) = _
    rw [inner_cut hβ a hw.2 hP0.2, contact_symm hL hβ _ _ (cut_cov a hw.1) hMw.1 hQw hMw.2]
  have hpairR : clusterInner L β w R = clusterInner L β (S θ₁ w) z := by
    rw [hrank, inner_cut hβ a hw.2 hR0, inner_const_mul_right]
    change _ = clusterInner L β
      (fun A => r θ₁ * (clusterInner L β (u θ₁) (Q w) * u θ₁ A)) z
    rw [inner_const_mul_left, inner_const_mul_left, inner_conj, rayleigh_conj hL hβ]
    ring
  have hsplit : clusterInner L β w w =
      clusterInner L β (fun A => W w A - S θ₁ w A) (M (W v)) +
        clusterInner L β (S θ₁ w) (M (fun A => W v A - S θ₂ v A)) := by
    have hmul : M (fun A => W v A - S θ₂ v A) = fun A => M (W v) A - z A :=
      funext fun A => mul_sub _ _ _
    change clusterInner L β w (fun A => P A - R A) = _
    rw [inner_sub hβ hP.2 hR.2 hw.2, hpairP, hpairR, hmul,
      conj_sub hβ (hW hw).2 (rank_fin hβ a θ₁ w) hMw.2,
      inner_sub hβ hMw.2 hz (rank_fin hβ a θ₁ w)]
    ring
  have hwE := nsq_le_mul he hw.2 (hE₁ w hw)
  have hvE := nsq_le_mul he hv.2 (hE₂ v hv)
  have hMvE := hM hvE.1
  have hbound : n L β w ^ 2 ≤ ((D + 2 * (D + E)) * b * e * n L β v) * n L β w := by
    rw [← inner_self hβ w, hsplit]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (e * n L β w) * (b * (D * n L β v)) +
          (2 * (D + E) * n L β w) * (b * (e * n L β v)) := by
        apply add_le_add
        · refine (cs hβ hwE.1 hMw.2).trans (mul_le_mul hwE.2 ?_ (Real.sqrt_nonneg _) (by positivity))
          exact (hM (hW hv).2).2.trans (mul_le_mul_of_nonneg_left (hT v hv) b.coe_nonneg)
        · refine (cs hβ (rank_fin hβ a θ₁ w) hMvE.1).trans (mul_le_mul
            (hnorm hw (hE₁ w hw)) ?_ (Real.sqrt_nonneg _) (by positivity))
          exact hMvE.2.trans (mul_le_mul_of_nonneg_left hvE.2 b.coe_nonneg)
      _ = _ := by ring
  apply sq_le_of_n_le hw.2 hv.2
  rcases (Real.sqrt_nonneg (sq L β w).toReal).eq_or_lt with h | h
  · exact h.symm.le.trans (by positivity)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hbound) h

end Auxiliary1208

end Z6

end
