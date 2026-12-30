module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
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

namespace Auxiliary2975.CompressedTwoFrequencyMarkedKernel

open Auxiliary1208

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
  simpa only [n, Real.sqrt_eq_rpow, Auxiliary265.nsq, Auxiliary1208.sq, eNorm_eq_nnNorm] using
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
  have hg : sq L β g < ⊤ := by simpa only [Auxiliary1208.sq, he] using hf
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
    simp [g, Auxiliary1208.sq, ← ofReal_norm, Complex.norm_real]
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

end Auxiliary2975.CompressedTwoFrequencyMarkedKernel

open Auxiliary1208 Auxiliary2975.CompressedTwoFrequencyMarkedKernel in
/-- cyc:compressed-block -/
theorem compressed_two_frequency_marked_kernel_of_inputs
    (h_good_shape_orthogonal_contact_contraction : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let _u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ, (∀ A, ¬ good A → v A = 0) →
          let perp := fun A => v A - markProjection L β θ v A
          let bd := fun A => T (T v) A - markedBlock L β (fun _ _ _ _ => 1) v A
          Integrable (fun ω => let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (v A) * bd A) (percolationMeasure L β) ∧
          ‖clusterInner L β v bd‖ₑ ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ)) * sq v ∧
          sq (T perp) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) * sq perp +
            volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖perp A‖ₑ ^ 2))
    (h_positive_two_contact_kernel_and_boundary : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C)
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C₀ * b) ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v := by
  have _hscalar := h_scalar_fourier_profile_comparison
  obtain ⟨τ₁, hτ₁, hg⟩ := h_good_shape_orthogonal_contact_contraction Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, hp⟩ := h_positive_two_contact_kernel_and_boundary Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, Lc, hc⟩ := hg τe hτe (hle.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Lb, hb⟩ := hp τe hτe (hle.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ll, hLl, hl⟩ := Auxiliary265.exists_entryJ_small c₀ 1 one_pos
  let D := 2 * (C + 1)
  let J := (D + 2 * (D + C)) * C
  let C' := 2 * (J + 1) + C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hC' : C ≤ C' := by dsimp [C']; linarith
  refine ⟨C', hC.trans_le hC', max Ll (max Lc Lb), ?_⟩
  intro L hL T hS β hβ hstart hstop
  have hH := hS.1
  have hL₁ : 1 ≤ L := by omega
  have hw := Auxiliary269.lambda_le_of_stopped hL₁ hH hβ hstart hstop
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith [hw.1]) (by simpa using hβ)
  have hd₁ : d ≤ 1 := hw.2.trans (hl L (by omega))
  let a := ENNReal.ofReal (d ^ (1 / 100 : ℝ))
  let e := d ^ (1 / 576 : ℝ)
  let near (θ : Auxiliary1208.Freq) := torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-1 / 128 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he₁ : e ≤ 1 := Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hep : e ^ 2 = d ^ (1 / 288 : ℝ) := by
    rw [show e ^ 2 = e ^ (2 : ℝ) from (Real.rpow_natCast e 2).symm, ← Real.rpow_mul hd.le]
    norm_num
  have ha : a ≤ ENNReal.ofReal e :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num))
  have hnear0 : near 0 := by
    simp only [near, torusFreqNorm, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_mul]
    positivity
  have hE (θ : Freq) (ht : near θ) (v : Mark) (hv : v ∈ clusterHilbert L β θ) :
      sq L β (fun A => contactOperator L β (cut L β a v) A - rankRight L β a θ v A) ≤
        ENNReal.ofReal ((C * e) ^ 2) * sq L β v := by
    rw [mul_pow, hep]
    exact (hc L (by omega) T hS β hβ hstart hstop).1 θ ht v hv
  have hW {θ : Freq} (v : Mark) (hv : v ∈ clusterHilbert L β θ) :
      n L β (contactOperator L β (cut L β a v)) ≤ D * n L β v :=
    uniform_contact hL₁ hβ hC.le he he₁ (hE 0 hnear0) hv
  constructor
  · intro θ ht v hv
    apply (hE θ ht v hv).trans
    rw [mul_pow, hep]
    gcongr
  · intro θ₁ θ₂ ht₁ ht₂ f b hfc hf v hv
    let Q := cut L β a
    let u := normalizedMark L β
    let r := markRayleigh L β
    let B (g : Mark) := Q (markedBlock L β (fun _ E _ _ => f E) (Q g))
    let P (g : Mark) := Q (contactOperator L β (fun A =>
      f A * contactOperator L β (Q g) A))
    let R (g : Mark) : Mark := fun A =>
      r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun E => f E * u θ₂ E) * Q (u θ₁) A *
        clusterInner L β (Q (u θ₂)) g
    change sq L β (fun A => B v A - R v A) ≤
      ENNReal.ofReal ((C' * b) ^ 2 * d ^ (1 / 288 : ℝ)) * sq L β v
    obtain ⟨_, _, hsym, hrow, _, _, hkernel⟩ := hb L (by omega) T hS β hβ hstart hstop
    have hf' (A : Shape) : ‖f A.1‖ ≤ b := hf A.1 A.2
    have hbounded (w : Mark) (hw : w ∈ clusterHilbert L β θ₂) (m : ℝ≥0)
        (hwm : ∀ A : Shape, ‖Q w A.1‖ ≤ m) :
        sq L β (fun A => B w A - R w A) ≤
          ENNReal.ofReal ((C' * b * e) ^ 2) * sq L β w := by
      obtain ⟨hdom, hid⟩ := hkernel θ₁ θ₂ f (Q w) b m (fun A => ⟨hf' A, hwm A⟩) hfc
        (cut_cov a hw.1)
      let Y : Mark := fun A => B w A - P w A
      have hy : sq L β Y ≤ ((b : ℝ≥0∞) * a) ^ 2 * sq L β w := by
        refine boundary_sq hβ a b _ _ w Y
          (fun A C => congrArg Complex.re (hsym A C).2.2) (fun A C => (hdom A C).2.2) hrow ?_
        intro A
        dsimp only [Y, B, P, Q, cut]
        by_cases hg : boundaryOverlapWeight L β A.1 ≤ a
        · simp only [hg, ite_true]
          rw [(hid A).2]
          ring
        · simp [hg]
      have hy' : sq L β Y ≤ ENNReal.ofReal (((b : ℝ) * e) ^ 2) * sq L β w := by
        refine hy.trans ?_
        rw [ENNReal.ofReal_pow (mul_nonneg b.coe_nonneg he), ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        gcongr
      have hpr := product_compression hL₁ hβ (a := a) hD (mul_nonneg hC.le he) hW
        (hE θ₁ ht₁) (hE θ₂ ht₂) hC.le (by simpa using mul_le_mul_of_nonneg_left he₁ hC.le)
        hf' hfc hw
      have hp : sq L β (fun A => P w A - R w A) ≤ ENNReal.ofReal ((J * b * e) ^ 2) * sq L β w := by
        refine hpr.trans_eq ?_
        dsimp [J]
        congr 3
        ring
      obtain ⟨hyf, hyn⟩ := nsq_le_mul (mul_nonneg b.coe_nonneg he) hw.2 hy'
      obtain ⟨hpf, hpn⟩ := nsq_le_mul (by positivity : 0 ≤ J * b * e) hw.2 hp
      have hsplit : (fun A => Y A + (P w A - R w A)) = fun A => B w A - R w A := by
        funext A
        dsimp [Y]
        ring
      have hadd := n_add hβ hyf hpf
      rw [hsplit] at hadd
      apply sq_le_of_n_le hadd.1 hw.2
      calc
        _ ≤ 2 * (b * e * n L β w + J * b * e * n L β w) :=
          hadd.2.trans (mul_le_mul_of_nonneg_left (add_le_add hyn hpn) (by norm_num))
        _ = (2 * (J + 1) * b * e) * n L β w := by ring
        _ ≤ _ := by
          gcongr
          dsimp [C']
          linarith
    have hclip (k : ℕ) : sq L β (clip k v) ≤ sq L β v := by
      apply Auxiliary265.volumeBiased_mono'
      intro A
      apply pow_le_pow_left' _ 2
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (clip_le k v A)
    have hQc (k : ℕ) : Q (clip k v) = clip k (Q v) := by
      funext A
      by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp only [Q, cut, clip_apply, h, ite_true, ite_false, norm_zero, Nat.cast_nonneg]
    have hQv : sq L β (Q v) < ⊤ := (cut_le a v).trans_lt hv.2
    rw [← hep, ← mul_pow]
    apply sq_limit hβ (v := fun k A => B (clip k v) A - R (clip k v) A)
    · intro A _
      have hBl : Tendsto (fun k => B (clip k v) A.1) atTop (𝓝 (B v A.1)) := by
        change Tendsto (fun k => if boundaryOverlapWeight L β A.1 ≤ a then
          markedBlock L β (fun _ E _ _ => f E) (Q (clip k v)) A.1 else 0) atTop
          (𝓝 (if boundaryOverlapWeight L β A.1 ≤ a then
            markedBlock L β (fun _ E _ _ => f E) (Q v) A.1 else 0))
        by_cases h : boundaryOverlapWeight L β A.1 ≤ a
        · simp only [h, ite_true, hQc]
          exact block_clip_tendsto hL₁ hβ hf' (cut_cov a hv.1) hQv A
        · simp [h]
      have hRl : Tendsto (fun k => R (clip k v) A.1) atTop (𝓝 (R v A.1)) :=
        tendsto_const_nhds.mul (clip_inner hβ
          ((cut_le a (u θ₂)).trans_lt ((mark_fin hβ θ₂).trans_lt ENNReal.one_lt_top)) hv.2)
      exact hBl.sub hRl
    · intro k
      refine (hbounded (clip k v) ⟨clip_cov hv.1 k, (hclip k).trans_lt hv.2⟩ (k : ℝ≥0) ?_).trans ?_
      · intro A
        by_cases h : boundaryOverlapWeight L β A.1 ≤ a
        · simpa [Q, cut, h] using clip_bound k v A.1
        · simp [Q, cut, h]
      · exact mul_le_mul_right (hclip k) _

end Z6

end
