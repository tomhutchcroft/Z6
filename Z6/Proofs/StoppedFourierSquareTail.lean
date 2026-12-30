module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.AlternatingKernelRayleighError
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EvenKernelFourVertexTest
import all Z6.Proofs.StoppedFourierSquareSublevel

/-!
# High-frequency tail of the stopped Fourier square

The weighted Fourier transform decreases above the boundary threshold. We control the
complementary sublevel set at the final intensity.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary436

variable {L : ℕ} {b : ℝ≥0} {k : UnitAddTorus (Fin 6)}

-- Test the operator norm on the normalized Fourier mark and undo the normalization.
private theorem block_re_le (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hp : 0 < phi L b k)
    (hop : F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 100) :
    (clusterInner L b (fourierMark k)
      (markedBlock L b (fun _ _ _ _ => 1) (fourierMark k))).re ≤ phi L b k / 100 := by
  let u := normalizedMark L b k
  let B := markedBlock L b (fun _ _ _ _ => 1)
  have hu : Auxiliary265.nsq L b u = 1 := Auxiliary265.nsq_normalizedMark hb k hp
  have hn : Auxiliary265.nsq L b u ^ (1 / 2 : ℝ) ≤ 1 := by rw [hu, ENNReal.one_rpow]
  have hBu : Auxiliary265.nsq L b (B u) ^ (1 / 2 : ℝ) ≤ 1 / 100 :=
    (le_iSup₂_of_le (⟨u, Auxiliary265.normalizedMark_mem hb k hp⟩ : clusterHilbert L b k)
      hn le_rfl).trans hop
  have hfin : Auxiliary265.nsq L b (B u) ≠ ⊤ := by
    intro he
    rw [he, ENNReal.top_rpow_of_pos (by norm_num)] at hBu
    norm_num at hBu
  have hpair : (clusterInner L b u (B u)).re ≤ 1 / 100 := by
    refine (Complex.re_le_norm _).trans ((Auxiliary265.norm_inner_le hb
      (show Auxiliary265.nsq L b u ≠ ⊤ by rw [hu]; exact ENNReal.one_ne_top) hfin).trans ?_)
    rw [hu, ENNReal.toReal_one, Real.one_rpow, one_mul, ENNReal.toReal_rpow]
    simpa using ENNReal.toReal_mono (by norm_num) hBu
  have hs := Real.sqrt_pos.mpr hp
  have hx : fourierMark k = fun A => (Real.sqrt (phi L b k) : ℂ) * u A := by
    funext A
    simp only [u, Auxiliary265.normalizedMark_eq, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  rw [hx, Auxiliary265.markedBlock_const_mul, Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
    Complex.re_ofReal_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hpair hp.le

-- The maximum of the weighted transform cannot lie to the right of the
-- initial point if its terminal value is above the threshold.
private theorem decay {a b m : ℝ} {f t : ℝ → ℝ} (hab : a ≤ b)
    (hm : 0 ≤ m) (hb : m < f b)
    (ht : ∀ x ∈ Set.Icc a b, t x ≤ t b)
    (hdt : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ t x)
    (hdf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hslope : ∀ x ∈ Set.Icc a b, m < f x →
      deriv f x < -(5 / 6) * deriv t x * f x) :
    f b ≤ Real.exp (-(5 / 6) * (t b - t a)) * f a := by
  let w (x : ℝ) := 5 / 6 * (t x - t b)
  let F (x : ℝ) := Real.exp (w x) * f x
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt F
      (Real.exp (w x) * (5 / 6 * deriv t x) * f x + Real.exp (w x) * deriv f x) x :=
    (((((hdt x hx).hasDerivAt.sub_const (t b)).const_mul (5 / 6)).exp).mul
      (hdf x hx).hasDerivAt)
  have hc : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hc
  have htop : f b ≤ F x := by simpa [F, w] using hmax (Set.right_mem_Icc.mpr hab)
  rcases hx.1.eq_or_lt with he | hax
  · rw [← he] at htop
    rw [show -(5 / 6 : ℝ) * (t b - t a) = w a by unfold w; ring]
    exact htop
  have hfx : m < f x := by
    by_contra! h
    have hw : Real.exp (w x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (ht x hx)))
    exact (hb.trans_le htop).not_ge ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hm hw))
  have hnonneg := ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hd x hx)).1
    (show ∀ᶠ y in 𝓝[<] x, 0 ≤ slope F x y from by
      filter_upwards [Ioo_mem_nhdsLT hax] with y hy
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hy.1.le, hy.2.le.trans hx.2⟩))
        (sub_nonpos.mpr hy.2.le))
  linarith only [hnonneg, mul_lt_mul_of_pos_left (hslope x hx hfx) (Real.exp_pos (w x))]

private theorem clock_pos (hL : 1 ≤ L) (h0 : 0 < (b : ℝ))
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < deriv (flowTime L) (b : ℝ) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h0), derivWithin_flowTime h0.le hb']
  exact mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hb')

-- The provisional rates apply all the way back to half the entry time.
-- Differentiate twice log V minus log λ, avoiding any need for a separate
-- differentiability assumption on S.
private theorem scale_slope (hL : 1 ≤ L) (h0 : 0 < (b : ℝ))
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {δ : ℝ} (hδ : δ ≤ 1e-5)
    (hv : |vRate L b / flowLambda L b + 6| ≤ δ)
    (hd : |timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 + 21 / 2| ≤ δ) :
    deriv (fun x => 2 * Real.log (flowV L x) - Real.log (flowLambda L x)) b < 0 := by
  have ht := clock_pos hL h0 hb
  have hl := flowLambda_pos hL h0 (by simpa using hb)
  unfold vRate at hv
  unfold timeDeriv at hv hd
  simp only [derivWithin_of_mem_nhds (Ici_mem_nhds h0)] at hv hd
  have hv' := (div_lt_iff₀ ht).mp ((div_lt_iff₀ hl).mp
    (show deriv (fun x => Real.log (flowV L x)) b / deriv (flowTime L) b / flowLambda L b < -5.9
      by linarith only [(abs_le.mp hv).2, hδ]))
  have hd' := (div_lt_iff₀ ht).mp ((div_lt_iff₀ (sq_pos_of_pos hl)).mp
    (show deriv (flowLambda L) b / deriv (flowTime L) b / flowLambda L b ^ 2 < 0
      by linarith only [(abs_le.mp hd).2, hδ]))
  have hV := (differentiableAt_of_deriv_ne_zero
    (hv'.trans (by linarith only [mul_pos hl ht])).ne).hasDerivAt
  have hD := (differentiableAt_of_deriv_ne_zero (show deriv (flowLambda L) b < 0 by
    simpa only [zero_mul] using hd').ne).hasDerivAt
  refine lt_of_eq_of_lt ((hV.const_mul 2).sub (hD.log hl.ne')).deriv ?_
  rw [sub_neg, lt_div_iff₀ hl]
  have hlo := (lt_div_iff₀ ht).mp ((lt_div_iff₀ (sq_pos_of_pos hl)).mp
    (show -11 < deriv (flowLambda L) b / deriv (flowTime L) b / flowLambda L b ^ 2
      by linarith only [(abs_le.mp hd).1, hδ]))
  linarith only [mul_lt_mul_of_pos_right hv' hl, hlo, mul_pos (sq_pos_of_pos hl) ht]

private theorem scale_mono {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : 0 < (s : ℝ))
    {δ M T : ℝ} (hp : ProvisionalBounds L δ M (entryS0 L / 2) T)
    (hstart : entryS0 L / 2 ≤ flowTime L s) (hend : flowTime L t ≤ T) :
    flowS L t ≤ flowS L s := by
  let F (x : ℝ) := 2 * Real.log (flowV L x) - Real.log (flowLambda L x)
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hd (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) : deriv F x < 0 := by
    have hx₀ := hs.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
    obtain ⟨_, hv, hd, _⟩ := hp.2.2.2 x hx₀.le hxc
      (hstart.trans (Auxiliary269.flowTime_mono_real s.coe_nonneg hx.1 hxc))
      ((Auxiliary269.flowTime_mono_real hx₀.le hx.2 ht').trans hend)
    let y : ℝ≥0 := ⟨x, hx₀.le⟩
    have hy : (y : ℝ≥0∞) < criticalIntensity L := by rwa [← ENNReal.ofReal_coe_nnreal]
    exact scale_slope (b := y) hL hx₀ hy hp.2.1 hv hd
  have hdiff x hx := differentiableAt_of_deriv_ne_zero (hd x hx).ne
  have ha : AntitoneOn F (Set.Icc (s : ℝ) t) := antitoneOn_of_deriv_nonpos
    (convex_Icc ..) (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).le)
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  have he (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x < criticalIntensity L) :
      F x = 3 * Real.log (flowS L x) - Real.log continuumC4 := by
    have hv := flowV_pos hxc
    have hS := flowS_pos hL hx hxc
    unfold F flowLambda
    rw [Real.log_mul hc.ne' (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsc := (ENNReal.ofReal_le_ofReal (show (s : ℝ) ≤ t from hst)).trans_lt ht'
  have h := ha (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  have ht₀ := hs.trans_le (show (s : ℝ) ≤ t from hst)
  rw [he _ ht₀ ht', he _ hs hsc] at h
  exact (Real.log_le_log_iff (flowS_pos hL ht₀ ht') (flowS_pos hL hs hsc)).mp (by linarith)

private theorem length_bound {t : ℝ≥0} {h : ℝ}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hs : flowS L t ≤ flowS L b) (hh : flowTime L t - flowTime L b ≤ h) :
    corrLength L t ≤ Real.exp (h / 2) * corrLength L b := by
  have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have htc : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hχ := Real.exp_le_exp.mpr hh
  rw [Real.exp_sub, exp_flowTime htc, exp_flowTime hbc] at hχ
  have hs' := (div_le_iff₀ (chiReal_pos htc)).mp hs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (corrLength_nonneg _ _))
  rw [mul_pow, corrLength_sq, corrLength_sq, sq (Real.exp _), ← Real.exp_add, add_halves]
  refine hs'.trans ?_
  rw [flowS, div_mul_eq_mul_div, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right hχ (by rw [← corrLength_sq]; positivity)

-- Forget the overlap factor. The two exterior sums are identical and each
-- is bounded by the middle volume times the susceptibility.
private theorem boundary_le (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    boundaryMass L b ≤ ENNReal.ofReal ((flowG L b ^ 2)⁻¹) := by
  let χ := susceptibility L b
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  have hraw : (∑' p, Auxiliary93.raw L b p) ≤ χ ^ 3 := by
    rw [tsum_prod']
    calc
      _ ≤ ∑' C, Auxiliary93.rootedMass L b C * χ ^ 2 := by
        refine tsum_le_tsum fun C => ?_
        rw [tsum_prod']
        simp only [Auxiliary93.raw, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [mul_assoc, ← sq]
        refine (mul_le_mul_right (pow_le_pow_left' (Auxiliary93.edge_row_le hL b C) 2) _).trans_eq ?_
        by_cases hc : C.card = 0
        · simp [Auxiliary93.rootedMass, hc]
        have hc' : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
        rw [mul_pow, sq (C.card : ℝ≥0∞), ← mul_assoc, ← mul_assoc,
          ENNReal.div_mul_cancel hc' (ENNReal.natCast_ne_top _)]
        rfl
      _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary93.root_mass_total hb]; unfold χ; ring
  have hμ : boundaryMass L b ≤ boundaryMeasure L b Set.univ := by
    unfold boundaryMass
    refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun q =>
      ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le)).trans_eq ?_
    rw [lintegral_const, one_mul]
  refine hμ.trans ?_
  rw [Auxiliary93.boundary_atoms hb, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, div_eq_mul_inv, ENNReal.tsum_mul_right]
  refine (mul_le_mul_left hraw _).trans_eq ?_
  have he : ENNReal.ofReal (chiReal L b) = χ := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [← div_eq_mul_inv, ← he, ← ENNReal.ofReal_pow hχ.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

open scoped Pointwise in
private theorem rayleigh_small (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hp : 0 < phi L b k)
    (hop : F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 100)
    (hN : Auxiliary265.nsq L b (contactOperator L b (fourierMark k)) < ⊤)
    (he : 100 * (boundaryMass L b).toReal < phi L b k)
    (hd : let X := fourierMark k
          let D := contactOperator L b (contactOperator L b X) -
            markedBlock L b (fun _ _ _ _ => 1) X
          Integrable (fun q => conj (X q.1) * D q.1) (rootedLaw L b) ∧
          ‖clusterInner L b X D‖ ≤ (boundaryMass L b).toReal) :
    ‖markRayleigh L b k‖ < 1 / 6 := by
  let X := fourierMark k
  let B := markedBlock L b (fun _ _ _ _ => 1)
  let T := contactOperator L b
  let D := T (T X) - B X
  have hX : ∀ A, ‖X A‖ ≤ 1 := Auxiliary265.norm_fourierMark_le k
  have hT := Auxiliary417.contactOperator_bound' hL hb X hX
  have hT2 := Auxiliary417.contactOperator_bound' hL hb (T X) hT
  have hcov : IsCovariant k (T X) := by
    intro A _ z
    have hs : (z +ᵥ A) = (· + z) '' A := by
      ext x
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    rw [hs]
    exact Auxiliary417.contactOperator_fourierMark_cov hL hb k z A
  have hi : Integrable (fun q => conj (X q.1) * B X q.1) (rootedLaw L b) := by
    refine ((rootedPairIntegrable hb hX hT2).sub hd.1).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply, X, T, B]
    ring
  have hsum : (fun A => B X A + D A) = T (T X) := by
    funext A
    exact add_sub_cancel (B X A) (T (T X) A)
  have hadd := pairing_add_right hb X (B X) D hi hd.1
  have hpair : clusterInner L b X (T (T X)) = (Auxiliary265.nsq L b (T X)).toReal :=
    (contact_pairing hL hb (Auxiliary265.isCovariant_fourierMark k) hcov hX hT).trans (pairing_self hb _)
  rw [hsum, hpair] at hadd
  have hsq := Auxiliary265.rayleigh_sq_mul_le hb k hN.ne
  change _ ≤ (Auxiliary265.nsq L b (T X)).toReal at hsq
  have hreal := congrArg Complex.re hadd
  rw [Complex.ofReal_re, Complex.add_re] at hreal
  have herr : (clusterInner L b X D).re ≤ (boundaryMass L b).toReal :=
    (Complex.re_le_norm _).trans hd.2
  have hB : (clusterInner L b X (B X)).re ≤ phi L b k / 100 := block_re_le hb hp hop
  have hsmall : ‖markRayleigh L b k‖ ^ 2 < (1 / 6 : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hreal, herr, hB, hsq, he, hp]) hp.le
  nlinarith only [hsmall, norm_nonneg (markRayleigh L b k)]

private theorem phi_slope (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 0 < (b : ℝ)) (hp : 0 < phi L b k) (hr : ‖markRayleigh L b k‖ < 1 / 6)
    (hflow : timeDeriv L (fun x => phi L x.toNNReal k) b =
      (markRayleigh L b k * (phi L b k : ℂ)).re - phi L b k) :
    deriv (fun x : ℝ => phi L x.toNNReal k) b <
      -(5 / 6) * deriv (flowTime L) b * phi L b k := by
  have ht := clock_pos hL hb₀ hb
  unfold timeDeriv at hflow
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hb₀), derivWithin_of_mem_nhds (Ici_mem_nhds hb₀),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hflow
  have h := mul_lt_mul_of_pos_right ((Complex.re_le_norm _).trans_lt hr) hp
  rw [(div_eq_iff ht.ne').mp hflow]
  linarith only [mul_lt_mul_of_pos_right h ht]

-- The exponent from the volume element is 3h, leaving -h/3 after decay.
private theorem scale_cost {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ Real.exp (h / 2) * b) :
    a ^ 6 * Real.exp (-(5 / 6) * h) ^ 4 ≤ Real.exp (-h / 3) * b ^ 6 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 6) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  ring_nf

private theorem integral_decay {s t : ℝ≥0} {h Q : ℝ} {S : Set (UnitAddTorus (Fin 6))}
    (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : corrLength L t ≤ Real.exp (h / 2) * corrLength L s)
    (hQ : Integrable (fun k => phi L s k ^ 4) (nuMeasure L s) ∧
      (∫ k, phi L s k ^ 4 ∂nuMeasure L s) ≤ Q)
    (hd : ∀ k ∈ S, phi L t k ≤ Real.exp (-(5 / 6) * h) * phi L s k) :
    (∫⁻ k in S, ENNReal.ofReal (phi L t k ^ 4) ∂nuMeasure L t) ≤
      ENNReal.ofReal (Real.exp (-h / 3) * Q) := by
  let c := Real.exp (-(5 / 6) * h)
  let F (k : UnitAddTorus (Fin 6)) := ENNReal.ofReal (phi L s k ^ 4)
  have hvol : (∫⁻ k in S, ENNReal.ofReal (phi L t k ^ 4)) ≤
      ENNReal.ofReal (c ^ 4) * ∫⁻ k, F k := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono
      (measurable_const.mul (((Auxiliary215.continuous_phi hs).pow 4).measurable.ennreal_ofReal)) ?_)
      (setLIntegral_le_lintegral S _)
    intro k hk
    change _ ≤ ENNReal.ofReal (c ^ 4) * ENNReal.ofReal (phi L s k ^ 4)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (phi_nonneg ht k) (hd k hk) 4)
  have hinit : ENNReal.ofReal (corrLength L s ^ 6) * (∫⁻ k, F k) ≤ ENNReal.ofReal Q := by
    have h' := ENNReal.ofReal_le_ofReal hQ.2
    rw [ofReal_integral_eq_lintegral_ofReal hQ.1 (Eventually.of_forall fun _ => by positivity),
      nuMeasure, lintegral_smul_measure, smul_eq_mul] at h'
    exact h'
  have hcost := ENNReal.ofReal_le_ofReal (scale_cost (corrLength_nonneg _ _) hξ)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le] at hcost
  rw [nuMeasure, setLIntegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul_right hvol _).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_left hcost _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right hinit _

private theorem window_decay {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : 0 < (s : ℝ))
    {m : ℝ} (hm : 0 ≤ m) (hmk : m < phi L t k)
    (hd : ∀ b ∈ Set.Icc s t, DifferentiableWithinAt ℝ
      (fun x : ℝ => phi L x.toNNReal k) (Set.Ici 0) (b : ℝ))
    (hslope : ∀ b ∈ Set.Icc s t, m < phi L b k →
      deriv (fun x : ℝ => phi L x.toNNReal k) b <
        -(5 / 6) * deriv (flowTime L) b * phi L b k) :
    phi L t k ≤ Real.exp (-(5 / 6) * (flowTime L t - flowTime L s)) * phi L s k := by
  have htc : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hx' (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) : x.toNNReal ∈ Set.Icc s t := by
    exact ⟨by simpa using Real.toNNReal_le_toNNReal hx.1,
      by simpa using Real.toNNReal_le_toNNReal hx.2⟩
  let f (x : ℝ) := phi L x.toNNReal k
  have hf (b : ℝ≥0) : f b = phi L b k := by simp [f]
  rw [← hf, ← hf]
  refine decay hst hm (by rwa [hf]) (fun x hx =>
    Auxiliary269.flowTime_mono_real (hs.trans_le hx.1).le hx.2 htc) ?_ ?_ ?_
  · intro x hx
    have hc : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt htc
    have hx0 := hs.trans_le hx.1
    have hh := clock_pos hL (b := x.toNNReal) (by rwa [Real.coe_toNNReal _ hx0.le]) hc
    rw [Real.coe_toNNReal _ hx0.le] at hh
    exact differentiableAt_of_deriv_ne_zero hh.ne'
  · intro x hx
    have hx0 := hs.trans_le hx.1
    have hh := hd _ (hx' x hx)
    rw [Real.coe_toNNReal _ hx0.le] at hh
    exact hh.differentiableAt (Ici_mem_nhds hx0)
  · intro x hx hmx
    have hh := hslope _ (hx' x hx) hmx
    rw [Real.coe_toNNReal _ (hs.trans_le hx.1).le] at hh
    exact hh

private theorem high_at_earlier {t : ℝ≥0} {h R : ℝ}
    (hξ : corrLength L t ≤ Real.exp (h / 2) * corrLength L b)
    (hk : R * Real.exp (h / 2) ≤ torusFreqNorm k * corrLength L t) :
    R ≤ torusFreqNorm k * corrLength L b := by
  have hkn : 0 ≤ torusFreqNorm k := by unfold torusFreqNorm; positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (h / 2))
  rw [mul_assoc, mul_comm (corrLength L b)]
  exact hk.trans (mul_le_mul_of_nonneg_left hξ hkn)

private theorem combine {Q C x y z : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (x * Q) + ENNReal.ofReal (C * (y + 100 * z)) ≤
      ENNReal.ofReal ((Q + 100 * C) * (x + y + z)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [mul_nonneg hQ.le hy, mul_nonneg hQ.le hz, mul_nonneg hC.le hx,
      mul_nonneg hC.le hy])

private theorem tail_split {s t : ℝ≥0} {Q C m h x : ℝ} {S : Set (UnitAddTorus (Fin 6))}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : corrLength L t ≤ Real.exp (h / 2) * corrLength L s)
    (hQ : 0 < Q) (hC : 0 < C) (hx : 0 ≤ x) (hm : 0 ≤ m) (hG : 0 < flowG L t)
    (hinit : Integrable (fun k => phi L s k ^ 4) (nuMeasure L s) ∧
      (∫ k, phi L s k ^ 4 ∂nuMeasure L s) ≤ Q)
    (hd : ∀ k ∈ S, 100 * m < phi L t k →
      phi L t k ≤ Real.exp (-(5 / 6) * h) * phi L s k)
    (hsub : (∫⁻ k in {k | phi L t k ≤ 100 * m}, ENNReal.ofReal (phi L t k ^ 4)
      ∂nuMeasure L t) ≤ ENNReal.ofReal (C * (x + 100 * m / flowG L t))) :
    (∫⁻ k in S, ENNReal.ofReal (phi L t k ^ 4) ∂nuMeasure L t) ≤
      ENNReal.ofReal ((Q + 100 * C) * (Real.exp (-h / 3) + x + m / flowG L t)) := by
  let A := S ∩ {k | 100 * m < phi L t k}
  let D := {k | phi L t k ≤ 100 * m}
  have hcover : S ⊆ A ∪ D := by
    intro k hk
    rcases lt_or_ge (100 * m) (phi L t k) with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h
  refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
  have hi := integral_decay (S := A) hs ht hξ hinit (fun k hk => hd k hk.1 hk.2)
  rw [mul_div_assoc 100] at hsub
  exact (add_le_add hi hsub).trans
    (combine hQ hC (Real.exp_pos _).le hx (div_nonneg hm hG.le))

end Auxiliary436

open Auxiliary436

set_option linter.unusedVariables false in
theorem stopped_fourier_square_tail_of_inputs
    (h_stopped_fourier_square_sublevel : ∀ (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → |ratio b - 1| ≤ τ) →
    ∀ m ≥ (0 : ℝ), (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * (Real.exp (entryS0 L / 2) / chiReal L β + m / flowG L β)))
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
    (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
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
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ))
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    let h := flowTime L β - flowTime L βs
    let ε := ⨆ b : Set.Icc βs β, boundaryMass L b
    ε < ⊤ ∧ (∫⁻ k in {k | R₀ * Real.exp (h / 2) ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal
        (C * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β + ε.toReal / flowG L β)) := by
  obtain ⟨C, hC, L₁, hsub⟩ :=
    h_stopped_fourier_square_sublevel τ hτ δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, L₂, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  let Q := (1 + τ) * continuumC4
  have hQ : 0 < Q := by unfold Q continuumC4; positivity
  refine ⟨Q + 100 * C, by positivity, max 1 (max L₁ L₂), ?_⟩
  intro L hL' T hist _ βs β hst ht hstart hentry hend
    Mark op B perp left both square ratio pstop fstop stopped hstop h ε
  obtain ⟨hL, hLs, hLw⟩ := (max_le_iff.mp hL').imp_right max_le_iff.mp
  obtain ⟨_, hmono, hrange⟩ := hwin L hLw T hist
  have hc (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt ht
  have htime (b : ℝ≥0) (hb : b ≤ β) : flowTime L b ≤ flowTime L β :=
    Auxiliary269.time_mono hb (susceptibility_lt_top ht).ne
  have hs := hc βs hst.le
  have hpos : 0 < (βs : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (hrange βs hs hstart ((htime βs hst.le).trans hend)).1
  have hfrom (b : ℝ≥0) (hb : b ∈ Set.Icc βs β) : flowTime L βs ≤ flowTime L b :=
    Auxiliary269.time_mono hb.1 (susceptibility_lt_top (hc b hb.2)).ne
  have hG := Auxiliary243.flowG_pos hL ht
  -- A uniform positive lower bound on G makes the boundary supremum finite.
  have hε : ε < ⊤ := by
    let g := min (1 / 2) (flowG L β)
    have hg : 0 < g := lt_min (by norm_num) hG
    refine lt_of_le_of_lt (b := ENNReal.ofReal ((g ^ 2)⁻¹)) (iSup_le ?_) ENNReal.ofReal_lt_top
    rintro ⟨b, hb⟩
    have hgb : g ≤ flowG L b := by
      rcases le_total (flowTime L b) (entryS0 L) with he | he
      · exact min_le_of_left_le (hist.2 b (hc b hb.2) (hstart.trans (hfrom b hb)) he).1
      · exact min_le_of_right_le ((hmono β ht hentry hend).2.2.1 b hb.2 he).1
    exact (boundary_le hL (hc b hb.2)).trans (ENNReal.ofReal_le_ofReal
      (by simpa only [one_div] using
        one_div_le_one_div_of_le (sq_pos_of_pos hg) (pow_le_pow_left₀ hg.le hgb 2)))
  have hlength (b : ℝ≥0) (hb : b ∈ Set.Icc βs β) :
      corrLength L β ≤ Real.exp (h / 2) * corrLength L b :=
    length_bound (hc b hb.2) ht (scale_mono hL hb.2 ht
      (hpos.trans_le (show (βs : ℝ) ≤ b from hb.1)) hist.1 (hstart.trans (hfrom b hb)) hend)
      (sub_le_sub_left (hfrom b hb) _)
  have hinit := square_integral_bound hL (NNReal.coe_pos.mp hpos) hs
    (hstop βs hs hstart (htime βs hst.le)).1
  have hfinal := hsub L hLs T hist β ht hentry hend
    (fun b hb hlo hhi => (hstop b hb hlo hhi).1) (100 * ε.toReal) (by positivity)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using ht)
  refine ⟨hε, tail_split hs ht (hlength βs (Set.left_mem_Icc.mpr hst.le)) hQ hC
    (div_nonneg (Real.exp_pos _).le hχ.le) ENNReal.toReal_nonneg hG hinit ?_ hfinal⟩
  intro k hk hφ
  refine window_decay hL hst.le ht hpos (by positivity) hφ ?_ ?_
  · intro b hb
    exact (h_fourier_attachment_second_evolution L hL b (hc b hb.2) k).2.2.2.1
  intro b hb hp
  have hbc := hc b hb.2
  have hb₀ : 0 < (b : ℝ) := hpos.trans_le (show (βs : ℝ) ≤ b from hb.1)
  have hp₀ : 0 < phi L b k := lt_of_le_of_lt (by positivity) hp
  have hf := (hstop b hbc (hstart.trans (hfrom b hb)) (htime b hb.2)).2.2
  have hop : op b k (B b) ≤ 1 / 100 :=
    (le_iSup₂_of_le k (high_at_earlier (hlength b hb) hk) le_rfl).trans hf
  have he : boundaryMass L b ≤ ε :=
    le_iSup (fun x : Set.Icc βs β => boundaryMass L x) ⟨b, hb⟩
  have herr := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hε.ne he) (by norm_num : (0 : ℝ) ≤ 100)) hp
  obtain ⟨_, _, hN, _, _, hflow, _⟩ := h_fourier_attachment_second_evolution L hL b hbc k
  obtain ⟨_, hσ, hr⟩ := h_sigma_transform_eq_rayleigh L b hbc k
  simp only [hσ, hr] at hflow
  refine phi_slope hL hbc hb₀ hp₀ (rayleigh_small hL hbc hp₀ hop hN herr ?_) hflow
  have hcov := Auxiliary265.isCovariant_fourierMark k
  have hX : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖fourierMark k A‖ ≤ (1 : ℝ≥0) :=
    fun A _ => by simpa using Auxiliary265.norm_fourierMark_le k A
  obtain ⟨_, hi, _, hbound⟩ := h_bounded_marks_boundary_pairing L hL b hbc k
    (fourierMark k) (fourierMark k) 1 1 hcov hcov hX hX
  exact ⟨hi, by simpa only [NNReal.coe_one, mul_one] using hbound⟩

end Z6
