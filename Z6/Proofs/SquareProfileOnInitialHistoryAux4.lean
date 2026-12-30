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
import Z6.Foundations.FourierMarkNorm
import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Decay of the Fourier transform on a window -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2980

variable {L : ℕ} {b : ℝ≥0} {k : UnitAddTorus (Fin 6)}

private theorem phi_nonneg {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) : 0 ≤ phi L b k := by
  rw [← fourier_mark_norm hb k, volumeBiasedReal]
  exact div_nonneg (integral_nonneg fun _ => by positivity) (chiReal_pos (by simpa using hb)).le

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
private theorem scale_cost {a b h h' : ℝ} (ha : 0 ≤ a) (hab : a ≤ Real.exp (h' / 2) * b) :
    a ^ 6 * Real.exp (-(5 / 6) * h) ^ 4 ≤ Real.exp (3 * h' - 10 / 3 * h) * b ^ 6 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 6) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  ring_nf

private theorem integral_decay {s t : ℝ≥0} {h h' Q : ℝ} {S : Set (UnitAddTorus (Fin 6))}
    (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : corrLength L t ≤ Real.exp (h' / 2) * corrLength L s)
    (hQ : Integrable (fun k => phi L s k ^ 4) (nuMeasure L s) ∧
      (∫ k, phi L s k ^ 4 ∂nuMeasure L s) ≤ Q)
    (hd : ∀ k ∈ S, phi L t k ≤ Real.exp (-(5 / 6) * h) * phi L s k) :
    (∫⁻ k in S, ENNReal.ofReal (phi L t k ^ 4) ∂nuMeasure L t) ≤
      ENNReal.ofReal (Real.exp (3 * h' - 10 / 3 * h) * Q) := by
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
  have hcost := ENNReal.ofReal_le_ofReal (scale_cost (h := h) (corrLength_nonneg _ _) hξ)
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

/-- The tail of the fourth moment of the transform over a window, up to the sublevel set. -/
theorem tail_window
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
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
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
    {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 0 < (βs : ℝ)) {h h' Q ε R : ℝ} (hh : h = flowTime L β - flowTime L βs)
    (hε : 0 ≤ ε)
    (hQ : Integrable (fun k => phi L βs k ^ 4) (nuMeasure L βs) ∧
      (∫ k, phi L βs k ^ 4 ∂nuMeasure L βs) ≤ Q)
    (hξ : corrLength L β ≤ Real.exp (h' / 2) * corrLength L βs)
    {S : Set (UnitAddTorus (Fin 6))}
    (hS : ∀ k ∈ S, ∀ b ∈ Set.Icc βs β, R ≤ torusFreqNorm k * corrLength L b)
    (hop : ∀ b ∈ Set.Icc βs β, ∀ k, R ≤ torusFreqNorm k * corrLength L b →
      F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 100)
    (hε' : ∀ b ∈ Set.Icc βs β, (boundaryMass L b).toReal ≤ ε) :
    (∫⁻ k in S, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (Real.exp (3 * h' - 10 / 3 * h) * Q) +
      ∫⁻ k in {k | phi L β k ≤ 100 * ε}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β := by
  have hc (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hs' := hc βs hst
  let A := S ∩ {k | 100 * ε < phi L β k}
  let D := {k | phi L β k ≤ 100 * ε}
  have hcover : S ⊆ A ∪ D := by
    intro k hk
    rcases lt_or_ge (100 * ε) (phi L β k) with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h
  have hd : ∀ k ∈ A, phi L β k ≤ Real.exp (-(5 / 6) * h) * phi L βs k := by
    intro k hkA
    obtain ⟨hk, hφ⟩ := hkA
    rw [hh]
    refine window_decay hL hst hβ hs (by positivity) hφ ?_ ?_
    · intro b hb
      exact (h_fourier_attachment_second_evolution L hL b (hc b hb.2) k).2.2.2.1
    intro b hb hp
    have hbc := hc b hb.2
    have hb₀ : 0 < (b : ℝ) := hs.trans_le (show (βs : ℝ) ≤ b from hb.1)
    have hp₀ : 0 < phi L b k := lt_of_le_of_lt (by positivity) hp
    have hop' := hop b hb k (hS k hk b hb)
    have herr : 100 * (boundaryMass L b).toReal < phi L b k :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hε' b hb) (by norm_num)) hp
    obtain ⟨_, _, hN, _, _, hflow, _⟩ := h_fourier_attachment_second_evolution L hL b hbc k
    obtain ⟨_, hσ, hr⟩ := sigma_transform_eq_rayleigh hbc k
    simp only [hσ, hr] at hflow
    refine phi_slope hL hbc hb₀ hp₀ (rayleigh_small hL hbc hp₀ hop' hN herr ?_) hflow
    have hcov := Auxiliary265.isCovariant_fourierMark k
    have hX : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖fourierMark k A‖ ≤ (1 : ℝ≥0) :=
      fun A _ => by simpa using Auxiliary265.norm_fourierMark_le k A
    obtain ⟨_, hi, _, hbound⟩ := h_bounded_marks_boundary_pairing L hL b hbc k
      (fourierMark k) (fourierMark k) 1 1 hcov hcov hX hX
    exact ⟨hi, by simpa only [NNReal.coe_one, mul_one] using hbound⟩
  refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
  exact add_le_add (integral_decay (S := A) (h := h) (h' := h') hs' hβ hξ hQ hd) le_rfl

end Auxiliary2980
end Z6
