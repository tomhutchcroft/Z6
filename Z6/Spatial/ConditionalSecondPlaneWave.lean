module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.FourierMarkNorm
import Z6.Spatial.ConditionalSecondPlaneWaveAux

/-!
# Plane-wave transport on the stopped window

The provisional rates control the correlation length and the residual variance on the whole
window. The sprinkling estimate gives an explicit operator bound, and Minkowski's integral
inequality applies to the plane-wave transport identity.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary90

private theorem sub_of_le {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : (a : ℝ≥0∞) < criticalIntensity L :=
  (ENNReal.coe_le_coe.mpr hab).trans_lt hb

private theorem hasDerivAt_of_timeDeriv {L : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hsub : ENNReal.ofReal x < criticalIntensity L)
    (hG : 0 < flowG L x) (hf : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  rw [timeDeriv_eq _ hx.le hsub,
    div_mul_cancel₀ _ (mul_pos hG (chiReal_pos hsub)).ne']
  have hne : derivWithin f (Ici 0) x ≠ 0 := fun h => hf (by simp [timeDeriv, h])
  exact (differentiableWithinAt_of_derivWithin_ne_zero hne).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx)

private theorem clock_derivative {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hd := derivWithin_flowTime hx.le hsub
  have hne := hd.trans_ne (mul_pos hG (chiReal_pos hsub)).ne'
  rw [← hd]
  exact (differentiableWithinAt_of_derivWithin_ne_zero hne).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx)

private theorem log_xi_identity {L : ℕ} {x : ℝ} (hV : 0 < flowV L x)
    (hxi : 0 < xiSqReal L x) (hχ : 0 < chiReal L x) :
    Real.log (xiSqReal L x) = flowTime L x +
      (Real.log continuumC4 + 2 * Real.log (flowV L x) - Real.log (flowLambda L x)) / 3 := by
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  have hS : 0 < flowS L x := div_pos hxi hχ
  rw [flowLambda, Real.log_mul hc.ne' (div_pos (pow_pos hV _) (pow_pos hS _)).ne',
    Real.log_div (pow_pos hV _).ne' (pow_pos hS _).ne', Real.log_pow, Real.log_pow,
    flowS, Real.log_div hxi.ne' hχ.ne', flowTime]
  push_cast
  ring

private theorem window_derivatives {L : ℕ} (hL : 1 ≤ L) {δ x : ℝ}
    (hδ : δ ≤ 1e-5) (hx : 0 < x) (hsub : ENNReal.ofReal x < criticalIntensity L)
    (hG : 0 < flowG L x) (hsmall : flowLambda L x ≤ 1 / 16)
    (hv : |vRate L x / flowLambda L x + 6| ≤ δ)
    (hCoupling : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    (∃ r < 0, HasDerivAt (flowLambda L) r x) ∧
      (∃ r > 0, HasDerivAt (fun y => Real.log (xiSqReal L y)) r x) := by
  let d := flowLambda L x
  let q := timeDeriv L (flowLambda L) x
  let v := vRate L x
  let w := flowG L x * chiReal L x
  have hd : 0 < d := flowLambda_pos hL hx hsub
  have hw : 0 < w := mul_pos hG (chiReal_pos hsub)
  have hvlo : -7 * d ≤ v :=
    (le_div_iff₀ hd).mp (by linarith only [(abs_le.mp hv).1, hδ])
  have hvhi : v < 0 := by
    have h : v / d < 0 := by
      change vRate L x / flowLambda L x < 0
      linarith only [(abs_le.mp hv).2, hδ]
    simpa only [zero_mul] using (div_lt_iff₀ hd).mp h
  have hq : q < 0 := by
    have h : q / d ^ 2 < 0 := by
      change timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 < 0
      linarith only [(abs_le.mp hCoupling).2, hδ]
    simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos hd)).mp h
  have hqd := hasDerivAt_of_timeDeriv hx hsub hG hq.ne
  refine ⟨⟨q * w, mul_neg_of_neg_of_pos hq hw, hqd⟩, ?_⟩
  have hvd : HasDerivAt (fun y => Real.log (flowV L y)) (v * w) x :=
    hasDerivAt_of_timeDeriv hx hsub hG hvhi.ne
  have hdiff := (clock_derivative hx hsub hG).add
    ((((hvd.const_mul 2).const_add (Real.log continuumC4)).sub (hqd.log hd.ne')).div_const 3)
  have hfactor : 0 < 1 + (2 * v - q / d) / 3 := by
    have hq' := div_neg_of_neg_of_pos hq hd
    change d ≤ 1 / 16 at hsmall
    linarith only [hvlo, hsmall, hq']
  have heq : (fun y => Real.log (xiSqReal L y)) =ᶠ[𝓝 x] fun y =>
      flowTime L y + (Real.log continuumC4 + 2 * Real.log (flowV L y) -
        Real.log (flowLambda L y)) / 3 := by
    have hOpen : ∀ᶠ y : ℝ in 𝓝 x, 0 < y ∧ ENNReal.ofReal y < criticalIntensity L :=
      (isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)).mem_nhds ⟨hx, hsub⟩
    filter_upwards [hOpen] with y hy
    have hχ := chiReal_pos hy.2
    have hxi : 0 < xiSqReal L y := by
      simpa only [flowS, div_pos_iff_of_pos_right hχ] using flowS_pos hL hy.1 hy.2
    exact log_xi_identity (flowV_pos hy.2) hxi hχ
  refine ⟨(1 + (2 * v - q / d) / 3) * w, mul_pos hfactor hw, ?_⟩
  convert hdiff.congr_of_eventuallyEq heq using 1
  dsimp only [w, d, q, v]
  ring

private theorem phi_le_one_on_subcritical {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) : phi L b θ ≤ 1 := by
  rw [Auxiliary23.phi_eq_tsum hb]
  have hχ := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  apply (div_le_iff₀ hχ).mpr
  rw [one_mul, chiReal_coe, ← tsum_twoPoint, ENNReal.tsum_toReal_eq (twoPoint_ne_top L b)]
  apply Summable.tsum_le_tsum _ (Auxiliary23.summable_twoPoint_mul_re hb θ)
    (ENNReal.summable_toReal (by simpa only [tsum_twoPoint] using (susceptibility_lt_top hb).ne))
  intro x
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    ((le_abs_self _).trans (Auxiliary23.abs_re_mFourier_le θ x))

private theorem small_coupling_threshold (Cw : ℝ) :
    ∃ η > (0 : ℝ), η ≤ 1 / 16 ∧
      ∀ d : ℝ, 0 < d → d ≤ η → Cw * d * Real.log (1 / d) ≤ 1 / 4 := by
  have hlim : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have hev : ∀ᶠ d : ℝ in 𝓝[>] 0, Cw * d * Real.log (1 / d) < 1 / 4 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨e, he, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  change 0 < e at he
  refine ⟨min (1 / 16) (e / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro d hd hd'
  exact (h ⟨hd, hd'.trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩).le

private theorem clock_integral {L : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) (hg : ∀ x ∈ Icc a b, gRate L x ≠ 0) :
    IntervalIntegrable (fun x => flowG L x * chiReal L x) volume a b ∧
      (∫ x in a..b, flowG L x * chiReal L x) = flowTime L b - flowTime L a := by
  have hsub (x : ℝ) (hx : x ∈ Icc a b) := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hclock (x : ℝ) (hx : x ∈ Icc a b) :=
    clock_derivative (ha.trans_le hx.1) (hsub x hx) (hG x hx)
  have hχ : ContinuousOn (chiReal L) (Icc a b) := by
    apply (show ContinuousOn (fun x => Real.exp (flowTime L x)) (Icc a b)
      from fun x hx => ((hclock x hx).exp.continuousAt.continuousWithinAt)).congr
    exact fun x hx => (exp_flowTime (hsub x hx)).symm
  have hGc : ContinuousOn (flowG L) (Icc a b) := by
    have hc (x : ℝ) (hx : x ∈ Icc a b) :
        HasDerivAt (fun x => Real.log (flowG L x))
          (gRate L x * (flowG L x * chiReal L x)) x :=
      hasDerivAt_of_timeDeriv (ha.trans_le hx.1) (hsub x hx) (hG x hx) (hg x hx)
    apply (show ContinuousOn (fun x => Real.exp (Real.log (flowG L x))) (Icc a b)
      from fun x hx => ((hc x hx).exp.continuousAt.continuousWithinAt)).congr
    exact fun x hx => (Real.exp_log (hG x hx)).symm
  have hi : IntervalIntegrable (fun x => flowG L x * chiReal L x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using (show ContinuousOn (fun x => flowG L x * chiReal L x) (Icc a b) from hGc.mul hχ)
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi⟩
  simpa only [uIcc_of_le hab] using hclock

private theorem inv_chi_derivative {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x) :
    HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x := by
  have he := ((clock_derivative hx hsub hG).neg.exp)
  have hd : Real.exp (-(flowTime L x)) * -(flowG L x * chiReal L x) = -flowG L x := by
    rw [Real.exp_neg, exp_flowTime hsub]
    field_simp [(chiReal_pos hsub).ne']
  change HasDerivAt (fun y => Real.exp (-(flowTime L y)))
    (Real.exp (-(flowTime L x)) * -(flowG L x * chiReal L x)) x at he
  rw [hd] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds hsub] with y hy
  rw [Real.exp_neg, exp_flowTime hy]

private theorem seed_density_cap {L : ℕ} (hL : 1 ≤ L) {s b : ℝ≥0}
    (hsb : s ≤ b) (hs₀ : 0 < (s : ℝ)) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hGs : 0 < flowG L s) (hGs₂ : flowG L s ≤ 2)
    (hG : ∀ x ∈ Icc (s : ℝ) b, flowG L s / 2 ≤ flowG L x) :
    eLpNorm (fun q : RootedShape => finLift
      (fun A => (seedSpatialMoment L s b 0 A).toReal) q.1) ⊤ (rootedLaw L s) ≤
      ENNReal.ofReal (4 / flowG L s) := by
  let a : ℝ := flowG L s / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let F := (fun x : ℝ => (chiReal L x)⁻¹) + fun x => a * x
  have hderiv (x : ℝ) (hx : x ∈ Icc (s : ℝ) b) :
      HasDerivAt F (-flowG L x + a) x := by
    have hsub := (ENNReal.ofReal_le_ofReal hx.2).trans_lt
      (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
    simpa only [F, mul_one, id_eq] using (inv_chi_derivative (hs₀.trans_le hx.1) hsub (ha.trans_le (hG x hx))).add
      ((hasDerivAt_id x).const_mul a)
  have hanti : AntitoneOn F (Icc (s : ℝ) b) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hderiv x (interior_subset hx)).deriv]
      dsimp only [a]
      linarith only [hG x (interior_subset hx)])
  have hsb' : (s : ℝ) ≤ b := NNReal.coe_le_coe.mpr hsb
  have hinc := hanti (left_mem_Icc.mpr hsb') (right_mem_Icc.mpr hsb') hsb'
  have hs := sub_of_le hsb hb
  have hχs := chiReal_pos (show ENNReal.ofReal (s : ℝ) < criticalIntensity L by simpa using hs)
  have hχb := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  have hδ : a * ((b : ℝ) - s) ≤ (chiReal L s)⁻¹ := by
    dsimp only [F, Pi.add_apply] at hinc
    linarith only [hinc, inv_nonneg.mpr hχb.le]
  have hδ' := mul_le_mul_of_nonneg_right hδ hχs.le
  rw [inv_mul_cancel₀ hχs.ne'] at hδ'
  have hδ'' : chiReal L s * ((b : ℝ) - s) ≤ 2 / flowG L s := by
    apply (le_div_iff₀ hGs).mpr
    dsimp [a] at hδ'
    linarith only [show chiReal L s * ((b : ℝ) - s) * flowG L s =
      2 * (flowG L s / 2 * ((b : ℝ) - s) * chiReal L s) by ring, hδ']
  have hχle : chiReal L s / chiReal L b ≤ 1 := by
    apply (div_le_one hχb).mpr
    simpa only [chiReal_coe] using
      ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hsb)
  have h2 : 1 ≤ 2 / flowG L s := by rwa [le_div_iff₀ hGs, one_mul]
  have hm : Measurable (fun q : RootedShape =>
      finLift (fun A => (seedSpatialMoment L s b 0 A).toReal) q.1) :=
    (Auxiliary52.meas_finLift _).comp measurable_fst
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [rooted_support L s] with q hq
  obtain ⟨A, hA⟩ := hq
  rw [← hA, finLift_coe, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ chiReal L s / chiReal L b + chiReal L s * ((b : ℝ) - s) :=
      Auxiliary64.seed_zero_real_le hL hsb hb A.property
    _ ≤ 1 + 2 / flowG L s := add_le_add hχle hδ''
    _ ≤ 2 / flowG L s + 2 / flowG L s := add_le_add h2 le_rfl
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- **Plane-wave transport on the window.** Under SH (absolute constants), at `t` in the stopped
history, `d = λ(t)`, `s = t - 2 log(1/d)`, `h = t - s`, `G = G(s)`, and every frequency with `|k|
ξ(t) ≤ 1` (`k = 2πθ`, `|k| = torusFreqNorm θ`): `φ_l(k) ≥ 11/12` for every `l ∈ [s, t]`, and
`‖𝒫_(s,t) X_k - (φ_t(k)/φ_s(k)) X_k‖₂ ≤ 4 h √(λ(s)/G)` in `L²(P̂_s)`. Here `(𝒫_(s,t) f)(A) =
e^s/(e^t |A|) 𝔼[|A_t| f(A_t) | A_s = A]`, with the later cluster `A_t` of the wired seed under the
explicit conditional law of `futureJoinProb`. -/
theorem conditional_second_plane_wave_of_inputs
    (h_one_sub_phi_le : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
        1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
    (h_future_fourier_mark_transport : ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
        (hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      ∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
        let X := fourierMark θ
        let J := fun b : ℝ =>
          (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
            Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
            (seedLaw βs b)) ∧
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
          ∫ b in (βs : ℝ)..(βt : ℝ), J b)
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) =>
          (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
        (∀ f : Set Site → ℝ≥0∞, Measurable f →
          (∀ A : Finset Site, A.Nonempty →
            Ppos βs βt 0 A = 0 ∧
            (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
            ∀ g : Set Site → ℝ≥0∞, Measurable g →
              Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
          (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
            Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
          volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
        (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
          Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
          (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
            ∫ q, f q.1 ∂rootedLaw L βt) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
          MemLp (fun q => f q.1) p (rootedLaw L βt) →
          (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
            Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
              (seedLaw βs βt)) ∧
          eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
            Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
        (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
          let X := fourierMark θ
          let J := fun b : ℝ =>
            (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
              Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
          (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
              (seedLaw βs b)) ∧
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
            ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
          (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
          ∀ A : Finset Site, A.Nonempty →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
              (seedLaw βs βt) ∧
            HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
              (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
            let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
          let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          eLpNorm e 2 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L βt ≤ 1 →
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → 11 / 12 ≤ phi L βl θ) ∧
        volumeBiased L βs (finLift fun A =>
            ‖((chiReal L βs / (chiReal L βt * A.card) : ℝ) : ℂ) *
              ∫ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞).toReal : ℂ) *
                fourierMark θ (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs))) -
              ((phi L βt θ / phi L βs θ : ℝ) : ℂ) * fourierMark θ (A : Set (Fin 6 → ℤ))‖ₑ ^ 2) ≤
          ENNReal.ofReal ((4 * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βs / flowG L βs)) ^ 2) := by
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, N, hwindow⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1

  obtain ⟨η, hη, hη₁, hε⟩ := small_coupling_threshold Cw
  obtain ⟨N', hN'⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  refine ⟨max (max N N') 1, ?_⟩
  intro L hL T history βt hβt ht₀ htT βs hs θ hθ
  have hL₀ : max N N' ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_right _ _).trans hL
  have hlarge := hN' L ((le_max_right _ _).trans hL₀)
  have hhalf : 0 < entryS0 L / 2 := (div_pos hCt hη).trans_le hlarge
  have htHalf : entryS0 L / 2 ≤ flowTime L βt := by linarith only [hhalf, ht₀]
  obtain ⟨_, hwindow, hdata⟩ := hwindow L ((le_max_left _ _).trans hL₀) T history
  let d := flowLambda L βt
  let h := 2 * Real.log (1 / d)
  have hsmall (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hb₀ : entryS0 L / 2 ≤ flowTime L b) (hbT : flowTime L b ≤ T) :
      0 < flowLambda L b ∧ flowLambda L b ≤ η := by
    have hlocal := hdata b hb hb₀ hbT
    have hbpos : 0 < (b : ℝ) := by linarith only [hlocal.1]
    have hpos := flowLambda_pos hL₁ hbpos (by simpa using hb)
    refine ⟨hpos, (mul_le_mul_iff_right₀ (div_pos hCt hη)).mp ?_⟩
    rw [div_mul_cancel₀ _ hη.ne']
    exact (le_div_iff₀ hpos).mp ((hlarge.trans hb₀).trans hlocal.2.2.1)
  obtain ⟨hd, hds⟩ := hsmall βt hβt htHalf htT
  have hh : 0 < h := mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hd).mpr (by
    linarith only [hds, hη₁])))
  obtain ⟨_, _, _, hcompare, b, _, hbHalf, hbs⟩ := hwindow βt hβt ht₀ htT
  have hsHalf : entryS0 L / 2 ≤ flowTime L βs := by rw [hs, ← hbs]; exact hbHalf
  have hst : βs ≤ βt := by
    by_contra! ht
    have hfin : susceptibility L βs ≠ ⊤ := by
      intro htop
      rw [flowTime, chiReal_coe, htop, ENNReal.toReal_top, Real.log_zero] at hsHalf
      exact hhalf.not_ge hsHalf
    have hχt := chiReal_pos (show ENNReal.ofReal (βt : ℝ) < criticalIntensity L by simpa using hβt)
    have hmono : flowTime L βt ≤ flowTime L βs := Real.log_le_log hχt
      (by simpa only [chiReal_coe] using ENNReal.toReal_mono hfin (susceptibility_mono L ht.le))
    change flowTime L βs = flowTime L βt - h at hs
    linarith only [hmono, hh, hs]
  have hβs := sub_of_le hst hβt
  have hsT := (Auxiliary69.time_mono hst hβt).trans htT
  have hsData := hdata βs hβs hsHalf hsT
  have hspos : 0 < (βs : ℝ) := by linarith only [hsData.1]
  let I := Icc (βs : ℝ) βt
  have hsMem : (βs : ℝ) ∈ I := ⟨le_rfl, NNReal.coe_le_coe.mpr hst⟩
  have htMem : (βt : ℝ) ∈ I := ⟨NNReal.coe_le_coe.mpr hst, le_rfl⟩
  have hxpos (x : ℝ) (hx : x ∈ I) : 0 < x := hspos.trans_le hx.1
  have hxcoe (x : ℝ) (hx : x ∈ I) : (x.toNNReal : ℝ) = x :=
    Real.coe_toNNReal x (hxpos x hx).le
  have hxord (x : ℝ) (hx : x ∈ I) : βs ≤ x.toNNReal ∧ x.toNNReal ≤ βt := by
    simp only [← NNReal.coe_le_coe, hxcoe x hx]
    exact hx
  have hxsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hβt)
  have hxhistory (x : ℝ) (hx : x ∈ I) :
      entryS0 L / 2 ≤ flowTime L x ∧ flowTime L x ≤ T := by
    have ho := hxord x hx
    have hl := Auxiliary69.time_mono ho.1 (sub_of_le ho.2 hβt)
    have hr := Auxiliary69.time_mono ho.2 hβt
    rw [hxcoe x hx] at hl hr
    exact ⟨hsHalf.trans hl, hr.trans htT⟩
  have hxsmall (x : ℝ) (hx : x ∈ I) : 0 < flowLambda L x ∧ flowLambda L x ≤ η := by
    have he := hxcoe x hx
    simpa only [he] using hsmall x.toNNReal (sub_of_le (hxord x hx).2 hβt)
      (by simpa only [he] using (hxhistory x hx).1)
      (by simpa only [he] using (hxhistory x hx).2)
  have hxG (x : ℝ) (hx : x ∈ I) : 0 < flowG L x := by
    have he := hxcoe x hx
    have hlocal := hdata x.toNNReal (sub_of_le (hxord x hx).2 hβt)
      (by simpa only [he] using (hxhistory x hx).1)
      (by simpa only [he] using (hxhistory x hx).2)
    exact (mul_pos hc (Real.rpow_pos_of_pos (hxsmall x hx).1 _)).trans_le
      (by simpa only [he] using hlocal.2.2.2.1)
  obtain ⟨_, hδ, _, hpb⟩ := history.1
  have hxpb (x : ℝ) (hx : x ∈ I) :=
    hpb x (hxpos x hx).le (hxsub x hx) (hxhistory x hx).1 (hxhistory x hx).2
  have hxg (x : ℝ) (hx : x ∈ I) : gRate L x ≠ 0 := by
    have h := (abs_le.mp (hxpb x hx).1).2
    intro heq
    rw [heq, zero_div, zero_add] at h
    linarith only [h, hδ]
  have hderiv (x : ℝ) (hx : x ∈ I) :=
    window_derivatives hL₁ hδ (hxpos x hx) (hxsub x hx) (hxG x hx)
      ((hxsmall x hx).2.trans hη₁) (hxpb x hx).2.1 (hxpb x hx).2.2.1
  have hcoupling_mono : AntitoneOn (flowLambda L) I := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => let ⟨_, _, hd⟩ := (hderiv x hx).1; hd.continuousAt.continuousWithinAt)
    (fun x hx => let ⟨_, _, hd⟩ := (hderiv x (interior_subset hx)).1;
      hd.differentiableAt.differentiableWithinAt)
    (fun x hx => by obtain ⟨_, hr, hd⟩ := (hderiv x (interior_subset hx)).1; rw [hd.deriv]; exact hr.le)
  have hximono : MonotoneOn (fun x => Real.log (xiSqReal L x)) I :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => let ⟨_, _, hd⟩ := (hderiv x hx).2; hd.continuousAt.continuousWithinAt)
      (fun x hx => let ⟨_, _, hd⟩ := (hderiv x (interior_subset hx)).2;
        hd.differentiableAt.differentiableWithinAt)
      (fun x hx => by obtain ⟨_, hr, hd⟩ := (hderiv x (interior_subset hx)).2; rw [hd.deriv]; exact hr.le)
  have hxiPos (x : ℝ) (hx : x ∈ I) : 0 < xiSqReal L x := by
    simpa only [flowS, div_pos_iff_of_pos_right (chiReal_pos (hxsub x hx))] using
      flowS_pos hL₁ (hxpos x hx) (hxsub x hx)
  have hphi (b : ℝ≥0) (hsb : βs ≤ b) (hbt : b ≤ βt) : 11 / 12 ≤ phi L b θ := by
    have hb : (b : ℝ) ∈ I := ⟨NNReal.coe_le_coe.mpr hsb, NNReal.coe_le_coe.mpr hbt⟩
    have hxi : xiSqReal L b ≤ xiSqReal L βt :=
      (Real.log_le_log_iff (hxiPos b hb) (hxiPos βt htMem)).mp (hximono hb htMem hb.2)
    have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hsq : (torusFreqNorm θ * corrLength L βt) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hk (corrLength_nonneg L βt)) hθ 2
    rw [mul_pow, corrLength_sq] at hsq
    have hbound := h_one_sub_phi_le L hL₁ b (sub_of_le hbt hβt) θ
    linarith only [hbound, (mul_le_mul_of_nonneg_left hxi (sq_nonneg (torusFreqNorm θ))).trans hsq]
  refine ⟨hphi, ?_⟩
  let G := flowG L βs
  let dₛ := flowLambda L βs
  let w := fun x : ℝ => flowG L x * chiReal L x
  let k := 4 * Real.sqrt (dₛ / G)
  have hGs : 0 < G := hxG _ hsMem
  have hdₛ : 0 < dₛ := (hxsmall _ hsMem).1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hratio (x : ℝ) (hx : x ∈ I) : |flowG L x / flowG L βt - 1| ≤ 1 / 4 := by
    have hm := Auxiliary69.time_mono (hxord x hx).1 (sub_of_le (hxord x hx).2 hβt)
    change flowTime L βs = flowTime L βt - h at hs
    have hgap : flowTime L βt - flowTime L x.toNNReal ≤ h := by linarith only [hs, hm]
    exact (by simpa only [hxcoe x hx] using
      (hcompare x.toNNReal (hxord x hx).2 hgap).2.1 : _ ≤ Cw * d * Real.log (1 / d)) |>.trans
        (hε d hd hds)
  -- The comparison to the terminal value bounds G below by half its starting value.
  have hGlow (x : ℝ) (hx : x ∈ I) : G / 2 ≤ flowG L x := by
    have htG := hxG βt htMem
    have hl := (le_div_iff₀ htG).mp (show 3 / 4 ≤ flowG L x / flowG L βt by
      linarith only [(abs_le.mp (hratio x hx)).1])
    have hu := (div_le_iff₀ htG).mp (show G / flowG L βt ≤ 5 / 4 by
      linarith only [(abs_le.mp (hratio βs hsMem)).2])
    linarith only [hl, hu, htG]
  have hGs₂ : G ≤ 2 := Auxiliary69.flowG_le_two hβs hsData.1 hsData.2.2.2.2.1
  -- The sprinkling cap fixes the constant in the L² operator estimate.
  have hnormPc (b : ℝ≥0) (hb : (b : ℝ) ∈ I) :
      eLpNorm (fun q : RootedShape => finLift
        (Auxiliary52.cOp L βs b (markResidual L b θ)) q.1) 2 (rootedLaw L βs) ≤
          ENNReal.ofReal (2 * Real.sqrt (dₛ / G)) := by
    have hsb : βs ≤ b := NNReal.coe_le_coe.mp hb.1
    have hbt : b ≤ βt := NNReal.coe_le_coe.mp hb.2
    have hsub := sub_of_le hbt hβt
    have hvar : markVariance L b θ ≤ ENNReal.ofReal dₛ := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hcoupling_mono hsMem hb hb.1))
      have huv := (hxpb b hb).2.2.2.1
      rw [Real.toNNReal_coe] at huv
      exact (le_iSup (fun θ => markVariance L b θ) θ).trans ((le_add_left le_rfl).trans huv)
    obtain ⟨hMem, hNorm⟩ := residual_memLp hsub θ hdₛ.le hvar
    obtain ⟨_, _, htransport⟩ := h_future_volume_transport (1 / 2) (by norm_num)
    have hbound := ((htransport L hL₁ βs b hsb hsub).2.2.2.1 2 (by norm_num) _ hMem).2
    have hcap := seed_density_cap hL₁ hsb hspos hsub hGs hGs₂
      (fun x hx => hGlow x ⟨hx.1, hx.2.trans hb.2⟩)
    refine hbound.trans ?_
    norm_num only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, show (1 - (2 : ℝ)⁻¹) = 1 / 2 by norm_num]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hcap (by norm_num)) hNorm).trans_eq ?_
    change ENNReal.ofReal (4 / G) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.sqrt dₛ) = _
    have hcap_nonneg : 0 ≤ 4 / G := div_nonneg (by norm_num) hGs.le
    rw [ENNReal.ofReal_rpow_of_nonneg hcap_nonneg (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hcap_nonneg]
    congr 1
    rw [show 4 / G * dₛ = 4 * (dₛ / G) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  let F := fun A => Auxiliary52.cOp L βs βt (fourierMark θ) A -
    (phi L βt θ / phi L βs θ) • fourierMark θ (A : Set Site)
  let J := fun (x : ℝ) A => (w x * (phi L βt θ / phi L x.toNNReal θ)) •
    Auxiliary52.cOp L βs x.toNNReal (markResidual L x.toNNReal θ) A
  -- Variation of constants identifies the difference with an integral for each seed.
  have hJ (A : Finset Site) (hA : A.Nonempty) :
      IntervalIntegrable (fun x => J x A) volume (βs : ℝ) βt ∧
        F A = ∫ x in (βs : ℝ)..(βt : ℝ), J x A := by
    obtain ⟨_, _, hJi, heq⟩ := h_future_fourier_mark_transport L hL₁ βs βt hst hβt θ A hA
    exact ⟨hJi, sub_eq_iff_eq_add.mpr (heq.trans (add_comm _ _))⟩
  let ν := volume.restrict (Ioc (βs : ℝ) βt)
  have hst' : (βs : ℝ) ≤ βt := NNReal.coe_le_coe.mpr hst
  obtain ⟨hwi, hwint⟩ := clock_integral hst' hspos (by simpa using hβt) hxG hxg
  have hJnorm : ∀ᵐ x ∂ν, eLpNorm (fun q : RootedShape => finLift (J x) q.1) 2 (rootedLaw L βs)
      ≤ ENNReal.ofReal (k * w x) ∧ 0 ≤ k * w x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hxI : x ∈ I := Ioc_subset_Icc_self hx
    have hw : 0 ≤ w x := (mul_pos (hxG x hxI) (chiReal_pos (hxsub x hxI))).le
    have hb : (x.toNNReal : ℝ) ∈ I := by rwa [hxcoe x hxI]
    have hp := hphi x.toNNReal (hxord x hxI).1 (hxord x hxI).2
    have hpt := hphi βt hst le_rfl
    have hdiv : 0 ≤ phi L βt θ / phi L x.toNNReal θ := div_nonneg (by linarith only [hpt])
      (by linarith only [hp])
    have hdiv₂ : phi L βt θ / phi L x.toNNReal θ ≤ 2 := by
      apply (div_le_iff₀ (by linarith only [hp])).mpr
      linarith only [hp, phi_le_one_on_subcritical hβt θ]
    refine ⟨?_, mul_nonneg hk hw⟩
    rw [show J x = fun A => (w x * (phi L βt θ / phi L x.toNNReal θ)) •
      Auxiliary52.cOp L βs x.toNNReal (markResidual L x.toNNReal θ) A from rfl,
      scale_finLift_norm, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hw hdiv)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hdiv₂ hw)) (hnormPc _ hb)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hw (by norm_num))]
    congr 1
    dsimp [k]
    ring
  have hj : Integrable (fun x => k * w x) ν := (hwi.1.const_mul k)
  have hM := rooted_integral_bound hβs J F (fun x => k * w x) hj hJnorm (fun A hA => by
    obtain ⟨hi, heq⟩ := hJ A hA
    exact ⟨hi.1, heq.trans (intervalIntegral.integral_of_le hst')⟩)
  have heq : (∫ x, k * w x ∂ν) = 4 * h * Real.sqrt (dₛ / G) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hst', hwint,
      show flowTime L βt - flowTime L βs = h by
        change flowTime L βs = flowTime L βt - h at hs
        linarith only [hs]]
    dsimp [k]
    ring
  rw [heq] at hM
  change volumeBiased L βs (finLift _) ≤ ENNReal.ofReal ((4 * h * Real.sqrt (dₛ / G)) ^ 2)
  have hF (A : Finset Site) : F A =
      ((chiReal L βs / (chiReal L βt * A.card) : ℝ) : ℂ) *
        ∫ q, ((Auxiliary52.mass (Auxiliary52.later A q)).toReal : ℂ) * fourierMark θ (Auxiliary52.later A q)
          ∂Auxiliary52.seedLaw L βs βt -
      ((phi L βt θ / phi L βs θ : ℝ) : ℂ) * fourierMark θ (A : Set Site) := by
    simp only [F, Auxiliary52.cOp, Complex.real_smul]
  simp only [Auxiliary52.later] at hF
  simp_rw [← hF]
  rw [volumeBiased_finLift_square hβs F, ENNReal.ofReal_pow (mul_nonneg
    (mul_nonneg (by norm_num) hh.le) (Real.sqrt_nonneg _))]
  exact pow_le_pow_left' hM 2

end Z6

end
