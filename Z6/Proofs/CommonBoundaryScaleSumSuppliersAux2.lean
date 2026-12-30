module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Assembly.BoxTruncation
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux

/-! # Auxiliary estimates for the common-boundary scale sum, part 2 -/

public section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2474
private theorem scale_log_power {d l : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 0 < l) :
    Real.log (1 / d) ^ 5 ≤ (5 / l) ^ 5 * d ^ (-l) := by
  have h₀ := Real.log_nonneg ((one_le_div hd).2 hd₁)
  have h := Real.log_le_rpow_div (x := 1 / d) (ε := l / 5) (by positivity) (by positivity)
  calc
    _ ≤ ((1 / d) ^ (l / 5) / (l / 5)) ^ 5 := pow_le_pow_left₀ h₀ h _
    _ = _ := by
      rw [div_pow, one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
      rw [← Real.rpow_natCast (d ^ (-(l / 5))) 5, ← Real.rpow_mul hd.le]
      rw [show -(l / 5) * (5 : ℕ) = -l by push_cast; ring]
      rw [div_eq_mul_inv, ← inv_pow, inv_div]
      ring

/-- A nonnegative source splits exactly between its two nonnegative majorants. -/
private theorem scale_split_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g e : α → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (he : AEMeasurable e μ)
    (h : ∀ᵐ s ∂μ, 0 ≤ f s ∧ 0 ≤ g s ∧ 0 ≤ e s ∧ (g s + e s = 0 → f s = 0)) :
    (∫⁻ s, ENNReal.ofReal (f s * g s / (g s + e s)) ∂μ) +
      (∫⁻ s, ENNReal.ofReal (f s * e s / (g s + e s)) ∂μ) =
        ∫⁻ s, ENNReal.ofReal (f s) ∂μ := by
  have hm : AEMeasurable (fun s => ENNReal.ofReal (f s * g s / (g s + e s))) μ :=
    ((hf.mul hg).div (hg.add he)).ennreal_ofReal
  rw [← lintegral_add_left' hm]
  apply lintegral_congr_ae
  filter_upwards [h] with s hs
  obtain ⟨hf₀, hg₀, he₀, hz⟩ := hs
  by_cases hden : g s + e s = 0
  · simp [hden, hz hden]
  · have hd := add_nonneg hg₀ he₀
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hf₀ hg₀) hd)
      (div_nonneg (mul_nonneg hf₀ he₀) hd), ← add_div, ← mul_add, mul_div_cancel_right₀ _ hden]

/-- Integrating a positive family of test kernels costs its mixing mass in the row norm. -/
private theorem scale_mixture_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ρ : Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞)
    {ν : Measure ℝ} [SFinite ν] {g : ℝ → ScaleSite → ℝ≥0∞}
    (hg : ∀ x, Measurable (fun v => g v x))
    {R : ℝ≥0∞}
    (hR : ∀ᵐ v ∂ν,
      scale_moment (rootedLaw L β) (fun p => sourceRowRate L β ρ (g v) p.1 p.2) ≤ R) :
    scale_moment (rootedLaw L β)
      (fun p => sourceRowRate L β ρ (fun x => ∫⁻ v, g v x ∂ν) p.1 p.2) ≤ R * ν Set.univ := by
  let Root := Set ScaleSite × ScaleSite
  let rate (p : Root) (v : ℝ) := sourceRowRate L β ρ (g v) p.1 p.2
  let enc (q : Finset ScaleSite × ScaleSite) : Root := (q.1, q.2)
  have hsection (q : Finset ScaleSite × ScaleSite) : Measurable (rate (enc q)) := by
    simp only [rate, enc, sourceRowRate, finLift_coe]
    exact measurable_const.mul (Measurable.tsum fun a => Measurable.tsum fun x =>
      measurable_const.mul (hg (x - q.2)))
  let S (q : Finset ScaleSite × ScaleSite) := {p : Root × ℝ | p.1 = enc q}
  have hS (q) : MeasurableSet (S q) := measurable_fst (measurableSet_singleton _)
  have hmeas : Measurable (Function.uncurry rate) := by
    have hsum : Measurable (fun p : Root × ℝ => ∑' q, (S q).indicator (fun p => rate (enc q) p.2) p) :=
      Measurable.tsum fun q => ((hsection q).comp measurable_snd).indicator (hS q)
    convert hsum using 1
    funext p
    by_cases hp : p.1.1.Finite
    · let q : Finset ScaleSite × ScaleSite := (hp.toFinset, p.1.2)
      have hq : enc q = p.1 := Prod.ext hp.coe_toFinset rfl
      rw [tsum_eq_single q]
      · simp [S, hq, Function.uncurry]
      · intro t ht
        have hne : p.1 ≠ enc t := by
          intro he
          apply ht
          have hEq := he.symm.trans hq.symm
          exact Prod.ext (Finset.coe_injective (congrArg Prod.fst hEq))
            (congrArg (fun r : Root => r.2) hEq)
        simp [S, hne]
    · have hne (q) : p.1 ≠ enc q := by
        intro he
        apply hp
        rw [congrArg Prod.fst he]
        exact q.1.finite_toSet
      simp [S, hne, Function.uncurry, rate, sourceRowRate, finLift, hp]
  have hlin (p : Root) :
      sourceRowRate L β ρ (fun x => ∫⁻ v, g v x ∂ν) p.1 p.2 = ∫⁻ v, rate p v ∂ν := by
    by_cases hp : p.1.Finite
    · simp only [rate, sourceRowRate]
      rw [← hp.coe_toFinset]
      simp only [finLift_coe]
      have hm (a x : ScaleSite) : Measurable fun v =>
          (ENNReal.ofReal (attachWeight L hp.toFinset a) * ρ hp.toFinset a x) * g v (x - p.2) :=
        measurable_const.mul (hg _)
      rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum (hm a)),
        lintegral_tsum (fun a => (Measurable.tsum (hm a)).aemeasurable)]
      congr 1
      apply tsum_congr
      intro a
      rw [lintegral_tsum (fun x => (hm a x).aemeasurable)]
      apply tsum_congr
      intro x
      rw [lintegral_const_mul _ (hg (x - p.2))]
    · simp [rate, sourceRowRate, finLift, hp]
  have : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  simp_rw [hlin]
  refine (TauCeti.lintegral_Lp_lintegral_le hmeas.aemeasurable (p := 100) (by norm_num)).trans ?_
  exact (lintegral_mono_ae hR).trans_eq (lintegral_const R)

/-- Absolute convergence of the real convolution asked for by the spatial row input. -/
private theorem scale_convolution_hasSum {f : ScaleSite → ℝ≥0∞} {g : ScaleSite → ℝ}
    (hf : (∑' y, f y) < ⊤) (hg : ∀ y, 0 ≤ g y) {A : ℝ}
    (hA : ∀ y, g y ≤ A) (x : ScaleSite) :
    HasSum (fun y => (f y).toReal * g (x - y)) (∑' y, (f y).toReal * g (x - y)) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le
      (fun y => mul_nonneg ENNReal.toReal_nonneg (hg (x - y)))
      (fun y => mul_le_mul_of_nonneg_left (hA (x - y)) ENNReal.toReal_nonneg)
  exact (ENNReal.summable_toReal hf.ne).mul_right A

/-- The four Young exponents used for the two exterior row types. -/
private theorem scale_young (L : ℕ) (β : ℝ≥0) (f g : ScaleSite → ℝ) (i : Fin 2) :
    let p : ℝ≥0∞ := ![3, 2] i
    let r₁ : ℝ≥0∞ := ![⊤, 6] i
    let r₂ : ℝ≥0∞ := ![3, 2] i
    let fg (x : ScaleSite) := ∑' y, f y * g (x - y)
    scaledNorm L β r₁ fg ≤ scaledNorm L β p f * scaledNorm L β (ENNReal.ofReal (3 / 2)) g ∧
    scaledNorm L β r₂ fg ≤ scaledNorm L β p f * scaledNorm L β 1 g := by
  intro p r₁ r₂ fg
  have hp : 1 ≤ p := by fin_cases i <;> norm_num [p]
  have hr₁ : 1 ≤ r₁ := by fin_cases i <;> norm_num [r₁]
  have hr₂ : 1 ≤ r₂ := by fin_cases i <;> norm_num [r₂]
  have hthree : 1 ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  constructor
  · apply scaledNorm_convolution_le L β hp hthree hr₁ _ f g
    fin_cases i
    · norm_num [r₁, p]
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      norm_num
    · change 1 + (6 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (ENNReal.ofReal (3 / 2))⁻¹
      rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  · apply scaledNorm_convolution_le L β hp le_rfl hr₂ _ f g
    change 1 + p⁻¹ = p⁻¹ + (1 : ℝ≥0∞)⁻¹
    rw [inv_one, add_comm]

private theorem scale_off_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset ScaleSite) (u v : ScaleSite) :
    let f (t : ℝ) := (twoPointOff L t.toNNReal U u v).toReal
    HasDerivAt f (deriv f β) β := by
  intro f
  by_cases hu : u ∈ U
  · have hf : f = fun _ => 0 := by
      funext t
      simp [f, twoPointOff, clusterOff_of_mem hu]
    rw [hf, deriv_const]
    exact hasDerivAt_const _ _
  · obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
    obtain ⟨_, _, C, hC⟩ := (subcritical_uniform_integrability hL hb).1
    have hd := Auxiliary838.box_to_lattice hL hβ₀ (ENNReal.coe_lt_coe.mp hβb) hb U u v
      (fun m R η hm hin => ((box_truncation L).1 m R u η hm).2 hin)
      (by simpa only [pow_one] using (box_truncation L).2.2 b hb 1)
      (fun t ht => ((hC t ht).1).trans_lt ENNReal.ofReal_lt_top)
    rw [Auxiliary838.mean_conn L U hu v] at hd
    exact hd.differentiableAt.hasDerivAt

/-- The deleted two-point function is differentiated in the susceptibility coordinate. -/
private theorem scale_history_derivative {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} {B : ℝ → ℝ≥0}
    (hBc : ContinuousOn B (Icc a b))
    (hsub : ∀ s ∈ Icc a b, (B s : ℝ≥0∞) < criticalIntensity L)
    (hpos : ∀ s ∈ Icc a b, 0 < B s)
    (hχ : ∀ s ∈ Icc a b, chiReal L (B s) = s)
    (U : Finset ScaleSite) (u v : ScaleSite) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun y => (twoPointOff L (B y) U u v).toReal) (sigmaOff L (B s) U u v) s := by
  have hs' := Ioo_subset_Icc_self hs
  have hβ₀ := hpos s hs'
  have hβ₀r := NNReal.coe_pos.mpr hβ₀
  have hβ : ENNReal.ofReal (B s : ℝ) < criticalIntensity L := by simpa using hsub s hs'
  obtain ⟨hG, hder⟩ := Auxiliary745.chi_deriv hL hβ₀r.le hβ
  have hder := hder.hasDerivAt (Ici_mem_nhds hβ₀r)
  have hn : ∀ᶠ y in 𝓝 s, y ∈ Icc a b := Icc_mem_nhds hs.1 hs.2
  have hinv := hder.of_local_left_inverse
    ((NNReal.continuous_coe.comp_continuousOn hBc).continuousAt hn)
    (mul_pos hG (sq_pos_of_pos (chiReal_pos hβ))).ne' (hn.mono hχ)
  have hoff := scale_off_derivative hL hβ₀ (hsub s hs') U u v
  dsimp only at hoff
  rw [sigmaOff, derivWithin_of_mem_nhds (Ici_mem_nhds hβ₀r), div_eq_mul_inv]
  simpa only [Function.comp_def, Real.toNNReal_coe] using hoff.comp s hinv

/-- A bounded deleted derivative on the history gives the absolute continuity
needed for variation of constants. -/
private theorem scale_history_ac {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (hab : a ≤ b) {B : ℝ → ℝ≥0}
    (hBc : ContinuousOn B (Icc a b))
    (hsub : ∀ s ∈ Icc a b, (B s : ℝ≥0∞) < criticalIntensity L)
    (hpos : ∀ s ∈ Icc a b, 0 < B s)
    (hχ : ∀ s ∈ Icc a b, chiReal L (B s) = s)
    (U : Finset ScaleSite) (u v : ScaleSite) {D : ℝ≥0}
    (hD : ∀ s ∈ Ioo a b, |sigmaOff L (B s) U u v| ≤ D) :
    AbsolutelyContinuousOnInterval (fun y => (twoPointOff L (B y) U u v).toReal) a b := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := D)
  rw [uIcc_of_le hab]
  let f (y : ℝ) := (twoPointOff L (B y) U u v).toReal
  have hcont : ContinuousOn f (Icc a b) := by
    intro s hs
    have hd := (scale_off_derivative hL (hpos s hs) (hsub s hs) U u v).continuousAt
    have hd' : ContinuousWithinAt
        ((fun t : ℝ => (twoPointOff L t.toNNReal U u v).toReal) ∘ NNReal.toReal ∘ B) (Icc a b) s :=
      ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => (B t : ℝ))
        hd (NNReal.continuous_coe.comp_continuousOn hBc s hs)
    simpa only [f, Function.comp_def, Real.toNNReal_coe] using hd'
  apply LipschitzOnWith.of_dist_le_mul
  have estimate (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x < y) :
      dist (f x) (f y) ≤ (D : ℝ) * dist x y := by
    have hsubset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope f (fun s => sigmaOff L (B s) U u v)
      hxy (hcont.mono hsubset) fun s hs =>
        scale_history_derivative hL hBc hsub hpos hχ U u v ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩
    have hd := hD w ⟨hx.1.trans_lt hw.1, hw.2.trans_le hy.2⟩
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hxy)] at hd
    rw [dist_comm (f x), dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    exact (div_le_iff₀ (sub_pos.mpr hxy)).1 hd
  intro x hx y hy
  rcases lt_trichotomy x y with h | rfl | h
  · exact estimate x hx y hy h
  · simp
  · simpa only [dist_comm] using estimate y hy x hx h

private theorem scale_sigma_upper {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (U : Finset ScaleSite) (u v : ScaleSite) :
    sigmaOff L β U u v ≤ (flowG L β)⁻¹ * ∑' y, interaction L y := by
  let f := normalizedTwoPoint L β
  let J := fun x : ScaleSite => ∑' y, interaction L y * f (x - y)
  let S := ∑' y, interaction L y
  have hf := summable_normalizedTwoPoint hβ
  have hf₀ (x) : 0 ≤ f x := normalizedTwoPoint_nonneg L β x
  have hf₁ (x) : f x ≤ 1 :=
    (hf.le_tsum x (fun y _ => hf₀ y)).trans_eq (tsum_normalizedTwoPoint hβ)
  have hJ (x) : J x ≤ S := by
    have hsum := Bridge.summable_interaction L
    have hle (y) : interaction L y * f (x - y) ≤ interaction L y :=
      mul_le_of_le_one_right (Bridge.interaction_nonneg L y) (hf₁ _)
    exact (Summable.of_nonneg_of_le (fun y => mul_nonneg (Bridge.interaction_nonneg L y) (hf₀ _))
      hle hsum).tsum_le_tsum hle hsum
  have hshift : (∑' x, f (v - u - x)) = 1 :=
    ((Equiv.subLeft (v - u)).tsum_eq f).trans (tsum_normalizedTwoPoint hβ)
  have hsumShift : Summable (fun x => f (v - u - x)) :=
    (Equiv.subLeft (v - u)).summable_iff.2 hf
  obtain ⟨hsum, hσ⟩ := sigmaOff_le_interaction_mu_convolution L hL β hβ U u v
  apply hσ.trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hG.le)
  calc
    (∑' x, J x * f (v - u - x)) ≤ ∑' x, S * f (v - u - x) :=
      hsum.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_right (hJ x) (hf₀ _)) (hsumShift.mul_left S)
    _ = S := by rw [tsum_mul_left, hshift, mul_one]

private theorem scale_propagator_bound {s χ H : ℝ} (hs : 0 < s) (hsχ : s ≤ χ) (hH : 384 ≤ H)
    (hwidth : Real.log (χ / s) ≤ 48 * H) {α : ℝ → ℝ} (hα : IntervalIntegrable α volume s χ)
    (hcoef : ∀ r ∈ Icc s χ, α r ≤ (4 / H ^ 2) * r⁻¹) :
    Real.exp (∫ r in s..χ, α r) ≤ 2 := by
  have hH₀ : 0 < H := by linarith
  have hinv : IntervalIntegrable (fun r : ℝ => r⁻¹) volume s χ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hsχ]
    exact continuousOn_inv₀.mono (fun r hr => (hs.trans_le hr.1).ne')
  have h := intervalIntegral.integral_mono_on hsχ hα (hinv.const_mul (4 / H ^ 2)) hcoef
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs (hs.trans_le hsχ)] at h
  have hbd : (4 / H ^ 2) * (48 * H) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hH₀)]
    nlinarith only [mul_le_mul_of_nonneg_right hH hH₀.le]
  exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).1
    (h.trans ((mul_le_mul_of_nonneg_left hwidth (by positivity)).trans
      (hbd.trans (by linarith [Real.log_two_gt_d9]))))

private theorem scale_normalized_split {a χ u v : ℝ} (hχ : 0 < χ) (ha : a ≤ χ)
    (hu : 0 ≤ u) {f g e : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a χ)
    (hg : AEMeasurable g (volume.restrict (Icc a χ)))
    (he : AEMeasurable e (volume.restrict (Icc a χ)))
    (h : ∀ s ∈ Icc a χ, 0 ≤ f s ∧ 0 ≤ g s ∧ 0 ≤ e s ∧ (g s + e s = 0 → f s = 0))
    (hv : v = u + ∫ s in a..χ, f s) :
    ENNReal.ofReal (v / χ) =
      ENNReal.ofReal (u / χ) +
        ((∫⁻ s in Icc a χ, ENNReal.ofReal (f s * g s / ((g s + e s) * χ))) +
         (∫⁻ s in Icc a χ, ENNReal.ofReal (f s * e s / ((g s + e s) * χ)))) := by
  have hfi := ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).1 hf).div_const χ
  have haf := ae_restrict_mem (μ := volume) (s := Icc a χ) measurableSet_Icc
  have hn := haf.mono fun s hs => div_nonneg (h s hs).1 hχ.le
  have hsplit := scale_split_integral hfi.aemeasurable hg he
    (haf.mono fun s hs => ⟨div_nonneg (h s hs).1 hχ.le, (h s hs).2.1, (h s hs).2.2.1,
      fun hz => by rw [(h s hs).2.2.2 hz, zero_div]⟩)
  have halg (s : ℝ) (w : ℝ) : f s * w / ((g s + e s) * χ) = f s / χ * w / (g s + e s) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  simp_rw [halg]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hfi hn, integral_div,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha, hv, add_div,
    ENNReal.ofReal_add (div_nonneg hu hχ.le)
      (div_nonneg (intervalIntegral.integral_nonneg ha fun s hs => (h s hs).1) hχ.le)]

private theorem scale_source_mono {L : ℕ} {β : ℝ≥0}
    {ρ σ : Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞} {f g : ScaleSite → ℝ≥0∞}
    (hρ : ∀ A x y, ρ A x y ≤ σ A x y) (hg : ∀ x, f x ≤ g x)
    (A : Set ScaleSite) (w : ScaleSite) :
    sourceRowRate L β ρ f A w ≤ sourceRowRate L β σ g A w := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [sourceRowRate, finLift_coe]
    gcongr with x y
    · exact hρ hA.toFinset x y
    · exact hg (y - w)
  · simp [sourceRowRate, finLift, hA]

/-- Sum the bulk row estimates over dyadic blocks and over the two distal types. -/
private theorem scale_sum_bulk_rows {L N : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ρ : Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞}
    (ρs : Fin N → Fin 2 → Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞)
    (hρ : ∀ A x y, ρ A x y ≤ ∑ k, ∑ i, ρs k i A x y)
    {f : ScaleSite → ℝ≥0∞} {ν : Measure ℝ} [SFinite ν]
    (g : Fin 2 → ℝ → ScaleSite → ℝ≥0∞) (hg : ∀ j x, Measurable (fun s => g j s x))
    (hf : ∀ x, f x ≤ ∑ j, ∫⁻ s, g j s x ∂ν)
    (R : Fin 2 → Fin 2 → ℝ≥0∞)
    (hR : ∀ k i j, ∀ᵐ s ∂ν,
      scale_moment (rootedLaw L β) (fun p => sourceRowRate L β (ρs k i) (g j s) p.1 p.2) ≤ R i j) :
    scale_moment (rootedLaw L β) (fun p => sourceRowRate L β ρ f p.1 p.2) ≤
      (N : ℝ≥0∞) * (∑ i, ∑ j, R i j) * ν Set.univ := by
  let ρ' (k : Fin N × Fin 2) := ρs k.1 k.2
  let g' (j : Fin 2) (x : ScaleSite) := ∫⁻ s, g j s x ∂ν
  let rate (k : Fin N × Fin 2) (j : Fin 2) (p : Set ScaleSite × ScaleSite) :=
    sourceRowRate L β (ρ' k) (g' j) p.1 p.2
  have hm (k j) : Measurable (rate k j) := scale_source_measurable ..
  refine (scale_moment_mono (g := fun p => ∑ k, ∑ j, rate k j p) ?_).trans ?_
  · intro p
    rw [← scale_source_sum L β ρ' g' p.1 p.2]
    apply scale_source_mono _ hf
    intro A x y
    rw [Fintype.sum_prod_type]
    exact hρ A x y
  · refine (scale_moment_sum_le _ (fun k _ => Finset.measurable_sum _ fun j _ => hm k j)).trans ?_
    calc
      _ ≤ ∑ k : Fin N × Fin 2, ∑ j, R k.2 j * ν Set.univ := by
        apply Finset.sum_le_sum
        intro k _
        refine (scale_moment_sum_le _ (fun j _ => hm k j)).trans ?_
        exact Finset.sum_le_sum fun j _ => scale_mixture_bound hβ (ρ' k) (hg j) (hR k.1 k.2 j)
      _ = _ := by rw [Fintype.sum_prod_type]; simp [← Finset.sum_mul, mul_assoc]

/-- Absorb the two logarithmic multiplicities and the additive error after summing. -/
private theorem scale_bulk_loss {d l ε K D A E F : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hlε : 7 * l ≤ ε) (hl₃ : 3 ≤ 6 - 2 * l)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F)
    {n r : ℝ≥0∞} (hn : n ≤ ENNReal.ofReal (K * d ^ (-l)))
    (hr : r ≤ ENNReal.ofReal (D * d ^ (-l))) :
    n * ENNReal.ofReal (2 * A * d ^ (-5 * l) * F + 4 * E * d ^ 6) * r ≤
      ENNReal.ofReal (4 * K * D * (A + E) * d ^ (-ε) * F + 4 * K * D * (A + E) * d ^ 3) := by
  calc
    _ ≤ ENNReal.ofReal (K * d ^ (-l)) *
      ENNReal.ofReal (2 * A * d ^ (-5 * l) * F + 4 * E * d ^ 6) *
      ENNReal.ofReal (D * d ^ (-l)) := by gcongr
    _ = ENNReal.ofReal (2 * K * D * A * d ^ (-7 * l) * F + 4 * K * D * E * d ^ (6 - 2 * l)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hmain : d ^ (-l) * d ^ (-5 * l) * d ^ (-l) = d ^ (-7 * l) := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hd]
        congr 1
        ring
      have htail : d ^ (-l) * d ^ (6 : ℕ) * d ^ (-l) = d ^ (6 - 2 * l) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hd, ← Real.rpow_add hd]
        congr 1
        push_cast
        ring
      rw [← hmain, ← htail]
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm : d ^ (-7 * l) ≤ d ^ (-ε) :=
        Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hlε])
      have ht : d ^ (6 - 2 * l) ≤ d ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast d 3]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ hl₃
      refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul ?_ hm (by positivity) (by positivity)) hF)
        (mul_le_mul ?_ ht (by positivity) (by positivity))
      · have h := mul_le_mul_of_nonneg_right (show 2 * A ≤ 4 * (A + E) by linarith) (mul_nonneg hK hD)
        nlinarith only [h]
      · exact mul_le_mul_of_nonneg_left (by linarith only [hA]) (by positivity)
end Z6.Auxiliary2474
end
