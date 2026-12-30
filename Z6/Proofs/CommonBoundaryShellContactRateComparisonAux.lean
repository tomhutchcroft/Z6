module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # Estimates for the common-boundary shell comparison -/

@[expose] public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary101.CommonBoundaryShellContact

abbrev Site := Fin 6 → ℤ

noncomputable abbrev shellKernel (u : ℝ) :=
  if u = 0 then 1 else (1 - Real.exp (-u)) / u

private theorem shellKernel_integral (u : ℝ) :
    shellKernel u = ∫ t in (0 : ℝ)..1, Real.exp (-(u * t)) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hf : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-(u * s)) / (-u))
          (Real.exp (-(u * t))) t := by
        intro t
        convert (((hasDerivAt_id t).const_mul u).neg.exp.div_const (-u)) using 1
        all_goals simp [hu]
    have hcont : Continuous (fun t : ℝ => Real.exp (-(u * t))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hcont.intervalIntegrable _ _)]
    simp only [shellKernel, hu, ite_false, mul_one, mul_zero, neg_zero, Real.exp_zero]
    ring

private theorem shellKernel_nonneg (u : ℝ) : 0 ≤ shellKernel u := by
  rw [shellKernel_integral]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => (Real.exp_pos _).le)

private theorem shellKernel_antitone : Antitone shellKernel := by
  intro u v huv
  rw [shellKernel_integral, shellKernel_integral]
  have hcont (z : ℝ) : Continuous (fun t : ℝ => Real.exp (-(z * t))) := by fun_prop
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hcont v).intervalIntegrable _ _) ((hcont u).intervalIntegrable _ _) ?_
  exact fun t ht => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right huv ht.1))

theorem shellKernel_gap {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (b - a) / (2 * Real.exp 1) ≤ shellKernel a - shellKernel b := by
  have hcont (u : ℝ) : Continuous (fun t : ℝ => Real.exp (-(u * t))) := by fun_prop
  have hlin : Continuous (fun t : ℝ => ((b - a) / Real.exp 1) * t) := by fun_prop
  rw [shellKernel_integral, shellKernel_integral, ← intervalIntegral.integral_sub
    ((hcont a).intervalIntegrable _ _) ((hcont b).intervalIntegrable _ _)]
  have hm := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (μ := volume) (by norm_num) (hlin.intervalIntegrable _ _)
    (((hcont a).sub (hcont b)).intervalIntegrable _ _) (fun t ht => by
      have hbt : b * t ≤ 1 := (mul_le_mul_of_nonneg_right hb ht.1).trans (by simpa using ht.2)
      have hx : (Real.exp 1)⁻¹ ≤ Real.exp (-(b * t)) := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg hbt)
      have hy : (b - a) * t ≤ Real.exp ((b - a) * t) - 1 := by
        linarith only [Real.add_one_le_exp ((b - a) * t)]
      calc
        _ = (Real.exp 1)⁻¹ * ((b - a) * t) := by ring
        _ ≤ Real.exp (-(b * t)) * ((b - a) * t) :=
          mul_le_mul_of_nonneg_right hx (mul_nonneg (sub_nonneg.mpr hab) ht.1)
        _ ≤ Real.exp (-(b * t)) * (Real.exp ((b - a) * t) - 1) :=
          mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
        _ = _ := by rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring)
  rw [intervalIntegral.integral_const_mul, integral_id] at hm
  convert hm using 1; ring

theorem shellKernel_large {u : ℝ} (hu : 1 / 2 ≤ u) :
    1 / 5 ≤ 1 - shellKernel u := by
  have he : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hbound : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    by_contra! hh
    have h := mul_lt_mul_of_pos_right hh (Real.exp_pos (-(1 / 2 : ℝ)))
    nlinarith only [he, h, hh, Real.exp_neg_one_gt_d9]
  have h := shellKernel_antitone hu
  norm_num [shellKernel] at h
  linarith only [h, hbound]

private theorem shellKernel_mul {u : ℝ} : u * shellKernel u = 1 - Real.exp (-u) := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [shellKernel, hu, mul_div_cancel₀]

theorem shell_chi_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : chiReal L a ≤ chiReal L b :=
  ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

theorem shell_time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hab).trans_lt hb))
    (shell_chi_mono hab hb)

private theorem shell_reciprocal_deriv {L : ℕ} {b : ℝ} (hb : 0 < b)
    (hc : ENNReal.ofReal b < criticalIntensity L) (hG : 0 < flowG L b) :
    HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L b) b := by
  have hχ := chiReal_pos hc
  have hder : deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 := by
    rw [flowG_eq_deriv _ hb, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
  have hf : HasDerivAt (chiReal L) (flowG L b * chiReal L b ^ 2) b :=
    hder ▸ (differentiableAt_of_deriv_ne_zero (hder.trans_ne (by positivity))).hasDerivAt
  convert hf.fun_inv hχ.ne' using 1
  field_simp

theorem shell_logG_secant {L : ℕ} {a b : ℝ} (hab : a < b) (ha : 0 < a)
    (hg : ∀ u ∈ Icc a b, gRate L u ≠ 0) :
    ∃ u ∈ Ioo a b, Real.log (flowG L a) - Real.log (flowG L b) =
      (flowTime L b - flowTime L a) * (-gRate L u) := by
  let speed (u : ℝ) := derivWithin (flowTime L) (Ici 0) u
  have hne (u : ℝ) (hu : u ∈ Icc a b) : speed u ≠ 0 := by
    intro hz
    exact hg u hu (by
      rw [gRate, timeDeriv]
      change _ / speed u = 0
      rw [hz, div_zero])
  have ht (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt (flowTime L) (speed u) u :=
    (differentiableWithinAt_of_derivWithin_ne_zero (hne u hu)).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (ha.trans_le hu.1))
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun x => Real.log (flowG L x)) (gRate L u * speed u) u := by
    have h : derivWithin (fun x => Real.log (flowG L x)) (Ici 0) u ≠ 0 := by
      intro hz
      exact hg u hu (by rw [gRate, timeDeriv, hz, zero_div])
    change HasDerivAt _ ((_ / speed u) * speed u) u
    rw [div_mul_cancel₀ _ (hne u hu)]
    exact (differentiableWithinAt_of_derivWithin_ne_zero h).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (ha.trans_le hu.1))
  obtain ⟨u, hu, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x => Real.log (flowG L x)) (fun x => gRate L x * speed x) hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) (flowTime L) speed
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => ht x (Ioo_subset_Icc_self hx))
  rw [← mul_assoc] at heq
  have he := mul_right_cancel₀ (hne u (Ioo_subset_Icc_self hu)) heq
  exact ⟨u, hu, by linarith only [he, mul_neg (flowTime L b - flowTime L a) (gRate L u)]⟩

theorem shell_scale_small (C : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → d < η → C * d * Real.log (1 / d) ≤ 1 / 8 := by
  have hlim : Tendsto (fun d : ℝ => C * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, neg_zero, mul_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul C).neg
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  exact ⟨η, hη, fun d hd hdη => (hs (show d ∈ Ioo 0 η from ⟨hd, hdη⟩)).le⟩

theorem shell_intensity_rate {L : ℕ} {a b : ℝ} (hab : a < b)
    (ha : 0 < a) (hb : ENNReal.ofReal b < criticalIntensity L)
    {r : ℝ} (hr : 0 < r) (hχa : chiReal L a = r * chiReal L b)
    (hG : ∀ u ∈ Icc a b, 0 < flowG L u) :
    ∃ u ∈ Ioo a b,
      1 - r = ((b - a) * flowG L b * r * chiReal L b) * (flowG L u / flowG L b) := by
  have hχ := chiReal_pos hb
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun z => (chiReal L z)⁻¹) (-flowG L u) u :=
    shell_reciprocal_deriv (ha.trans_le hu.1) ((ENNReal.ofReal_le_ofReal hu.2).trans_lt hb) (hG u hu)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun z => (chiReal L z)⁻¹)
    (fun z => -flowG L z) hab (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  have hg := hG b ⟨hab.le, le_rfl⟩
  have hs := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  rw [hχa] at hs
  refine ⟨u, hu, ?_⟩
  calc
    _ = ((r * chiReal L b)⁻¹ - (chiReal L b)⁻¹) * (r * chiReal L b) := by
      field_simp
    _ = (flowG L u * (b - a)) * (r * chiReal L b) := by
      rw [show (r * chiReal L b)⁻¹ - (chiReal L b)⁻¹ = flowG L u * (b - a) by linarith]
    _ = _ := by field_simp

noncomputable abbrev shellSum (L : ℕ) (C : Finset Site)
    (f : ℝ≥0∞ → ℝ≥0∞) (ω : Bond → Bool) :=
  ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A * f (mergeRate L C A)

noncomputable abbrev shellRow (L : ℕ) (β : ℝ≥0) (C : Finset Site)
    (n : ℝ≥0∞) (f : ℝ≥0∞ → ℝ≥0∞) :=
  (∫⁻ ω, shellSum L C f ω ∂percolationMeasure L β) / n

private theorem shellSum_measurable (L : ℕ) (C : Finset Site) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) : Measurable (shellSum L C f) := by
  have hEq : shellSum L C f = fun ω =>
      ∑' z : {z : Site // z ∉ C}, (fun A : Set Site => mergeRate L C A * f (mergeRate L C A))
        (cluster (closeAt C ω) z) := by
    funext ω
    simpa only [shellSum, mul_assoc] using (Auxiliary57.tsum_exterior_cluster_partition C ω
      (fun A => mergeRate L C A * f (mergeRate L C A))).symm
  rw [hEq]
  exact Measurable.tsum fun z =>
    ((Auxiliary2966.mergeRate_measurable L C).mul (hf.comp (Auxiliary2966.mergeRate_measurable L C))).comp
      ((Bridge.measurable_cluster z).comp (measurable_closeAt C))

theorem shellRow_mono {L : ℕ} {β : ℝ≥0} {C : Finset Site} {n : ℝ≥0∞}
    {f g : ℝ≥0∞ → ℝ≥0∞} (h : ∀ w < ⊤, f w ≤ g w) :
    shellRow L β C n f ≤ shellRow L β C n g := by
  apply ENNReal.div_le_div_right
  exact lintegral_mono fun ω => tsum_le_tsum fun A =>
    by gcongr; exact h _ (Auxiliary57.mergeRate_lt_top L C A)

private theorem shellRow_add {L : ℕ} {β : ℝ≥0} {C : Finset Site} {n : ℝ≥0∞}
    {f g : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    shellRow L β C n (fun w => f w + g w) = shellRow L β C n f + shellRow L β C n g := by
  simp only [shellRow, shellSum, mul_add, tsum_add]
  rw [lintegral_add_left (shellSum_measurable L C hf), ENNReal.add_div]

private theorem shellRow_mul {L : ℕ} {β : ℝ≥0} {C : Finset Site} {n : ℝ≥0∞}
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) (q : ℝ≥0∞) :
    shellRow L β C n (fun w => q * f w) = q * shellRow L β C n f := by
  simp_rw [shellRow, shellSum, mul_left_comm (_ * _) q, ENNReal.tsum_mul_left]
  rw [lintegral_const_mul q (shellSum_measurable L C hf)]
  exact mul_assoc _ _ _

theorem shellRow_one {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site) (hG : 0 < flowG L β)
    (hC : C.Nonempty) :
    let n := ENNReal.ofReal (flowG L β * chiReal L β * C.card)
    shellRow L β C n (fun _ => 1) < ⊤ ∧
      (shellRow L β C n (fun _ => 1)).toReal = attachRate L β 1 C := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hm : attachMoment L β C 1 < ⊤ :=
    (Auxiliary49.attachMoment_one_le hL β C).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (susceptibility_lt_top hβ))
  have hc : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  simp only [shellRow, shellSum, mul_one]
  rw [Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment]
  refine ⟨ENNReal.div_lt_top hm.ne (by positivity), ?_⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), attachRate, volumeMoment_one,
    ← chiReal_coe, mul_right_comm (flowG L β)]

noncomputable abbrev shellWeight (v : ℝ) (w : ℝ≥0∞) :=
  ENNReal.ofReal (shellKernel (v * w.toReal))

private theorem shellWeight_measurable (v : ℝ) : Measurable (shellWeight v) :=
  (shellKernel_antitone.measurable.comp
    (measurable_const.mul ENNReal.measurable_toReal)).ennreal_ofReal

theorem shellWeight_le {v₁ v₂ : ℝ} (hv : v₂ ≤ v₁) (w : ℝ≥0∞) :
    shellWeight v₁ w ≤ shellWeight v₂ w :=
  ENNReal.ofReal_le_ofReal (shellKernel_antitone (mul_le_mul_of_nonneg_right hv ENNReal.toReal_nonneg))

theorem shellWeight_le_one {v : ℝ} (hv : 0 ≤ v) (w : ℝ≥0∞) :
    shellWeight v w ≤ 1 := by
  simpa [shellKernel] using shellWeight_le hv w

private theorem shellWeight_hit {v : ℝ} (hv : 0 ≤ v) {w : ℝ≥0∞} (hw : w ≠ ⊤) :
    ENNReal.ofReal (1 - Real.exp (-(v * w.toReal))) = ENNReal.ofReal v * (w * shellWeight v w) := by
  rw [← shellKernel_mul, ENNReal.ofReal_mul (mul_nonneg hv ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hv, ENNReal.ofReal_toReal hw, mul_assoc]

theorem shell_future_volume {L : ℕ} {b β : ℝ≥0} {C : Finset Site} {r : ℝ}
    (hχ : 0 < chiReal L β) (hχb : chiReal L b = r * chiReal L β) (hC : C.Nonempty)
    (hG : 0 < flowG L β) (hb : b ≤ β)
    (hfin : seedSpatialMoment L b β 0 C < ⊤)
    (hformula : (seedSpatialMoment L b β 0 C).toReal = chiReal L b / chiReal L β +
      (chiReal L b / chiReal L β) / C.card * (∫⁻ ω, ∑' A : clustersOff C ω,
        ((A : Set Site).encard : ℝ≥0∞) *
          ENNReal.ofReal (1 - Real.exp (-(((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal)))
        ∂percolationMeasure L β).toReal) :
    let v := (β : ℝ) - (b : ℝ)
    let n := ENNReal.ofReal (flowG L β * chiReal L β * C.card)
    seedSpatialMoment L b β 0 C = ENNReal.ofReal (r + v * flowG L β * r * chiReal L β *
      (shellRow L β C n (shellWeight v)).toReal) := by
  intro v n
  have hv : 0 ≤ v := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hb)
  have hc : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hn : 0 < flowG L β * chiReal L β * C.card := by positivity
  have hhit : (fun ω => ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) *
      ENNReal.ofReal (1 - Real.exp (-(v * (mergeRate L C A).toReal)))) =
      fun ω => ENNReal.ofReal v * shellSum L C (shellWeight v) ω := by
    funext ω
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun A => by
      rw [shellWeight_hit hv (Auxiliary57.mergeRate_lt_top L C A).ne, mul_left_comm, ← mul_assoc (A.val.encard : ℝ≥0∞)]
  rw [← ENNReal.ofReal_toReal hfin.ne, hformula, hχb, mul_div_cancel_right₀ _ hχ.ne', hhit,
    lintegral_const_mul _ (shellSum_measurable L C (shellWeight_measurable v)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hv, shellRow, ENNReal.toReal_div]
  dsimp only [n]
  rw [ENNReal.toReal_ofReal hn.le]
  congr 1
  field_simp

noncomputable abbrev shellTail (g ℓ : ℝ) (w : ℝ≥0∞) :=
  if ENNReal.ofReal ℓ < w / ENNReal.ofReal g then (1 : ℝ≥0∞) else 0

private theorem shellRow_sub_toReal {L : ℕ} {β : ℝ≥0} {C : Finset Site} {n : ℝ≥0∞}
    {f g : ℝ≥0∞ → ℝ} (hf : Measurable f) (hf₀ : ∀ w, 0 ≤ f w) (hfg : ∀ w, f w ≤ g w)
    (hgfin : shellRow L β C n (fun w => ENNReal.ofReal (g w)) < ⊤) :
    (shellRow L β C n (fun w => ENNReal.ofReal (g w - f w))).toReal =
      (shellRow L β C n (fun w => ENNReal.ofReal (g w))).toReal -
        (shellRow L β C n (fun w => ENNReal.ofReal (f w))).toReal := by
  have hf' : Measurable (fun w => ENNReal.ofReal (f w)) := hf.ennreal_ofReal
  have he : (fun w => ENNReal.ofReal (f w) + ENNReal.ofReal (g w - f w)) =
      fun w => ENNReal.ofReal (g w) := by
    funext w
    rw [← ENNReal.ofReal_add (hf₀ w) (sub_nonneg.mpr (hfg w)), add_sub_cancel]
  have hh := shellRow_add (L := L) (β := β) (C := C) (n := n) hf'
    (g := fun w => ENNReal.ofReal (g w - f w))
  rw [he] at hh
  have hfin := ENNReal.add_lt_top.mp (hh ▸ hgfin)
  have hreal := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add hfin.1.ne hfin.2.ne] at hreal
  linarith only [hreal]

theorem shell_tail_bound {L : ℕ} {β : ℝ≥0} {C : Finset Site} {n : ℝ≥0∞}
    {g ρ ℓ v₁ v₂ : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) (hℓρ : ℓ ≤ ρ)
    (hv₁₂ : v₂ ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hlarge : ∀ y : ℝ, ρ < y → 1 / 5 ≤ 1 - shellKernel (v₁ * g * y))
    (hband : ∀ y : ℝ, ℓ < y → y ≤ ρ →
      ℓ / (8 * Real.exp 1 * ρ) ≤ shellKernel (v₂ * g * y) - shellKernel (v₁ * g * y))
    (hfin : shellRow L β C n (fun _ => 1) < ⊤) :
    let s₁ := (shellRow L β C n (shellWeight v₁)).toReal
    let s₂ := (shellRow L β C n (shellWeight v₂)).toReal
    let D := (shellRow L β C n (fun _ => 1)).toReal
    shellRow L β C n (shellTail g ℓ) ≤
      ENNReal.ofReal (8 * Real.exp 1 * (ρ / ℓ) * (s₂ - s₁) + 5 * (D - s₁)) := by
  intro s₁ s₂ D
  have hρ := hℓ.trans_le hℓρ
  let a (w : ℝ≥0∞) := shellKernel (v₁ * w.toReal)
  let b (w : ℝ≥0∞) := shellKernel (v₂ * w.toReal)
  let q := 8 * Real.exp 1 * (ρ / ℓ)
  have hq : 0 < q := by dsimp [q]; positivity
  have ha : Measurable a :=
    shellKernel_antitone.measurable.comp (measurable_const.mul ENNReal.measurable_toReal)
  have hb : Measurable b :=
    shellKernel_antitone.measurable.comp (measurable_const.mul ENNReal.measurable_toReal)
  have hab (w : ℝ≥0∞) : a w ≤ b w :=
    shellKernel_antitone (mul_le_mul_of_nonneg_right hv₁₂ ENNReal.toReal_nonneg)
  have hb₁ (w : ℝ≥0∞) : b w ≤ 1 := by
    simpa [b, shellKernel] using shellKernel_antitone
      (mul_nonneg hv₂ (ENNReal.toReal_nonneg : 0 ≤ w.toReal))
  let f (w : ℝ≥0∞) := ENNReal.ofReal (b w - a w)
  let j (w : ℝ≥0∞) := ENNReal.ofReal (1 - a w)
  have hf : Measurable f := (hb.sub ha).ennreal_ofReal
  have hj : Measurable j := (measurable_const.sub ha).ennreal_ofReal
  have ha₀ (w : ℝ≥0∞) : 0 ≤ a w := shellKernel_nonneg _
  have hfa : shellRow L β C n f < ⊤ := (shellRow_mono (f := f) fun w _ =>
    ENNReal.ofReal_le_one.mpr (by linarith [hb₁ w, ha₀ w])).trans_lt hfin
  have hja : shellRow L β C n j < ⊤ := (shellRow_mono (f := j) fun w _ =>
    ENNReal.ofReal_le_one.mpr (by linarith [ha₀ w])).trans_lt hfin
  have hs₂ : shellRow L β C n (fun w => ENNReal.ofReal (b w)) < ⊤ :=
    (shellRow_mono fun w _ => ENNReal.ofReal_le_one.mpr (hb₁ w)).trans_lt hfin
  have hfd : (shellRow L β C n f).toReal = s₂ - s₁ :=
    shellRow_sub_toReal ha (fun _ => shellKernel_nonneg _) hab hs₂
  have hjd : (shellRow L β C n j).toReal = D - s₁ := by
    have h₁ : shellRow L β C n (fun _ => ENNReal.ofReal 1) < ⊤ := by
      simpa only [ENNReal.ofReal_one] using hfin
    simpa only [j, a, s₁, D, ENNReal.ofReal_one] using
      shellRow_sub_toReal ha ha₀ (fun w => (hab w).trans (hb₁ w)) h₁
  calc
    _ ≤ shellRow L β C n (fun w => ENNReal.ofReal q * f w + ENNReal.ofReal 5 * j w) := by
      apply shellRow_mono
      intro w hw
      let y := w.toReal / g
      have hyw : w / ENNReal.ofReal g = ENNReal.ofReal y := by
        rw [ENNReal.ofReal_div_of_pos hg, ENNReal.ofReal_toReal hw.ne]
      have hy : g * y = w.toReal := by dsimp [y]; field_simp
      by_cases hly : ℓ < y
      · have ht : ENNReal.ofReal ℓ < w / ENNReal.ofReal g := by
          rw [hyw]
          exact (ENNReal.ofReal_lt_ofReal_iff (hℓ.trans hly)).mpr hly
        rw [show shellTail g ℓ w = 1 by simp [shellTail, ht]]
        by_cases hry : y ≤ ρ
        · have h := hband y hly hry
          rw [mul_assoc v₁, mul_assoc v₂, hy] at h
          have hq' : q * (ℓ / (8 * Real.exp 1 * ρ)) = 1 := by dsimp [q]; field_simp
          have hh := mul_le_mul_of_nonneg_left h hq.le
          rw [hq'] at hh
          apply le_add_right
          dsimp only [f]
          rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hh
        · have h := hlarge y (lt_of_not_ge hry)
          rw [mul_assoc v₁, hy] at h
          apply le_add_left
          dsimp only [j]
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by dsimp [a]; linarith)
      · have ht : ¬ ENNReal.ofReal ℓ < w / ENNReal.ofReal g := by
          rw [hyw]
          exact not_lt.mpr (ENNReal.ofReal_le_ofReal (le_of_not_gt hly))
        simp [shellTail, ht]
    _ = _ := by
      rw [shellRow_add (f := fun w => ENNReal.ofReal q * f w) (measurable_const.mul hf),
        shellRow_mul hf, shellRow_mul hj,
        ← ENNReal.ofReal_toReal hfa.ne, ← ENNReal.ofReal_toReal hja.ne, ← ENNReal.ofReal_mul hq.le,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [hfd, hjd]

theorem shell_tail_square {q a b D : ℝ} (hq : 1 ≤ q) (hab : a ≤ b) (haD : a ≤ D) :
    (8 * Real.exp 1 * q * (b - a) + 5 * (D - a)) ^ 2 ≤
      3 * (8 * Real.exp 1 + 5) ^ 2 * (q ^ 2 * ((a - 1) ^ 2 + (b - 1) ^ 2) + (D - 1) ^ 2) := by
  let z := 8 * Real.exp 1 + 5
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hq' : 0 ≤ q := by linarith only [hq]
  let U := q * |a - 1|
  let V := q * |b - 1|
  let W := |D - 1|
  have hab' : b - a ≤ |a - 1| + |b - 1| := by
    linarith only [le_abs_self (b - 1), neg_le_abs (a - 1)]
  have haD' : D - a ≤ W + U := by
    have h := mul_le_mul_of_nonneg_right hq (abs_nonneg (a - 1))
    dsimp only [U, W]
    linarith only [le_abs_self (D - 1), neg_le_abs (a - 1), h]
  have h1 : 8 * Real.exp 1 * q * (b - a) ≤ 8 * Real.exp 1 * (U + V) := by
    simpa only [U, V, mul_add, mul_assoc] using
      mul_le_mul_of_nonneg_left hab' (by positivity : 0 ≤ 8 * Real.exp 1 * q)
  have h2 : 5 * (D - a) ≤ 5 * (W + U) := by linarith only [haD']
  have h3 : 8 * Real.exp 1 * q * (b - a) + 5 * (D - a) ≤ z * (U + V + W) := by
    dsimp only [z]
    nlinarith only [h1, h2, mul_nonneg (Real.exp_pos 1).le (show 0 ≤ W by positivity),
      show 0 ≤ V by positivity]
  calc
    _ ≤ (z * (U + V + W)) ^ 2 := by gcongr
    _ ≤ z ^ 2 * (3 * (U ^ 2 + V ^ 2 + W ^ 2)) := by
      rw [mul_pow]
      gcongr
      nlinarith only [sq_nonneg (U - V), sq_nonneg (U - W), sq_nonneg (V - W)]
    _ = _ := by dsimp [U, V, W, z]; simp only [mul_pow, sq_abs]; ring

end Auxiliary101.CommonBoundaryShellContact

end Z6

end
