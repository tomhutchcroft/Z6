module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.MomentGenerator
import Z6.Assembly.LambdaFlow
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.DeficitPositivity

/-!
# Scale window comparisons on the history

Proof. The window start gives `a ≤ t(βs)`; Cauchy's mean value theorem along `t = log χ` bounds
the logarithms of `G`, `V`, `λ` by the rates times the window length; `log S` follows from `λ = C₄
V² / S³`.
-/

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

public section

namespace Z6
namespace Auxiliary2698

/-- Cauchy mean value bound along the time `t = log χ`. -/
theorem seg_gen {L : ℕ} (F : ℝ → ℝ) (K : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hmono : flowTime L a ≤ flowTime L b)
    (hdT : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x)
    (hdF : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ F (Ici 0) x)
    (hG : ∀ x ∈ Ioo a b, 0 < flowG L x)
    (hK : ∀ x ∈ Ioo a b, |derivWithin F (Ici 0) x / derivWithin (flowTime L) (Ici 0) x| ≤ K) :
    |F b - F a| ≤ K * (flowTime L b - flowTime L a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hx0 : ∀ x ∈ Ioo a b, 0 < x := fun x hx => ha.trans_lt hx.1
  have hxc : ∀ x ∈ Ioo a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hb
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => ha.trans hx.1
  have hHD : ∀ (f : ℝ → ℝ), (∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Ici 0) x) →
      ∀ x ∈ Ioo a b, HasDerivAt f (derivWithin f (Ici 0) x) x := by
    intro f hf x hx
    have hn : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds (hx0 x hx)
    rw [derivWithin_of_mem_nhds hn]
    exact ((hf x (Ioo_subset_Icc_self hx)).differentiableAt hn).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (flowTime L)
    (fun x => derivWithin (flowTime L) (Ici 0) x) hlt
    (fun x hx => (hdT x hx).continuousWithinAt.mono hsub) (hHD _ hdT)
    F (fun x => derivWithin F (Ici 0) x)
    (fun x hx => (hdF x hx).continuousWithinAt.mono hsub) (hHD _ hdF)
  have hc0 := hx0 c hc
  have hder : derivWithin (flowTime L) (Ici 0) c = flowG L c * chiReal L c :=
    derivWithin_flowTime hc0.le (hxc c hc)
  have hpos : 0 < derivWithin (flowTime L) (Ici 0) c := by
    rw [hder]; exact mul_pos (hG c hc) (chiReal_pos (hxc c hc))
  have hK' := hK c hc
  have heq : F b - F a = (flowTime L b - flowTime L a) *
      (derivWithin F (Ici 0) c / derivWithin (flowTime L) (Ici 0) c) := by
    field_simp
    linarith
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.2 hmono), mul_comm]
  exact mul_le_mul_of_nonneg_right hK' (sub_nonneg.2 hmono)

theorem log_ratio {x y E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlog : |Real.log x - Real.log y| ≤ E) (hE : E ≤ 1) :
    |x / y - 1| ≤ 2 * E := by
  rw [← Real.exp_log (div_pos hx hy), Real.log_div hx.ne' hy.ne']
  exact (Real.abs_exp_sub_one_le (hlog.trans hE)).trans
    (mul_le_mul_of_nonneg_left hlog (by norm_num))

theorem log_coupling {L : ℕ} {x : ℝ}
    (hv : 0 < flowV L x) (hs : 0 < flowS L x) :
    Real.log (flowLambda L x) = Real.log continuumC4 +
      2 * Real.log (flowV L x) - 3 * Real.log (flowS L x) := by
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  rw [flowLambda, Real.log_mul hc.ne' (div_pos (pow_pos hv _) (pow_pos hs _)).ne',
    Real.log_div (pow_ne_zero _ hv.ne') (pow_ne_zero _ hs.ne'), Real.log_pow, Real.log_pow]
  norm_num
  ring

theorem variance_ge {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hB : (β : ℝ) ≤ flowB L β) :
    (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β := by
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hV := (flowV_pos hsub).le
  rcases eq_or_lt_of_le (flowG_nonneg hsub) with hzero | hG
  · simpa [← hzero] using hV
  have hle : (β : ℝ) * flowG L β ≤ Real.sqrt (flowV L β) := (le_div_iff₀ hG).mp hB
  rw [← mul_pow, ← Real.sq_sqrt hV]
  exact pow_le_pow_left₀ (mul_nonneg β.coe_nonneg hG.le) hle 2

/-- Smallness of `κ j log (1/j)` for small `j`. -/
theorem small_exists (κ : ℝ) :
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℝ, 0 < j → j < j₀ → κ * j * Real.log (1 / j) < 1 / 2 := by
  have hlim : Tendsto (fun d : ℝ => κ * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, zero_mul, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul κ).neg
  have hsm : ∀ᶠ d : ℝ in 𝓝[>] 0, κ * d * Real.log (1 / d) < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsm
  refine ⟨min η (1 / 2), ⟨lt_min hη (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun j hj hjη => hηs ⟨hj, lt_of_lt_of_le hjη (min_le_left _ _)⟩⟩

theorem exp_neg_time {L : ℕ} {x y : ℝ} (hx : ENNReal.ofReal x < criticalIntensity L)
    (hy : ENNReal.ofReal y < criticalIntensity L) :
    Real.exp (-(flowTime L x - flowTime L y)) = chiReal L y / chiReal L x := by
  simp only [flowTime]
  rw [neg_sub, Real.exp_sub, Real.exp_log (chiReal_pos hy), Real.exp_log (chiReal_pos hx)]

/-- Logarithmic comparisons of `G`, `V`, `λ` between two points of the window. -/
theorem window_logs {L : ℕ} (hL : 1 ≤ L) {a b K : ℝ}
    (hblk : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → a ≤ flowTime L x →
      flowTime L x ≤ b →
      0 < (x : ℝ) ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧ 0 < flowV L x ∧
      |gRate L x| ≤ K ∧ |vRate L x| ≤ K ∧
      |timeDeriv L (flowLambda L) x / flowLambda L x| ≤ K)
    {βs β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hle : βs ≤ β)
    (hsa : a ≤ flowTime L βs) (hβb : flowTime L β ≤ b) :
    |Real.log (flowG L β) - Real.log (flowG L βs)| ≤ K * (flowTime L β - flowTime L βs) ∧
    |Real.log (flowV L β) - Real.log (flowV L βs)| ≤ K * (flowTime L β - flowTime L βs) ∧
    |Real.log (flowLambda L β) - Real.log (flowLambda L βs)| ≤
      K * (flowTime L β - flowTime L βs) := by
  have hbr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hle' : (βs : ℝ) ≤ β := hle
  have hx : ∀ x ∈ Icc (βs : ℝ) β, ∃ (hx0 : 0 < x) (hxc : ENNReal.ofReal x < criticalIntensity L),
      0 < flowLambda L x ∧ 0 < flowG L x ∧ 0 < flowV L x ∧ |gRate L x| ≤ K ∧ |vRate L x| ≤ K ∧
      |timeDeriv L (flowLambda L) x / flowLambda L x| ≤ K ∧
      DifferentiableWithinAt ℝ (flowG L) (Ici 0) x ∧
      DifferentiableWithinAt ℝ (fun y => Real.log (flowV L y)) (Ici 0) x ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Ici 0) x := by
    intro x hxm
    have hx0' : 0 ≤ x := βs.coe_nonneg.trans hxm.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hxm.2).trans_lt hbr
    let x' : ℝ≥0 := ⟨x, hx0'⟩
    have hx'c : (x' : ℝ≥0∞) < criticalIntensity L := by
      have h : ENNReal.ofReal ((x' : ℝ≥0) : ℝ) < criticalIntensity L := hxc
      rwa [ENNReal.ofReal_coe_nnreal] at h
    have t1 : a ≤ flowTime L x :=
      hsa.trans (Auxiliary269.flowTime_mono_real βs.coe_nonneg hxm.1 hxc)
    have t2 : flowTime L x ≤ b := (Auxiliary269.flowTime_mono_real hx0' hxm.2 hbr).trans hβb
    obtain ⟨hp, hl, hg, hv, r1, r2, r3⟩ := hblk x' hx'c t1 t2
    have hx'pos : 0 < x' := hp
    have hGd := (g_forcing_identity hL hx'c).1
    obtain ⟨-, -, -, -, hVd, -⟩ := moment_generator hL hx'c
    have hLd := (lambda_flow hL hx'pos hx'c).1
    exact ⟨hp, hxc, hl, hg, hv, r1, r2, r3, hGd, hVd, hLd⟩
  have hmono := Auxiliary269.flowTime_mono_real βs.coe_nonneg hle' hbr
  have hdT : ∀ x ∈ Icc (βs : ℝ) β, DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x := by
    intro x hxm
    obtain ⟨hx0, hxc, -, hg, -⟩ := hx x hxm
    refine differentiableWithinAt_of_derivWithin_ne_zero ?_
    rw [derivWithin_flowTime hx0.le hxc]
    exact (mul_pos hg (chiReal_pos hxc)).ne'
  have hGp : ∀ x ∈ Ioo (βs : ℝ) β, 0 < flowG L x := by
    intro x hxm
    obtain ⟨-, -, -, hg, -⟩ := hx x (Ioo_subset_Icc_self hxm)
    exact hg
  refine ⟨?_, ?_, ?_⟩
  · refine seg_gen (fun y => Real.log (flowG L y)) K βs.coe_nonneg hle' hbr hmono hdT ?_ hGp ?_
    · intro x hxm
      obtain ⟨-, -, -, hg, -, -, -, -, hGd, -⟩ := hx x hxm
      exact hGd.log hg.ne'
    · intro x hxm
      obtain ⟨-, -, -, -, -, r1, -⟩ := hx x (Ioo_subset_Icc_self hxm)
      exact r1
  · refine seg_gen (fun y => Real.log (flowV L y)) K βs.coe_nonneg hle' hbr hmono hdT ?_ hGp ?_
    · intro x hxm
      obtain ⟨-, -, -, -, -, -, -, -, -, hVd, -⟩ := hx x hxm
      exact hVd
    · intro x hxm
      obtain ⟨-, -, -, -, -, -, r2, -⟩ := hx x (Ioo_subset_Icc_self hxm)
      exact r2
  · refine seg_gen (fun y => Real.log (flowLambda L y)) K βs.coe_nonneg hle' hbr hmono hdT ?_ hGp ?_
    · intro x hxm
      obtain ⟨-, -, hl, -, -, -, -, -, -, -, hLd⟩ := hx x hxm
      exact hLd.log hl.ne'
    · intro x hxm
      obtain ⟨hx0, hxc, hl, -, -, -, -, r3, -, -, hLd⟩ := hx x (Ioo_subset_Icc_self hxm)
      have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) x := uniqueDiffOn_Ici 0 x hx0.le
      rw [(hLd.hasDerivWithinAt.log hl.ne').derivWithin hU]
      have : timeDeriv L (flowLambda L) x / flowLambda L x =
          derivWithin (flowLambda L) (Ici 0) x / flowLambda L x /
            derivWithin (flowTime L) (Ici 0) x := by
        rw [timeDeriv, div_right_comm]
      rw [← this]
      exact r3

end Auxiliary2698

set_option linter.unusedVariables false in
/-- base:window -/
theorem scale_window_comparisons_on_history
    (W : ℝ) (hW : 0 ≤ W)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        (∀ βs : ℝ≥0, βs ≤ β →
          flowTime L β - flowTime L βs ≤ W * Real.log (1 / j) →
          let ε := C * j * Real.log (1 / j)
          let h := flowTime L β - flowTime L βs
          S βs ∧
          flowLambda L βs ≤ 2 * flowLambda L β ∧
          |flowG L βs / flowG L β - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L β * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j ∧
        lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j := by
  intro M
  obtain ⟨j₀, hj₀, hsm⟩ := Auxiliary2698.small_exists (C₀ * (W + 1))
  refine ⟨1, le_rfl, W + 1, by linarith, 2 * (C₀ * (W + 1)), by positivity, j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hjj₀ htime Site S hblock _hsmall βa _hβa _hta β hβS hlook
  have hjlt : j < 1 := hjj₀.trans hj₀.2
  have hL0 : 0 ≤ Real.log (1 / j) := Real.log_nonneg (one_le_one_div hj hjlt.le)
  have hκ := hsm j hj hjj₀
  have hpt : ∀ x : ℝ≥0, S x → 0 < (x : ℝ) ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      0 < flowV L x ∧ |gRate L x| ≤ C₀ * j ∧ |vRate L x| ≤ C₀ * j ∧
      |timeDeriv L (flowLambda L) x / flowLambda L x| ≤ C₀ * j := by
    intro x hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := hblock x hx
    have hl : 0 < flowLambda L x := lt_of_lt_of_le (mul_pos hc₀ hj) h1
    have a1 := abs_nonneg (gRate L x)
    have a2 := abs_nonneg (vRate L x)
    have a3 := abs_nonneg (uRate L x)
    have a4 := abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)
    refine ⟨by linarith, hl, lt_of_lt_of_le hc₀ h3, lt_of_lt_of_le hc₀ h5, ?_, ?_, ?_⟩ <;>
      linarith
  obtain ⟨hβc, hβt⟩ : (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Icc a b := id hβS
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := hblock β hβS
  have hQ := (deficit_positivity hL hβc).2.2.2.2.2.2.2.2
  have hP : 0 ≤ (lossP L β).toReal := ENNReal.toReal_nonneg
  have hD : 0 < flowG L β ^ 2 * chiReal L β ^ 3 :=
    mul_pos (pow_pos (lt_of_lt_of_le hc₀ h3) 2) (pow_pos (chiReal_pos hβr) 3)
  have hCj : C₀ * j ≤ 2 * (C₀ * (W + 1)) * j := by
    have : 0 ≤ C₀ * j * (2 * W + 1) := by positivity
    nlinarith
  refine ⟨?_, Auxiliary2698.variance_ge hβc (beta_le_flowB hL hβc), ?_, ?_⟩
  · intro βs hle hwin
    dsimp only
    have hle' : (βs : ℝ) ≤ β := hle
    have hsa : a ≤ flowTime L βs := by linarith only [hlook, hwin, hL0]
    have hsb : flowTime L βs ≤ flowTime L β := Auxiliary269.flowTime_mono_real βs.coe_nonneg hle' hβr
    have hsc : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hle).trans_lt hβc
    have hsr : ENNReal.ofReal (βs : ℝ) < criticalIntensity L := by simpa using hsc
    have hSs : S βs := ⟨hsc, hsa, hsb.trans hβt.2⟩
    obtain ⟨hg, hv, hlam⟩ := Auxiliary2698.window_logs hL (K := C₀ * j) (a := a) (b := b)
      (fun x hx t1 t2 => hpt x ⟨hx, t1, t2⟩) hβc hle hsa hβt.2
    have hh0 : 0 ≤ flowTime L β - flowTime L βs := sub_nonneg.mpr hsb
    have hE : C₀ * j * (flowTime L β - flowTime L βs) ≤
        C₀ * (W + 1) * (j * Real.log (1 / j)) := by
      calc C₀ * j * (flowTime L β - flowTime L βs) ≤ C₀ * j * (W * Real.log (1 / j)) :=
            mul_le_mul_of_nonneg_left hwin (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C₀ * j * Real.log (1 / j) := by positivity
            nlinarith
    have hE1 : C₀ * j * (flowTime L β - flowTime L βs) ≤ 1 / 2 := by
      have : C₀ * (W + 1) * (j * Real.log (1 / j)) =
          C₀ * (W + 1) * j * Real.log (1 / j) := by ring
      linarith
    have hEε : 2 * (C₀ * j * (flowTime L β - flowTime L βs)) ≤
        2 * (C₀ * (W + 1)) * j * Real.log (1 / j) := by nlinarith [hE]
    obtain ⟨-, hlamβ, hGβ, hVβ, -⟩ := hpt β hβS
    obtain ⟨hpos, hlams, hGs, hVs, -⟩ := hpt βs hSs
    have hSβ : 0 < flowS L β := flowS_pos hL (hpt β hβS).1 hβr
    have hSs' : 0 < flowS L βs := flowS_pos hL hpos hsr
    have hlogS : |Real.log (flowS L βs) - Real.log (flowS L β)| ≤
        C₀ * j * (flowTime L β - flowTime L βs) := by
      have eβ := Auxiliary2698.log_coupling hVβ hSβ
      have es := Auxiliary2698.log_coupling hVs hSs'
      obtain ⟨g1, g2⟩ := abs_le.mp hv
      obtain ⟨l1, l2⟩ := abs_le.mp hlam
      rw [abs_le]
      constructor <;> linarith
    refine ⟨hSs, ?_, ?_, ?_, ?_⟩
    · have hr := Auxiliary2698.log_ratio (E := C₀ * j * (flowTime L β - flowTime L βs)) hlams hlamβ (by rw [abs_sub_comm]; exact hlam)
        (by linarith)
      have := (abs_le.mp hr).2
      have h2 : flowLambda L βs / flowLambda L β ≤ 2 := by linarith
      rwa [div_le_iff₀ hlamβ] at h2
    · exact (Auxiliary2698.log_ratio (E := C₀ * j * (flowTime L β - flowTime L βs)) hGs hGβ (by rw [abs_sub_comm]; exact hg) (by linarith)).trans
        hEε
    · have hχs := chiReal_pos hsr
      have hχ := chiReal_pos hβr
      have hexp := Auxiliary2698.exp_neg_time hβr hsr
      have exi : xiSqReal L βs / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L βs))) =
          flowS L βs / flowS L β := by
        rw [hexp, show xiSqReal L βs = flowS L βs * chiReal L βs by
            rw [flowS]; field_simp,
          show xiSqReal L β = flowS L β * chiReal L β by rw [flowS]; field_simp]
        field_simp
      rw [exi]
      exact (Auxiliary2698.log_ratio (E := C₀ * j * (flowTime L β - flowTime L βs)) hSs' hSβ hlogS (by linarith)).trans hEε
    · have hχs := chiReal_pos hsr
      have hχ := chiReal_pos hβr
      have hexp := Auxiliary2698.exp_neg_time hβr hsr
      have exz : zetaReal L βs / (zetaReal L β *
          Real.exp (-2 * (flowTime L β - flowTime L βs))) = flowV L βs / flowV L β := by
        rw [show -2 * (flowTime L β - flowTime L βs) =
            -(flowTime L β - flowTime L βs) + -(flowTime L β - flowTime L βs) by ring,
          Real.exp_add, hexp, show zetaReal L βs = flowV L βs * chiReal L βs ^ 2 by
            rw [flowV]; field_simp,
          show zetaReal L β = flowV L β * chiReal L β ^ 2 by rw [flowV]; field_simp]
        field_simp
      rw [exz]
      exact (Auxiliary2698.log_ratio (E := C₀ * j * (flowTime L β - flowTime L βs)) hVs hVβ (by rw [abs_sub_comm]; exact hv) (by linarith)).trans hEε
  · have h1' : (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤
        ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) :=
      div_le_div_of_nonneg_right (by linarith) hD.le
    exact h1'.trans (h11.trans hCj)
  · have h1' : lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤
        ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) :=
      div_le_div_of_nonneg_right (by linarith) hD.le
    exact h1'.trans (h11.trans hCj)

end Z6
