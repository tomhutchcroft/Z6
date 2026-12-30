module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux2
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux3
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux4
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.DeletedTwoPointPositiveSourceDecompositionAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2

/-! # The common-boundary scale sum from the six inputs and a standing supply -/

public section
open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6.Auxiliary2474

/-- The proportional share of a source below its majorant, with the propagator at most two. -/
private theorem frac_le {f b g e χ : ℝ} (hf₂ : f ≤ 2) (hb₀ : 0 ≤ b)
    (hb : b ≤ g + e) (hg : 0 ≤ g) (he : 0 ≤ e) (hχ : 0 < χ) :
    f * b * g / ((g + e) * χ) ≤ 2 * g / χ := by
  rcases (add_nonneg hg he).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, div_zero]; positivity
  · rw [div_le_div_iff₀ (by positivity) hχ]
    have : f * b ≤ 2 * (g + e) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hg hχ.le)]

/-- The value `x ^ 6` as a real power. -/
private theorem rpow_six (x : ℝ) : x ^ (6 : ℝ) = x ^ 6 := by norm_cast

private theorem sum_R {a h : Fin 2 → ℝ} {A D G V Ce E : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hh : ∀ i, 0 ≤ h i) (hG : 0 < G) (hV : 0 < V) (hCe : 0 ≤ Ce) (hE : 0 ≤ E) :
    (∑ i : Fin 2, ∑ j : Fin 2, ENNReal.ofReal (A * D * h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + 2 * (h i * V ^ ((a i + a j) / 2))) + Ce * E)) ≤
    ENNReal.ofReal (2 * A * D * (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + 4 * Ce * E) := by
  have hX (i j : Fin 2) : 0 ≤ h i ^ (1 / (1 + a i)) * G ^ (a i / (1 + a i)) * V ^ (a j / 2) := by
    have := hh i; positivity
  have hY (i j : Fin 2) : 0 ≤ h i * V ^ ((a i + a j) / 2) := by have := hh i; positivity
  have hn (i j : Fin 2) : 0 ≤ 2 * A * D * (h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + Ce * E := by
    have := hh j; have := hX i j; have := hY i j; positivity
  have hterm (i j : Fin 2) : ENNReal.ofReal (A * D * h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + 2 * (h i * V ^ ((a i + a j) / 2))) + Ce * E) ≤
      ENNReal.ofReal (2 * A * D * (h j * (h i ^ (1 / (1 + a i)) *
        G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + Ce * E) := by
    apply ENNReal.ofReal_le_ofReal
    have hPX := mul_nonneg (mul_nonneg (mul_nonneg hA hD) (hh j)) (hX i j)
    nlinarith
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_two]
  rw [← ENNReal.ofReal_add (hn 0 0) (hn 0 1), ← ENNReal.ofReal_add (hn 1 0) (hn 1 1),
    ← ENNReal.ofReal_add (add_nonneg (hn 0 0) (hn 0 1)) (add_nonneg (hn 1 0) (hn 1 1))]
  congr 1
  ring

private theorem core (h_dyadic_spatial_row_rate : SpatialIn)
    (h_dyadic_earlier_row_rate : EarlierIn) (h_dyadic_two_source_majorants : MajorIn)
    (h_common_boundary_bulk_arm_norms : BulkIn)
    (h_common_boundary_entry_and_exceptional_remainder : RemainderIn)
    (h_incoming_two_point_positive_mixture : MixtureIn)
    (hsupply : ∃ Cb CopAbs : ℝ, ∀ τ > (0 : ℝ),
      ∃ radius a cut CI Cweak Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ, ∃ Crow : ℝ,
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T : ℝ),
        EntryHistory L δ M c₀ K K' T →
        EntryStanding L δ M c₀ K K' T Cb CopAbs 0 0 Cop Cprofile Cmark Cform
          CI Cweak τ radius a 1 1 1 1 1 1 1 0 radius a cut
          Crow Crow Crow Crow Crow Crow Crow Crow)
    (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let V := flowV L β
        let d := flowLambda L β
        let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
        let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
          ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        rowNorm Φ 100 ≤ ENNReal.ofReal (C * d ^ (-ε) *
          (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
            G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + C * d ^ 3) := by
  classical
  let loss : ℝ := min ε 1 / 64
  have hloss : 0 < loss := div_pos (lt_min hε (by norm_num)) (by norm_num)
  have hk : 0 < (48 : ℝ) := by norm_num
  have hm : 1 ≤ (100 : ℕ) := by decide
  obtain ⟨P, cSrc, Cextra, hP, hcSrc, hCextra, Lextra, hextra⟩ :=
    h_common_boundary_entry_and_exceptional_remainder loss hloss δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cbulk, ηbulk, hCbulk, hηbulk, Lbulk, hbulk⟩ :=
    h_common_boundary_bulk_arm_norms 48 (2 * cSrc) loss hk (by positivity) hloss
      δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cmajor, hCmajor, Lmajor, hmajor⟩ :=
    h_dyadic_two_source_majorants 48 cSrc hk hcSrc loss hloss δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cb, CopAbs, hsupply⟩ := hsupply
  obtain ⟨ηspace, hηspace, hspace⟩ :=
    h_dyadic_spatial_row_rate 48 cSrc hk hcSrc 100 hm loss hloss
      Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨ηearly, hηearly, hearly⟩ :=
    h_dyadic_earlier_row_rate 48 cSrc hk hcSrc 100 hm loss hloss 6 2
      (by norm_num) (by norm_num) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  let η := min (min ηspace ηearly) (min ηbulk loss)
  have hη : 0 < η := lt_min (lt_min hηspace hηearly) (lt_min hηbulk hloss)
  let q₀ := 3 + η / 2
  have hq₀ : 3 < q₀ := lt_add_of_pos_right 3 (half_pos hη)
  have hq₀η : q₀ < 3 + η := add_lt_add_right (half_lt_self hη) 3
  have hqspace : q₀ < 3 + ηspace := hq₀η.trans_le
    (add_le_add_right ((min_le_left _ _).trans (min_le_left _ _)) _)
  have hqearly : q₀ < 3 + ηearly := hq₀η.trans_le
    (add_le_add_right ((min_le_left _ _).trans (min_le_right _ _)) _)
  have hqbulk : q₀ ∈ Set.Icc (3 : ℝ) (3 + ηbulk) := ⟨hq₀.le, hq₀η.le.trans
    (add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _)⟩
  obtain ⟨τspace, hτspace, hspace⟩ := hspace M q₀ hq₀ hqspace
  obtain ⟨τearly, hτearly, hearly⟩ := hearly M q₀ hq₀ hqearly loss hloss
  obtain ⟨τmix, hτmix, hmix⟩ := h_incoming_two_point_positive_mixture 48 hk P hP
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  clear h_dyadic_spatial_row_rate h_dyadic_earlier_row_rate h_dyadic_two_source_majorants
    h_common_boundary_bulk_arm_norms h_common_boundary_entry_and_exceptional_remainder
    h_incoming_two_point_positive_mixture
  let τ := min τspace (min τearly τmix)
  have hτ : 0 < τ := lt_min hτspace (lt_min hτearly hτmix)
  obtain ⟨radius, ae, cut, CI, Cweak, Cop, Cprofile, Cmark, Cform, Crow, Lstanding, hst⟩ :=
    hsupply τ hτ
  obtain ⟨Cspace, hCspace, Lspace, hspace⟩ :=
    hspace τ hτ (min_le_left _ _) 0 0 1 1 0 radius ae radius ae cut CI Cweak Cop Cprofile Cmark Cform
      Crow Crow Crow Crow Crow Crow Crow Crow
  obtain ⟨n, hn, Cearly, hCearly, Learly, hearly⟩ :=
    hearly τ hτ ((min_le_right _ _).trans (min_le_left _ _))
      0 0 1 1 0 radius ae radius ae cut CI Cweak Cop Cprofile Cmark Cform
      Crow Crow Crow Crow Crow Crow Crow Crow 1 (by norm_num)
  obtain ⟨Cmix, hCmix, Lmix, hmix⟩ :=
    hmix τ hτ ((min_le_right _ _).trans (min_le_right _ _))
      0 0 1 1 0 radius ae radius ae cut CI Cweak Cop Cprofile Cmark Cform
      Crow Crow Crow Crow Crow Crow Crow Crow
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lwindow, hwindow⟩ :=
    stopped_scale_window 48 1 hk.le (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Ltight, htight⟩ := Auxiliary350.small Cw hc₀
  let d₁ := min (min (Real.exp (-384)) ((c ^ 2 / 4) ^ (5 / 2 : ℝ))) (1 / (3 * Cbulk))
  have hd₁ : 0 < d₁ := lt_min (lt_min (Real.exp_pos _) (by positivity)) (by positivity)
  obtain ⟨Lsmall, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ hd₁
  let Q := (5 / loss) ^ 5
  let Ncoef := (48 / Real.log 2 + 1) * Q
  let D := 2 * cSrc * 16 * 48 * Q
  let A := 1 + Cspace * Cmajor * Cbulk * Q + Cearly * Cbulk
  let C := 4 * Ncoef * D * (A + Cearly) + Cextra
  have hNcoef : 0 < Ncoef := by unfold Ncoef Q; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hD : 0 < D := by unfold D Q; positivity
  have hA : 0 < A := by unfold A Q; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, max 1 (max Lextra (max Lbulk (max Lmajor (max Lstanding
    (max Lspace (max Learly (max Lmix (max Lwindow (max Ltight Lsmall))))))))), ?_⟩
  intro L hL T hist β hβ hentry hT G V d rowNorm Jμ Φ a h
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLextra, hLbulk, hLmajor, hLstanding, hLspace, hLearly,
    hLmix, hLwindow, hLtight, hLsmall⟩ := hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hβ hentry hT
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hβhalf]) hβ'
  obtain ⟨hdquarter, hdc, hdlogC⟩ := htight L hLtight hL1 d hd hdj
  have hdle : d ≤ d₁ := hdj.trans (hsmall L hLsmall hL1)
  have hsmall3 : 3 * Cbulk * d ≤ 1 := by
    have h3 := hdle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith only [h3]
  replace hdle : d ≤ min (Real.exp (-384)) ((c ^ 2 / 4) ^ (5 / 2 : ℝ)) := hdle.trans (min_le_left _ _)
  have hdle1 : d ≤ 1 := by linarith only [hdquarter]
  let H₀ := Real.log (1 / d)
  have hH₀ : 384 ≤ H₀ := by
    have hdexp : d ≤ Real.exp (-384) := hdle.trans (min_le_left ..)
    have htlog := Real.log_le_log hd hdexp
    rw [Real.log_exp] at htlog
    simpa only [H₀, one_div, Real.log_inv, le_neg] using htlog
  have hwindow := hwindow L hLwindow T hist
  have hβmid : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (sq_nonneg (entryR L))).trans hentry
  obtain ⟨_, _, _, hG, hV, _⟩ := hwindow.2.2 β hβ hβmid hT
  have hGpos : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hVd : d ≤ V := by
    have hc2 : d ^ (2 / 5 : ℝ) ≤ c ^ 2 / 4 := by
      have hp := Real.rpow_le_rpow hd.le (hdle.trans (min_le_right ..)) (by norm_num : 0 ≤ (2 / 5 : ℝ))
      rw [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num,
        Real.rpow_one] at hp
      exact hp
    calc
      d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ (0.974 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hdle1 (by norm_num)
      _ = d ^ (2 / 5 : ℝ) * d ^ (0.574 : ℝ) := by
        rw [← Real.rpow_add hd, show (2 / 5 : ℝ) + 0.574 = 0.974 by norm_num]
      _ ≤ (c ^ 2 / 4) * d ^ (0.574 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) ^ 2 * (c * d ^ (0.287 : ℝ)) ^ 2 := by
        rw [show (0.574 : ℝ) = 0.287 * 2 by norm_num, Real.rpow_mul hd.le, Real.rpow_ofNat]
        ring
      _ ≤ (β : ℝ) ^ 2 * G ^ 2 := by gcongr
      _ ≤ V := hV
  let χ := chiReal L β
  let v₀ := d ^ (48 : ℝ)
  let x₀ := v₀ * χ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hv₀ : 0 < v₀ := Real.rpow_pos_of_pos hd _
  have hx₀ : 0 < x₀ := mul_pos hv₀ hχ
  have hx₀χ : x₀ ≤ χ := mul_le_of_le_one_left hχ.le (Real.rpow_le_one hd.le hdle1 hk.le)
  have hst := hst L hLstanding δ M c₀ K K' T hist
  obtain ⟨B, hBβ, hBc, hB, hmix⟩ := hmix L hLmix T hst β hβ hentry hT
  have hinv (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) :
      B s ≤ β ∧ chiReal L (B s) = s := ⟨(hB s hs).1, (hB s hs).2.1⟩
  obtain ⟨he₁, he₆, err, herrm, herr, herr₂, hent, hextra⟩ :=
    hextra L hLextra T hist β hβ hentry hT B hinv
  have hmajor := hmajor L hLmajor T hist β hβ hentry hT B hinv
  let B' : ℝ → ℝ≥0 := fun y => B (max x₀ (min y χ))
  have hB'eq (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : B' s = B s := by
    simp only [B', min_eq_left hs.2, max_eq_right hs.1]
  have hB'c : Continuous B' := hBc.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun y => ⟨le_max_left _ _, max_le hx₀χ (min_le_right _ _)⟩
  have hinv' (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : B' s ≤ β ∧ chiReal L (B' s) = s := by
    rw [hB'eq s hs]; exact hinv s hs
  have hbulk := hbulk L hLbulk T hist β hβ hentry hT B' hinv'
  have hspace := hspace L hLspace T hst β hβ hentry hT B hinv
  have hearly := hearly L hLearly T hst β hβ hentry hT B hinv
  let qPart (i : Fin 2) (b : ℝ≥0) (x : ScaleSite) :=
    let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
      flowLambda L b ^ (-(1/8) : ℝ)}
    let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
    if i = 0 then low else markedKernel L b x - low
  let H (s : ℝ) := Real.log (1 / flowLambda L (B s))
  let τ (s : ℝ) (U : Finset ScaleSite) (x y : ScaleSite) := (twoPointOff L (B s) U x y).toReal
  let coeff (s : ℝ) (U : Finset ScaleSite) (x y : ScaleSite) :=
    if τ s U x y = 0 then 0 else min ((H s ^ 2)⁻¹) (s * sigmaOff L (B s) U x y / τ s U x y)
  let source (s : ℝ) (U : Finset ScaleSite) (x y : ScaleSite) :=
    sigmaOff L (B s) U x y - coeff s U x y * τ s U x y / s
  let factor (s : ℝ) (U : Finset ScaleSite) (x y : ScaleSite) :=
    Real.exp (∫ r in s..χ, coeff r U x y / r)
  let good (i : Fin 2) (s : ℝ) (x : ScaleSite) := cSrc * H s ^ 4 * qPart i (B s) x
  have hqsum (b : ℝ≥0) (x : ScaleSite) :
      qPart 0 b x + qPart 1 b x = markedKernel L b x := by
    simp [qPart]
  have hgood (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) (U : Finset ScaleSite) (x y : ScaleSite) :
      0 ≤ err s U x y ∧ source s U x y ≤ good 0 s (y - x) + good 1 s (y - x) + err s U x y := by
    have he := herr s hs U x y
    change 0 ≤ err s U x y ∧ source s U x y ≤
      cSrc * H s ^ 4 * markedKernel L (B s) (y - x) + err s U x y at he
    simpa only [good, ← mul_add, hqsum] using he
  obtain ⟨hcoeff, hmarkedInt, hmajor⟩ := hmajor
  have hmajor := hmajor err herrm hgood
  have hspace := hspace err herrm hgood
  have hearly := hearly err herrm hgood
  obtain ⟨mixErr, _, hmixSource, _, _, _, _, _⟩ := hmix
  have hsource₀ (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) (U : Finset ScaleSite) (x y : ScaleSite) :
      0 ≤ source s U x y := (hmixSource U x y s hs).1
  have hσ₀ (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) (U : Finset ScaleSite) (x y : ScaleSite) :
      0 ≤ sigmaOff L (B s) U x y := (hsource₀ s hs U x y).trans (hmixSource U x y s hs).2.1
  have hsub (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : (B s : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hinv s hs).1).trans_lt hβ
  have hχinv (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : chiReal L (B s) = s := (hinv s hs).2
  obtain ⟨_, _, hmono, hcomp, _⟩ := hwindow.2.1 β hβ hentry hT
  have hGlower (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) :
      min (1 / 2) (c * d ^ (0.287 : ℝ)) ≤ flowG L (B s) := by
    rcases le_total (flowTime L (B s)) (entryS0 L) with ht | ht
    · exact (min_le_left _ _).trans (hist.2 _ (hsub s hs) (hB s hs).2.2 ht).1
    · exact (min_le_right _ _).trans (hG.trans (hmono _ (hinv s hs).1 ht).1)
  let aG := min (1 / 2) (c * d ^ (0.287 : ℝ))
  have haG : 0 < aG := lt_min (by norm_num) (by positivity)
  have hpos (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : 0 < B s := by
    by_contra! hz
    have hs₀ : 0 < entryS0 L / 2 :=
      half_pos (sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL1)))
    have hb0 : B s = 0 := le_antisymm hz (by positivity)
    have ht := (hB s hs).2.2
    rw [hb0, NNReal.coe_zero, Auxiliary745.flowTime_zero] at ht
    exact hs₀.not_ge ht
  have hlogWidth : Real.log (χ / x₀) = 48 * H₀ := by
    rw [show χ / x₀ = 1 / v₀ by unfold x₀; field_simp]
    simp only [v₀, H₀, one_div, Real.log_inv, Real.log_rpow hd]
    ring
  have hfactor (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) (U : Finset ScaleSite) (x y : ScaleSite) :
      factor s U x y ≤ 2 := by
    have hwidth : Real.log (χ / s) ≤ 48 * H₀ := by
      rw [← hlogWidth]
      exact Real.log_le_log (div_pos hχ (hx₀.trans_le hs.1))
        (div_le_div_of_nonneg_left hχ.le hx₀ hs.1)
    refine scale_propagator_bound (hx₀.trans_le hs.1) hs.2 hH₀ hwidth (hcoeff s hs U x y) ?_
    intro r hr
    have hr' : r ∈ Set.Icc x₀ χ := ⟨hs.1.trans hr.1, hr.2⟩
    have hdata := Auxiliary350.window (d := d) (x := χ) (W := 48) hist hc₀ hχ rfl hd hdquarter hdc hdj hdlogC hk
      (fun γ hγ ht => (hmono γ hγ ht).2.2.2)
      (fun γ hγ hlag => ⟨(hcomp γ hγ hlag).1, (hcomp γ hγ hlag).2.2.1⟩)
      (hsub r hr') (hinv r hr').1 (hB r hr').2.2 (by rw [hχinv r hr']; exact hr'.1)
    have hHlower : H₀ / 2 ≤ H r := by linarith only [hdata.2.2.2.2]
    have hcoef : coeff r U x y ≤ (H r ^ 2)⁻¹ := by
      unfold coeff
      split_ifs
      · positivity
      · exact min_le_left _ _
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right (hcoef.trans ?_) (inv_nonneg.mpr (hx₀.trans_le hr'.1).le)
    rw [show 4 / H₀ ^ 2 = ((H₀ / 2) ^ 2)⁻¹ by field_simp; ring]
    exact (inv_le_inv₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))).2
      (pow_le_pow_left₀ (by linarith) hHlower 2)
  let S := ∑' z, interaction L z
  have hS : 0 ≤ S := tsum_nonneg (Bridge.interaction_nonneg L)
  have hσbound (s : ℝ) (hs : s ∈ Set.Ioo x₀ χ) (U : Finset ScaleSite) (x y : ScaleSite) :
      |sigmaOff L (B s) U x y| ≤ (Real.toNNReal (aG⁻¹ * S) : ℝ) := by
    have hs' := Set.Ioo_subset_Icc_self hs
    rw [Real.coe_toNNReal _ (by positivity), abs_of_nonneg (hσ₀ s hs' U x y)]
    have hGs : 0 < flowG L (B s) := haG.trans_le (hGlower s hs')
    exact (scale_sigma_upper hL1 (hsub s hs') hGs U x y).trans
      (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hGs haG).2 (hGlower s hs')) hS)
  have hvariation (U : Finset ScaleSite) (x y : ScaleSite) :
      IntervalIntegrable (fun s => factor s U x y * source s U x y) volume x₀ χ ∧
        τ χ U x y = factor x₀ U x y * τ x₀ U x y +
          ∫ s in x₀..χ, factor s U x y * source s U x y := by
    have hac := scale_history_ac hL1 hx₀χ hBc hsub hpos hχinv U x y fun s hs => hσbound s hs U x y
    refine scale_variation hac (hcoeff x₀ ⟨le_rfl, hx₀χ⟩ U x y) ?_
    rw [Set.uIoc_of_le hx₀χ]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ χ := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hne] with s hs hs'
    have hs'' : s ∈ Set.Ioo x₀ χ := ⟨hs'.1, lt_of_le_of_ne hs'.2 hs⟩
    rw [(scale_history_derivative hL1 hBc hsub hpos hχinv U x y hs'').deriv]
    unfold source τ
    ring
  let fullGood (s : ℝ) (x : ScaleSite) := cSrc * H s ^ 4 * markedKernel L (B s) x
  let arm (i : Fin 3) (U : Finset ScaleSite) (x y : ScaleSite) : ℝ≥0∞ :=
    if i = 0 then ENNReal.ofReal (factor x₀ U x y * τ x₀ U x y / χ)
    else ∫⁻ s in Set.Icc x₀ χ,
      ENNReal.ofReal (factor s U x y * source s U x y *
        (if i = 1 then fullGood s (y - x) else err s U x y) /
        ((fullGood s (y - x) + err s U x y) * χ))
  have hχcoe : ENNReal.ofReal χ = susceptibility L β := by
    rw [show χ = (susceptibility L β).toReal from chiReal_coe L β]
    exact ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne
  have hrow (U : Finset ScaleSite) (x y : ScaleSite) :
      twoPointOff L β U x y / susceptibility L β ≤ ∑ t, arm t U x y := by
    have hτfin : twoPointOff L β U x y ≠ ⊤ := measure_ne_top _ _
    have hgM : AEMeasurable (fun s => fullGood s (y - x)) (volume.restrict (Set.Icc x₀ χ)) := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact Auxiliary351.major_meas hBc L cSrc (y - x)
    have hv := hvariation U x y
    have hs := scale_normalized_split hχ hx₀χ
      (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) hv.1 hgM (herrm U x y)
      (fun s hs => by
        have hq : 0 ≤ markedKernel L (B s) (y - x) :=
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        refine ⟨mul_nonneg (Real.exp_pos _).le (hsource₀ s hs U x y),
          mul_nonneg (mul_nonneg hcSrc.le (by positivity)) hq, (herr s hs U x y).1, ?_⟩
        intro he
        have hb : source s U x y = 0 :=
          le_antisymm ((herr s hs U x y).2.trans_eq he) (hsource₀ s hs U x y)
        rw [hb, mul_zero]) hv.2
    rw [show τ χ U x y = (twoPointOff L β U x y).toReal by
      unfold τ
      rw [show B χ = β from hBβ],
      ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_toReal hτfin, hχcoe] at hs
    rw [hs]
    apply le_of_eq
    simp only [Fin.sum_univ_three, arm]
    norm_num
    ac_rfl
  have hinc (x : ScaleSite) : ENNReal.ofReal (normalizedTwoPoint L β x) ≤ ∑ t, arm t ∅ 0 x := by
    rw [normalizedTwoPoint, ENNReal.ofReal_div_of_pos hχ, hχcoe,
      ENNReal.ofReal_toReal (twoPoint_ne_top L β x), ← Auxiliary426.twoPointOff_empty]
    exact hrow ∅ 0 x
  let smoothed (i : Fin 3) (x : ScaleSite) :=
    ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)
  let test (i j : Fin 3) (x : ScaleSite) := ENNReal.ofReal (corrLength L β ^ 6) * smoothed i x *
    ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x - z))
  let size (t i j : Fin 3) := scale_moment (rootedLaw L β)
    (fun p => sourceRowRate L β (arm t) (test i j) p.1 p.2)
  have hexpand : rowNorm Φ 100 ≤ ∑ t, ∑ i, ∑ j, size t i j := scale_expand L β arm hrow hinc
  have hexcept : (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (Cextra * d ^ 3) := by
    simpa only [size, scale_moment, ENNReal.rpow_ofNat] using hextra
  have hsum : (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, size t i j) =
      size 1 1 1 + ∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j := by
    norm_num [Fin.sum_univ_three]
    ac_rfl
  let F := ∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
    G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))
  have hV₀ : 0 < V := hd.trans_le hVd
  have hh (i : Fin 2) : 0 ≤ h i := by fin_cases i <;> simp [h, twoSourceHeight]; positivity
  have hF : 0 ≤ F := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hi := hh i
    have hj := hh j
    positivity
  suffices hbulkSize : size 1 1 1 ≤
      ENNReal.ofReal ((C - Cextra) * d ^ (-ε) * F + (C - Cextra) * d ^ 3) by
    have hm : 0 ≤ C - Cextra := by unfold C; rw [add_sub_cancel_right]; positivity
    have hb := add_le_add hbulkSize hexcept
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hb
    refine (hexpand.trans_eq hsum).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    change _ ≤ C * d ^ (-ε) * F + C * d ^ 3
    nlinarith only [mul_nonneg hCextra.le (mul_nonneg (Real.rpow_nonneg hd.le (-ε)) hF)]
  let N := ⌊Real.log (χ / x₀) / Real.log 2⌋₊ + 1
  let z (k : Fin N) := χ / (2 : ℝ) ^ (k : ℕ)
  let block (k : Fin N) := Set.Icc (max x₀ (z k / 2)) (z k)
  obtain ⟨hz, hcover, hcount⟩ := scale_cover hx₀ hx₀χ
  let mass (U : Finset ScaleSite) (x y : ScaleSite) (s : ℝ) :=
    factor s U x y * source s U x y / χ
  let ρs (k : Fin N) (i : Fin 2) (U : Finset ScaleSite) (x y : ScaleSite) :=
    ∫⁻ s in block k, ENNReal.ofReal (mass U x y s *
      good i s (y - x) / (good 0 s (y - x) + good 1 s (y - x) + err s U x y))
  have hsplitGood (k : Fin N) (U : Finset ScaleSite) (x y : ScaleSite) :
      (∫⁻ s in block k, ENNReal.ofReal (mass U x y s *
        fullGood s (y - x) / (fullGood s (y - x) + err s U x y))) = ∑ i, ρs k i U x y := by
    let ν := volume.restrict (block k)
    have hsubset : block k ⊆ Set.Icc x₀ χ :=
      fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (hz k).2⟩
    have hle : ν ≤ volume.restrict (Set.Icc x₀ χ) := Measure.restrict_mono_set _ hsubset
    have hfI : IntegrableOn (fun s => factor s U x y * source s U x y) (Set.Icc x₀ χ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx₀χ).mp (hvariation U x y).1
    have hfM : AEMeasurable (mass U x y) ν := (hfI.div_const χ).aemeasurable.mono_measure hle
    have hgM : AEMeasurable (fun s => fullGood s (y - x)) ν := by
      apply AEMeasurable.mono_measure
        (μ := volume.restrict (Set.Icc x₀ χ)) _ hle
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact Auxiliary351.major_meas hBc L cSrc (y - x)
    let erow := ∫⁻ s in block k, ENNReal.ofReal (mass U x y s *
      err s U x y / (good 0 s (y - x) + good 1 s (y - x) + err s U x y))
    have hgoodSum (s : ℝ) : good 0 s (y - x) + good 1 s (y - x) = fullGood s (y - x) := by
      simp only [good, ← mul_add, hqsum, fullGood]
    have hidentity : (∑ i, ρs k i U x y) + erow = ∫⁻ s in block k, ENNReal.ofReal (mass U x y s) := by
      rw [Fin.sum_univ_two]
      exact (hmajor (z k) (hz k)).1 U x y
    have hfinite : erow ≠ ⊤ := by
      have ht : (∑ i, ρs k i U x y) + erow < ⊤ := by
        have hs := (hmajor (z k) (hz k)).2.1 U x y
        exact (show _ ≤ ENNReal.ofReal (2 * τ (z k) U x y / χ) by
          rw [Fin.sum_univ_two]
          exact hs).trans_lt ENNReal.ofReal_lt_top
      have he : erow ≤ (∑ i, ρs k i U x y) + erow := by rw [add_comm]; exact le_self_add
      exact (he.trans_lt ht).ne
    apply (ENNReal.add_left_inj hfinite).mp
    rw [hidentity]
    simp only [erow, hgoodSum]
    apply scale_split_integral hfM hgM ((herrm U x y).mono_measure hle)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (block k))]
      with s hs
    have hs' := hsubset hs
    have hq : 0 ≤ markedKernel L (B s) (y - x) := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le (hsource₀ s hs' U x y)) hχ.le,
      mul_nonneg (mul_nonneg hcSrc.le (by positivity)) hq, (herr s hs' U x y).1, ?_⟩
    intro he
    have hb : source s U x y = 0 :=
      le_antisymm ((herr s hs' U x y).2.trans_eq he) (hsource₀ s hs' U x y)
    simp [mass, hb]
  have hρ (U : Finset ScaleSite) (x y : ScaleSite) : arm 1 U x y ≤ ∑ k, ∑ i, ρs k i U x y := by
    let w (s : ℝ) := ENNReal.ofReal (mass U x y s * fullGood s (y - x) /
      (fullGood s (y - x) + err s U x y))
    have he : arm 1 U x y = ∫⁻ s in Set.Icc x₀ χ, w s := by
      unfold arm
      norm_num
      apply lintegral_congr
      intro s
      congr 1
      simp only [mass, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [he]
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le block w).trans_eq ?_)
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun k _ => hsplitGood k U x y
  have hN : (N : ℝ≥0∞) ≤ ENNReal.ofReal (Ncoef * d ^ (-loss)) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hH₁ : 1 ≤ H₀ := by linarith only [hH₀]
    have hlog : H₀ ≤ Q * d ^ (-loss) :=
      (le_self_pow₀ hH₁ (by norm_num : (5 : ℕ) ≠ 0)).trans (scale_log_power hd hdle1 hloss)
    calc
      _ ≤ Real.log (χ / x₀) / Real.log 2 + 1 := hcount
      _ ≤ (48 / Real.log 2 + 1) * H₀ := by
        rw [hlogWidth]
        convert add_le_add_right hH₁ (48 / Real.log 2 * H₀) using 1 <;> ring
      _ ≤ Ncoef * d ^ (-loss) := by
        rw [show Ncoef * d ^ (-loss) = (48 / Real.log 2 + 1) * (Q * d ^ (-loss)) by unfold Ncoef; ring]
        exact mul_le_mul_of_nonneg_left hlog (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  suffices hrows : ∃ r : ℝ≥0∞, r ≤ ENNReal.ofReal (D * d ^ (-loss)) ∧
      size 1 1 1 ≤ (N : ℝ≥0∞) * ENNReal.ofReal (2 * A * d ^ (-5 * loss) * F + 4 * Cearly * d ^ 6) * r by
    obtain ⟨r, hr, hrows⟩ := hrows
    unfold C
    rw [add_sub_cancel_right]
    exact hrows.trans (scale_bulk_loss hd hdle1 (by unfold loss; linarith only [min_le_left ε 1, hε])
      (by unfold loss; linarith only [min_le_right ε 1]) hNcoef.le hD.le hA.le hCearly.le hF hN hr)
  -- and each block obeys the interpolated estimate.
  let cMix := 2 * cSrc
  let H' (v : ℝ) := Real.log (1 / flowLambda L (B' (v * χ)))
  let dens (v : ℝ) := ENNReal.ofReal (cMix * H' v ^ 4 / v)
  let ν := (volume.restrict (Set.Icc v₀ 1)).withDensity dens
  let pv (v : ℝ) (x : ScaleSite) :=
    v * ∑' z, interaction L z * markedKernel L (B' (v * χ)) (x - z)
  let bulk (x : ScaleSite) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (pv v x * cMix * H' v ^ 4 / v)
  let distal (j : Fin 2) (x : ScaleSite) := ∑' z, bulk z * ENNReal.ofReal (qPart j β (x - z))
  let Φv (v : ℝ) (j : Fin 2) (x : ScaleSite) := corrLength L β ^ 6 * pv v x * (distal j x).toReal
  obtain ⟨-, -, hdistfin, -, -, hpv⟩ := hbulk
  have hcB : Measurable fun v : ℝ => B' (v * χ) :=
    (hB'c.comp (continuous_id.mul continuous_const)).measurable
  have hmB (y : ScaleSite) : Measurable fun v : ℝ => markedKernel L (B' (v * χ)) y :=
    (meas_kernel L y).comp hcB
  have hdens : Measurable dens :=
    ((measurable_const.mul (((meas_height L).comp hcB).pow_const 4)).div measurable_id).ennreal_ofReal
  have hpvm (x : ScaleSite) : Measurable fun v => pv v x :=
    measurable_id.mul (Measurable.tsum fun z => measurable_const.mul (hmB (x - z)))
  have hg (j : Fin 2) (x : ScaleSite) : Measurable fun v => ENNReal.ofReal (Φv v j x) :=
    ((measurable_const.mul (hpvm x)).mul measurable_const).ennreal_ofReal
  have hvwin (v : ℝ) (hv : v ∈ Set.Icc v₀ 1) : v * χ ∈ Set.Icc x₀ χ :=
    ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, mul_le_of_le_one_left hχ.le hv.2⟩
  have hJs : Summable (interaction L) := Bridge.summable_interaction L
  have hJ0 : ∀ y, 0 ≤ interaction L y := Bridge.interaction_nonneg L
  have hq0 (b : ℝ≥0) (y : ScaleSite) : 0 ≤ markedKernel L b y :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hqle (v : ℝ) (hv : v ∈ Set.Icc v₀ 1) (y : ScaleSite) : markedKernel L (B' (v * χ)) y ≤ 1 := by
    rw [hB'eq _ (hvwin v hv)]; exact Auxiliary426.marked_le_one (hsub _ (hvwin v hv)) y
  have hJq (v : ℝ) (hv : v ∈ Set.Icc v₀ 1) (x : ScaleSite) :
      Summable fun z => interaction L z * markedKernel L (B' (v * χ)) (x - z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hJ0 z) (hq0 _ _))
      (fun z => mul_le_of_le_one_right (hJ0 z) (hqle v hv _)) hJs
  have hheight (v : ℝ) (hv : v ∈ Set.Icc v₀ 1) : 0 ≤ H' v ∧ H' v ≤ 2 * H₀ := by
    have hs := hvwin v hv
    have hdata := Auxiliary350.window (d := d) (x := χ) (W := 48) hist hc₀ hχ rfl hd hdquarter hdc hdj
      hdlogC hk (fun γ hγ ht => (hmono γ hγ ht).2.2.2)
      (fun γ hγ hlag => ⟨(hcomp γ hγ hlag).1, (hcomp γ hγ hlag).2.2.1⟩)
      (hsub _ hs) (hinv _ hs).1 (hB _ hs).2.2 (by rw [hχinv _ hs]; exact hs.1)
    simp only [H', hB'eq _ hs]
    exact ⟨by linarith only [hdata.2.2.2.2, hH₀], hdata.2.2.2.1⟩
  have hpv0 (v : ℝ) (hv : v ∈ Set.Icc v₀ 1) (x : ScaleSite) : 0 ≤ pv v x :=
    mul_nonneg (hv₀.le.trans hv.1) (tsum_nonneg fun z => mul_nonneg (hJ0 z) (hq0 _ _))
  -- the first arm is below the raw bulk kernel, after `s = vχ`
  have harm (y : ScaleSite) : arm 1 ∅ 0 y ≤
      ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (cMix * H' v ^ 4 * markedKernel L (B' (v * χ)) y) := by
    calc
      arm 1 ∅ 0 y ≤ ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * fullGood s (y - 0) / χ) := by
        change (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (factor s ∅ 0 y * source s ∅ 0 y *
          fullGood s (y - 0) / ((fullGood s (y - 0) + err s ∅ 0 y) * χ))) ≤ _
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
        have he := herr s hs ∅ 0 y
        exact frac_le (hfactor s hs ∅ 0 y) (hsource₀ s hs ∅ 0 y) he.2
          (mul_nonneg (mul_nonneg hcSrc.le (by positivity)) (hq0 _ _)) he.1 hχ
      _ = ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal χ * ENNReal.ofReal (2 * fullGood (v * χ) (y - 0) / χ) := by
        have hcov := cov hχ v₀ 1 (fun s => ENNReal.ofReal (2 * fullGood s (y - 0) / χ))
        rw [one_mul] at hcov
        exact hcov
      _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
        rw [← ENNReal.ofReal_mul hχ.le]
        congr 1
        simp only [fullGood, H', H, hB'eq _ (hvwin v hv), sub_zero, cMix]
        field_simp
  have hsm (x : ScaleSite) : smoothed 1 x ≤ bulk x := by
    calc
      smoothed 1 x ≤ ∑' z, ENNReal.ofReal (interaction L z) * ∫⁻ v in Set.Icc v₀ 1,
          ENNReal.ofReal (cMix * H' v ^ 4 * markedKernel L (B' (v * χ)) (x - z)) :=
        tsum_le_tsum fun z => mul_le_mul' le_rfl (harm (x - z))
      _ = ∫⁻ v in Set.Icc v₀ 1, ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (cMix * H' v ^ 4 * markedKernel L (B' (v * χ)) (x - z)) := by
        rw [lintegral_tsum (f := fun z v => ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (cMix * H' v ^ 4 * markedKernel L (B' (v * χ)) (x - z)))
          fun z => (measurable_const.mul
          (((measurable_const.mul (((meas_height L).comp hcB).pow_const 4)).mul
            (hmB (x - z))).ennreal_ofReal)).aemeasurable]
        exact tsum_congr fun z => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ bulk x := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv => le_of_eq ?_
        have hv0 : 0 < v := hv₀.trans_le hv.1
        have hH := (hheight v hv).1
        simp_rw [← ENNReal.ofReal_mul (hJ0 _)]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun z => mul_nonneg (hJ0 z) (by have := hq0 (B' (v * χ)) (x - z); positivity))
          ((hJq v hv x).mul_left (cMix * H' v ^ 4) |>.congr fun z => by ring)]
        congr 1
        simp only [pv]
        rw [show (∑' z, interaction L z * (cMix * H' v ^ 4 * markedKernel L (B' (v * χ)) (x - z))) =
          cMix * H' v ^ 4 * ∑' z, interaction L z * markedKernel L (B' (v * χ)) (x - z) by
            rw [← tsum_mul_left]; exact tsum_congr fun z => by ring]
        field_simp
  have hdensity (j : Fin 2) (x : ScaleSite) : ∫⁻ v, ENNReal.ofReal (Φv v j x) ∂ν =
      ENNReal.ofReal (corrLength L β ^ 6) * bulk x * distal j x := by
    have hfin : distal j x ≠ ⊤ :=
      ne_top_of_le_ne_top (hdistfin j).ne (le_tsum (distal j) x)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens (hg j x), ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ hfin]
    refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have hv0 : 0 < v := hv₀.trans_le hv.1
    have hH := (hheight v hv).1
    have hp := hpv0 v hv x
    have e1 : ENNReal.ofReal (Φv v j x) =
        ENNReal.ofReal (corrLength L β ^ 6) * ENNReal.ofReal (pv v x) * distal j x := by
      simp only [Φv]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hfin]
    have e2 : ENNReal.ofReal (pv v x * cMix * H' v ^ 4 / v) = dens v * ENNReal.ofReal (pv v x) := by
      simp only [dens]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp only [Pi.mul_apply]
    rw [e1, e2]
    ring
  have hdom (x : ScaleSite) : test 1 1 x ≤ ∑ j, ∫⁻ v, ENNReal.ofReal (Φv v j x) ∂ν := by
    have hqp (w : ScaleSite) : ENNReal.ofReal (markedKernel L β w) =
        ENNReal.ofReal (qPart 0 β w) + ENNReal.ofReal (qPart 1 β w) := by
      have h0 : 0 ≤ qPart 0 β w := le_min (hq0 _ _) (norm_nonneg _)
      have h1 : 0 ≤ qPart 1 β w := sub_nonneg.mpr (min_le_left _ _)
      rw [← ENNReal.ofReal_add h0 h1, hqsum]
    calc
      test 1 1 x ≤ ENNReal.ofReal (corrLength L β ^ 6) * bulk x *
          ∑' z, bulk z * ENNReal.ofReal (markedKernel L β (x - z)) :=
        mul_le_mul' (mul_le_mul' le_rfl (hsm x))
          (tsum_le_tsum fun z => mul_le_mul' (hsm z) le_rfl)
      _ = ∑ j, ENNReal.ofReal (corrLength L β ^ 6) * bulk x * distal j x := by
        simp_rw [hqp, mul_add, tsum_add]
        rw [Fin.sum_univ_two, mul_add]
      _ = _ := Finset.sum_congr rfl fun j _ => (hdensity j x).symm
  have hlogv₀ : Real.log (1 / v₀) = 48 * H₀ := by
    simp only [v₀, H₀, one_div, Real.log_inv, Real.log_rpow hd]
    ring
  have hH5 : H₀ ^ 5 ≤ Q * d ^ (-loss) := scale_log_power hd hdle1 hloss
  have hνmass : ν Set.univ ≤ ENNReal.ofReal (D * d ^ (-loss)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ v in Set.Icc v₀ 1, dens v ≤ ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (cMix * (2 * H₀) ^ 4 / v) :=
        setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hheight v hv).1 (hheight v hv).2 4) (by positivity))
            (hv₀.trans_le hv.1).le)
      _ = ENNReal.ofReal (cMix * (2 * H₀) ^ 4 * Real.log (1 / v₀)) :=
        inv_mass hv₀ (Real.rpow_le_one hd.le hdle1 hk.le) (by positivity)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hlogv₀]
        calc
          cMix * (2 * H₀) ^ 4 * (48 * H₀) = 2 * cSrc * 16 * 48 * H₀ ^ 5 := by ring
          _ ≤ 2 * cSrc * 16 * 48 * (Q * d ^ (-loss)) := by gcongr
          _ = D * d ^ (-loss) := by unfold D; ring
  have hlog4 : Real.log (1 / d) ^ 4 ≤ Q * d ^ (-loss) :=
    (pow_le_pow_right₀ (by linarith only [hH₀]) (by norm_num : 4 ≤ 5)).trans hH5
  have hηl : η ≤ loss := (min_le_right _ _ : η ≤ min ηbulk loss).trans (min_le_right _ _)
  let R (i j : Fin 2) := ENNReal.ofReal (A * d ^ (-5 * loss) * h j * (h i ^ (1 / (1 + a i)) *
    G ^ (a i / (1 + a i)) * V ^ (a j / 2) + 2 * (h i * V ^ ((a i + a j) / 2))) +
      Cearly * d ^ (6 : ℝ))
  have hR (k : Fin N) (i j : Fin 2) : ∀ᵐ v ∂ν, scale_moment (rootedLaw L β)
      (fun p => sourceRowRate L β (ρs k i) (fun x => ENNReal.ofReal (Φv v j x)) p.1 p.2) ≤ R i j := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    obtain ⟨-, hΦj⟩ := hpv v hv
    have hΦ1 := (hΦj j).1
    have hΦq := (hΦj j).2 q₀ hqbulk
    have hΦ3 := (hΦj j).2 3 ⟨le_rfl, by linarith only [hηbulk]⟩
    have hsc : scale_moment (rootedLaw L β) (fun p => sourceRowRate L β (ρs k i)
        (fun x => ENNReal.ofReal (Φv v j x)) p.1 p.2) =
        (∫⁻ p, (sourceRowRate L β (ρs k i) (fun x => ENNReal.ofReal (Φv v j x)) p.1 p.2) ^ (100 : ℕ)
          ∂rootedLaw L β) ^ (1 / ((100 : ℕ) : ℝ)) := by
      simp only [scale_moment, ← ENNReal.rpow_natCast]; norm_num
    have hfinD : (∑' y, distal j y) ≠ ⊤ := (hdistfin j).ne
    rw [hsc]
    exact block_rows hβ i j rfl hd hdle1 hVd hGpos hloss (by unfold loss; linarith only [min_le_right ε 1])
      hq₀ (by linarith only [hq₀η, hηl]) (div_pos (hx₀.trans_le (hz k).1) hχ) (hv₀.trans_le hv.1) hv.2
      hCspace hCearly hCmajor hCbulk (by unfold Q; positivity) hlog4 (by unfold A; linarith only)
      hsmall3
      (fun g => (∫⁻ p, (sourceRowRate L β (ρs k i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ (100 : ℕ)
        ∂rootedLaw L β) ^ (1 / ((100 : ℕ) : ℝ)))
      (fun x => ∫⁻ s in block k, ENNReal.ofReal (2 * good i s x / χ))
      (((hmajor (z k) (hz k)).2.2.2.1 i).trans_lt ENNReal.ofReal_lt_top)
      (by rintro rfl; exact (hmajor (z k) (hz k)).2.2.2.2.1)
      (by rintro rfl; exact (hmajor (z k) (hz k)).2.2.2.2.2)
      (hspace (z k) (hz k) i) (fun hu g hg ht => (hearly (z k) (hz k) hu i g hg ht).1)
      (Φv v j) (fun x => mul_nonneg (mul_nonneg (by positivity) (hpv0 v hv x)) ENNReal.toReal_nonneg)
      (fun x => mul_le_mul (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (tsum_nonneg fun z => mul_nonneg (hJ0 z) (hq0 _ _)) hv.2).trans
          (Summable.tsum_le_tsum (fun z => mul_le_of_le_one_right (hJ0 z) (hqle v hv _))
            (hJq v hv x) hJs)) (by positivity))
        (ENNReal.toReal_mono hfinD (le_tsum (distal j) x)) ENNReal.toReal_nonneg
        (mul_nonneg (by positivity) hS)) hΦ3 hΦq hΦ1
  refine ⟨ν Set.univ, hνmass, (scale_sum_bulk_rows hβ ρs hρ (fun j v x => ENNReal.ofReal (Φv v j x))
    hg hdom R hR).trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)⟩
  have h6 : d ^ (6 : ℝ) = d ^ 6 := rpow_six d
  have hsum := sum_R (a := a) (G := G) (V := V) (A := A) (D := d ^ (-5 * loss)) hA.le (by positivity)
    hh hGpos hV₀ hCearly.le (E := d ^ (6 : ℝ)) (by positivity)
  refine hsum.trans_eq ?_
  rw [h6]

end Z6.Auxiliary2474
end
