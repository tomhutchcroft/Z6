module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.WideBallOperatorTail
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.PhiBounds
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.FixedRangeOperatorProfileLimitAux
public import Z6.Assembly.StoppedCoarseOperatorProfile
public import Z6.Assembly.CoarseOperatorStopsStrict
public import Z6.Assembly.CoarseSquareStopStrict
public import Z6.Assembly.WindowAttachmentOperatorTransport
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
import Z6.Proofs.AlternatingKernelRayleighError
import Z6.Assembly.BoundedMarksBoundaryPairing
import Z6.Assembly.StoppedScaleWindow
import Z6.Foundations.UniformIntegrability
import all Z6.Proofs.StoppedCoarseOperatorProfile
import Z6.Assembly.BoxTruncation
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.MixedContactTranslationKernelBound
import Z6.Assembly.MomentGenerator
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.Generator
import Z6.Proofs.AdmissibleKernelSchurBounds
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidt
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.MixedContactPathSeriesDomination
import Z6.Proofs.MixedWindowEarlierRateException
import Z6.Proofs.MixedWindowFutureVolumeEstimates
import Z6.Proofs.PeelingActualContactPaths
import Z6.Proofs.ProjectedAttachmentOperatorTransport
import Z6.Proofs.FullAttachmentOperatorTransport
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.AdmissibleKernelSchurBoundsAux
import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# Fixed-range operator profile limit

The strict stop results are used with fixed tolerances. The accuracy-dependent thresholds are in
flow time only.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1402

-- The chosen window now lies wholly after entry, so its scalar estimates do not require smallness of
-- j.
set_option linter.unusedVariables false in
open Auxiliary1191 in
private theorem operator_late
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
    (h_window_attachment_operator_transport : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
    let G := flowG L β
    let err₀ := C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
    let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
    IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
    (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
    (∀ k (c : ℝ), 0 < c →
      (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
      op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral)) ∧
    ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
      op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral))
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ e > (0 : ℝ), ∃ t₀ : ℝ, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    t₀ ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    ∀ k, err β k ≤ ENNReal.ofReal (e / 2) := by
  obtain ⟨C, hC, L₁, htransport⟩ :=
    h_window_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨A, hA, L₂, hscalar⟩ :=
    scalar h_fourier_attachment_second_evolution δ M c₀ K K' hδ hc₀ hc₀₁ (272 * |K 2|)
  obtain ⟨D, hD, L₃, hboundary⟩ :=
    boundary δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, Ct, hCt, Cw, -, _, -, L₄, hscale⟩ :=
    stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max (max L₁ L₂) (max (max L₃ L₄) 1), ?_⟩
  intro L hL e hepos
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL₁,hL₂⟩, ⟨hL₃,hL₄⟩, hL⟩ := hL
  let ε := min (e / 2) (1 / 200) / 10
  have hε : 0 < ε := by unfold ε; positivity
  have he : 10 * ε ≤ e / 2 ∧ 10 * ε ≤ 1 / 200 := by
    rw [show 10 * ε = min (e / 2) (1 / 200) by unfold ε; ring]
    exact ⟨min_le_left .., min_le_right ..⟩
  have hε₁ : ε ≤ 1 / 2 := by linarith only [he.2]
  obtain ⟨H, hH, R, hR, hCε, hcutR, htail⟩ := choose_window (C := C) (R₀ := R₀) hε
  let m := (2 + (2 * R) ^ 2 / 12)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hm₁ : m ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [sq_nonneg (2 * R)])
  let S := max A Cop
  have hS : 0 < S := hA.trans_le (le_max_left _ _)
  obtain ⟨η, hη, hsmall⟩ := thresholds hε hCε S R D c m Cw
  refine ⟨max (entryS0 L + H) ((2 * Ct + 1) / η), ?_⟩
  intro T hist prof β hβ hlate hT Mark op B perp left both err square ratio pstop fstop stopped stop
  obtain ⟨hlate₁, hlate₂⟩ := max_le_iff.mp hlate
  have hstart : entryS0 L ≤ flowTime L β := by linarith only [hlate₁, hH]
  obtain ⟨hβ₀, -⟩ := Auxiliary269.lambda_le_of_stopped hL hist hβ hstart hT
  let d := flowLambda L β
  have hd : 0 < d := (Auxiliary269.stopped_facts hL hβ hβ₀).2.1
  have hdη : 2 * d < η := by
    have ht := (hscale L hL₄ T hist).2.2 β hβ
      (by linarith only [hstart, Auxiliary269.one_le_entryS0 hL]) hT
    have htd := (le_div_iff₀ hd).mp ht.2.2.1
    by_contra! h
    have htpos := (div_pos (by positivity) hη).trans_le hlate₂
    nlinarith only [htd, (div_le_iff₀ hη).mp hlate₂, mul_le_mul_of_nonneg_left h htpos.le]
  obtain ⟨hd₁, hlen, hεw, -, -, -, hpar, htr⟩ :=
    hsmall d hd (by linarith only [hdη, hd])
  have hβpos : 0 < β := NNReal.coe_pos.mp (by linarith only [hβ₀])
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [hstart, Auxiliary269.one_le_entryS0 hL]
  obtain ⟨-, hwin, hall⟩ := hscale L hL₄ T hist
  obtain ⟨-, -, -, hcomp, b₀, hb₀, hb₀lo, ht₀⟩ := hwin β hβ hstart hT
  have hb₀c := (ENNReal.coe_le_coe.mpr hb₀).trans_lt hβ
  have hb₀T := (Auxiliary269.time_mono hb₀ (susceptibility_lt_top hβ).ne).trans hT
  have hb₀pos : 0 < b₀ := NNReal.coe_pos.mp
    (lt_of_lt_of_le (by norm_num) (hall b₀ hb₀c hb₀lo hb₀T).1)
  obtain ⟨s, h₀s, hsβ, hh⟩ := shorten hb₀pos hb₀ hβ hH (by
    rw [ht₀, sub_sub_cancel, one_mul]
    linarith only [hlen, hH])
  have hsc := (ENNReal.coe_le_coe.mpr hsβ.le).trans_lt hβ
  have hslo := hb₀lo.trans (Auxiliary269.time_mono h₀s (susceptibility_lt_top hsc).ne)
  have hG : c * d ^ (0.287 : ℝ) ≤ flowG L β := (hall β hβ hhalf hT).2.2.2.1
  have hG₀ : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG
  have hmass := hboundary L hL₃ T hist prof
  have hmβ := hmass β hβ hhalf hT
  have hmreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmβ.2).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hwindow (b : ℝ≥0) (hb : b ∈ Set.Icc s β) :
      (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L / 2 ≤ flowTime L b ∧
      flowTime L b ≤ flowTime L β ∧ 0 < flowLambda L b ∧ flowLambda L b < η ∧
      (boundaryMass L b).toReal ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) ∧
      ∀ k, torusFreqNorm k * corrLength L β * Real.exp (-H / 2) / 2 ≤
        torusFreqNorm k * corrLength L b ∧
        torusFreqNorm k * corrLength L b ≤ 2 * (torusFreqNorm k * corrLength L β) := by
    have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hsb := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hbc).ne
    have hbβ := Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne
    have hlo := hslo.trans hsb
    have hl := (sub_le_sub_left hsb (flowTime L β)).trans_eq hh
    obtain ⟨hlam, hg, hξ, -⟩ := hcomp b hb.2 (by
      rw [one_mul]
      linarith only [hlen, hl, hH])
    have hdb := (Auxiliary269.stopped_facts hL hbc (hall b hbc hlo (hbβ.trans hT)).1).2.1
    refine ⟨hbc, hlo, hbβ, hdb, hlam.trans_lt hdη, ?_, fun k => ?_⟩
    · exact Auxiliary435.window_mass hD hd hG₀ hdb hlam (hg.trans hεw)
        (hmass b hbc hlo (hbβ.trans hT)).2
    · exact window_geometry (xiSqReal_nonneg L β) (by unfold torusFreqNorm; positivity)
        (sub_nonneg.mpr hbβ) hl (hξ.trans hεw)
  obtain ⟨hint, -, hproj, hfull⟩ := htransport L hL₁ T hist s β hsβ hβ hstart hT (hh.le.trans hlen)
  have hI := Auxiliary435.discounted_integral (hb₀pos.trans_le h₀s) hsβ.le hβ
    (show 0 ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) by positivity)
    (fun b hb => (hwindow b hb).2.2.2.2.2.1) hint
  have hscal := hscalar L hL₂ T hist (entry_sigma hL hist)
  have hball (b : ℝ≥0) (hb : b ∈ Set.Icc s β) (k : UnitAddTorus (Fin 6))
      (hk : torusFreqNorm k * corrLength L β ≤ R) :
      m ≤ phi L b k ∧ |(phi L b k)⁻¹ - 1 - (torusFreqNorm k * corrLength L b) ^ 2 / 12| ≤ ε ∧
      |F22.scalarAttachmentRatio L b k - 1| ≤ ε := by
    obtain ⟨hbc, hlo, hbβ, hdb, hηb, -, hgeom⟩ := hwindow b hb
    have hx := (hgeom k).2.trans (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2))
    have hmx : max 1 (torusFreqNorm k * corrLength L b) ≤ 2 * R := max_le (by linarith only [hR]) hx
    have hs : |(phi L b k)⁻¹ - 1 - (torusFreqNorm k * corrLength L b) ^ 2 / 12| ≤ ε ∧
        |F22.scalarAttachmentRatio L b k - 1| ≤ ε := by
      have hafter : entryS0 L ≤ flowTime L b := by
        linarith only [hlate₁, hh, Auxiliary269.time_mono hb.1 (susceptibility_lt_top hbc).ne]
      obtain ⟨h₁, -, -, hr, hi, ha, -⟩ := hsmall _ hdb hηb
      obtain ⟨-, hi', ha', -⟩ := hscal b hbc hafter (hbβ.trans hT) k (hmx.trans hr)
      obtain ⟨h₁', h₂'⟩ := scalar_bounds hdb h₁ hR hS (le_max_left A Cop) hx hi ha
      refine ⟨hi'.trans h₁', ?_⟩
      simpa only [F22.scalarAttachmentRatio, Real.toNNReal_coe] using ha'.trans h₂'
    obtain ⟨-, -, hp, hp'⟩ := phi_bounds hL hbc k
    exact ⟨phi_lower (by unfold torusFreqNorm corrLength; positivity) hx (hp.trans_le hp') hε₁ hs.1, hs⟩
  have herr (k : UnitAddTorus (Fin 6)) : err β k ≤ ENNReal.ofReal (10 * ε) := by
    let p : Auxiliary386.Point L := (⟨β, hβpos, hβ⟩, k)
    by_cases hk : torusFreqNorm k * corrLength L β ≤ R
    · have hleft := hproj k m hm (by
        intro b hb
        obtain ⟨hbc, hlo, hbβ, -⟩ := hwindow b hb
        refine ⟨(hball b hb k hk).1, ?_⟩
        exact (le_iSup (fun j => op b j (both b j)) k).trans (stop b hbc hlo hbβ).2.1)
      rw [hh] at hleft
      refine low_error hL p hε
        (transport_small hc hd hd₁ hC hD hG hm le_rfl hε hmreal hI htr hleft) ?_
      obtain ⟨hlo, hi, ha⟩ := hball β ⟨hsβ.le, le_rfl⟩ k hk
      have hv := (hist.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hhalf hT).2.2.2.1
      rw [Real.toNNReal_coe] at hv
      have hvar : markVariance L β k ≤ ENNReal.ofReal d :=
        (le_iSup (markVariance L β) k).trans ((le_add_self).trans hv)
      exact parallel_close hL hβ k hD hm hε₁ hd hpar hlo hi ha hvar hmβ.1
        (alternating_kernel_rayleigh_error_of_inputs @bounded_marks_boundary_pairing hL hβ k).2.2.2
    · have hk' := le_of_not_ge hk
      have hB := hfull k (by
        intro b hb
        obtain ⟨hbc, hlo, hbβ, -, -, -, hgeom⟩ := hwindow b hb
        have hR₀k : R₀ ≤ torusFreqNorm k * corrLength L b :=
          hcutR.trans ((by gcongr : R * Real.exp (-H / 2) / 2 ≤
            torusFreqNorm k * corrLength L β * Real.exp (-H / 2) / 2).trans (hgeom k).1)
        have ht : op b k (B b) ≤ fstop b := le_iSup_of_le k (le_iSup_of_le hR₀k le_rfl)
        refine (ht.trans (stop b hbc hlo hbβ).2.2).trans ?_
        exact ENNReal.div_le_div_left (by norm_num) _)
      rw [hh] at hB
      refine high_error hL p hε ?_
        ((Auxiliary386.profile_le p (zero_lt_one.trans_le hR) hk').trans htail)
      apply transport_small hc hd hd₁ hC hD hG hm hm₁ hε hmreal hI htr
      rw [one_mul]
      exact hB
  exact fun k => (herr k).trans (ENNReal.ofReal_le_ofReal he.1)

set_option linter.unusedVariables false in
private theorem core
    (h_stopped_coarse_operator_profile : ∀ (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
    |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_coarse_operator_stops_strict : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    pstop β < 1 / 16 ∧ fstop β < 1 / 100 ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_coarse_square_stop_strict : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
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
    |ratio β - 1| < τ)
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
    (h_window_attachment_operator_transport : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
    let G := flowG L β
    let err₀ := C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
    let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
    IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
    (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
    (∀ k (c : ℝ), 0 < c →
      (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
      op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral)) ∧
    ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
      op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, (∀ T : ℝ, EntryHistory L δ M c₀ K K' T) →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    open Classical in
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
      |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2) := by
  classical
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (0 : ℝ) < 20 := by norm_num
  have hcut : (1 / (1 + (20 : ℝ) ^ 2 / 12)) ^ 2 < 1 / 1000 := by norm_num
  obtain ⟨Lc, hcoarse⟩ :=
    h_stopped_coarse_operator_profile (1 / 2) hτ δ M c₀ K K' hδ hc₀ hc₀₁
      Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨Lo, himproveOp⟩ :=
    h_coarse_operator_stops_strict (1 / 2) 20 hτ hR hcut
      δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Ls, himproveSquare⟩ :=
    h_coarse_square_stop_strict (1 / 2) 20 hτ hR hcut
      δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨hcontinuous, Le, hentryStops⟩ :=
    continuity_and_nonattainment_of_coarse_stops_of_inputs
      (fun _ hL _ hβ => subcritical_uniform_integrability hL hβ)
      (1 / 2) 20 hτ hR hcut δ M c₀ K K' hδ hc₀ hc₀₁
      Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨_, -, _, -, _, -, _, -, Lw, hwindow⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨La, hsquare⟩ := square_late h_fourier_attachment_second_evolution (1 / 2) 20 hτ hR hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Lb, hoperator⟩ := operator_late h_fourier_attachment_second_evolution h_window_attachment_operator_transport (1 / 2) 20 hτ hR hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  refine ⟨max (max (max 1 Lc) (max Lo Ls)) (max (max Le Lw) (max La Lb)), ?_⟩
  intro L hL hhist hop hcy err square ratio
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hL₁, hLc⟩, hLo, hLs⟩, ⟨hLe, hLw⟩, hLa, hLb⟩ := hL
  obtain ⟨hc1, hc2⟩ := hcontinuous L hL₁
  obtain ⟨hc3, hmain⟩ := hentryStops L hLe
  have hs0 : 1 ≤ entryS0 L := by
    have h := one_le_entryR hL₁
    unfold entryS0
    nlinarith
  let d := criticalIntensity L
  let Mark := Set (Fin 6 → ℤ) → ℂ
  let op := F22.clusterOperatorNorm L
  let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
  let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
  let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
  let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
  let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
  let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : (20 : ℝ) ≤ torusFreqNorm k * corrLength L b), op b k (B b)
  have hopen : IsOpen {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < d} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_coe continuous_const)
  have hmono : StrictMonoOn (fun b : ℝ≥0 => flowTime L b) {b | 0 < b ∧ (b : ℝ≥0∞) < d} := by
    intro a ha b hb hab
    have ha' : ENNReal.ofReal (a : ℝ) < d := by rw [ENNReal.ofReal_coe_nnreal]; exact ha.2
    have hb' : ENNReal.ofReal (b : ℝ) < d := by rw [ENNReal.ofReal_coe_nnreal]; exact hb.2
    exact Real.log_lt_log (chiReal_pos ha') (Auxiliary432.chi_strictMono hL₁
      ⟨NNReal.coe_pos.2 ha.1, ha'⟩ ⟨NNReal.coe_pos.2 hb.1, hb'⟩ (NNReal.coe_lt_coe.2 hab))
  have hpos (b : ℝ≥0) (hb : (b : ℝ≥0∞) < d) (ht : entryS0 L / 2 ≤ flowTime L b) : 0 < b :=
    NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num)
      ((hwindow L hLw _ (hhist _)).2.2 b hb ht le_rfl).1)
  have hstops (T : ℝ) :
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ T →
        |ratio b - 1| ≤ 1 / 2 ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100 := by
    refine Auxiliary432.bootstrap (d := d) (t := fun b : ℝ≥0 => flowTime L b) (r := ratio)
      (p := pstop) (f := fstop) (a := entryS0 L / 2) (s := entryS0 L) (tβ := T)
      (τ := 1 / 2) (c₁ := 1 / 16) (c₂ := 1 / 100) (by linarith) hmono
      hpos ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨1 / 2, by norm_num, fun b _ hle => (Auxiliary432.flowTime_lt_one hL₁ hle).trans_le hs0⟩
    · exact fun b hb0 hb => Auxiliary432.flowTime_continuousAt hb0 hb
    · exact fun b hb0 hb => hc1.continuousAt (hopen.mem_nhds ⟨hb0, hb⟩)
    · exact fun b hb0 hb => hc2.continuousAt (hopen.mem_nhds ⟨hb0, hb⟩)
    · intro b hb0 hb ht
      refine hc3.continuousAt ?_
      have hmain := (Auxiliary432.flowTime_continuousAt hb0 hb).eventually (lt_mem_nhds ht)
      filter_upwards [hopen.mem_nhds ⟨hb0, hb⟩, hmain] with x hx htx
      exact ⟨hx.1, hx.2, htx.le⟩
    · exact hmain T (hhist T) hop hcy
    · intro b hb hs ht hprevious
      obtain ⟨hp, hf, -⟩ := himproveOp L hLo T (hhist T) hop b hb hs ht hprevious
      exact ⟨himproveSquare L hLs T (hhist T) hop b hb hs ht hprevious, hp, hf⟩
  intro ε hε
  obtain ⟨ta, ha⟩ := hsquare L hLa ε hε
  obtain ⟨tb, hb⟩ := hoperator L hLb ε hε
  refine ⟨max (entryS0 L) (max ta tb), ?_⟩
  intro β hβ ht
  obtain ⟨ht₀, htab⟩ := max_le_iff.mp ht
  obtain ⟨hta, htb⟩ := max_le_iff.mp htab
  have hc := hcoarse L hLc _ (hhist _) hop hcy β hβ ht₀ le_rfl
  exact ⟨hc.1, hc.2.1, ha _ (hhist _) hop β hβ hta le_rfl (hstops _),
    hb _ (hhist _) hop β hβ htb le_rfl (hstops _)⟩

theorem fixed_range_operator_profile_limit (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, (∀ T : ℝ, EntryHistory L δ M c₀ K K' T) →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    open Classical in
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
      |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2) := by
  exact core stopped_coarse_operator_profile coarse_operator_stops_strict
    coarse_square_stop_strict stopped_scale_window
    (fun _ hL _ hβ θ => fourier_attachment_second_evolution hL hβ θ)
    window_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6

end
