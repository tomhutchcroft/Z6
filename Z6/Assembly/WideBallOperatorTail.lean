module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.PhiBounds
public import Z6.Assembly.WindowAttachmentOperatorTransport
public import Z6.Assembly.StoppedCoarseOperatorProfile
public import Z6.Assembly.PrimitiveBoundaryMassEstimates
public import Z6.Assembly.StoppedScaleWindow

/-! # Wide-ball operator tail -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary435

namespace Auxiliary2852

set_option linter.unusedVariables false in
theorem core
    (h_window_attachment_operator_transport : ∀
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (h_stopped_coarse_operator_profile : ∀
      (τ : ℝ) (_hτ : 0 < τ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
    (h_primitive_boundary_mass_estimates : ∀
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        let d := flowLambda L β
        boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (h_stopped_scale_window : ∀
      (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)) := by
  obtain ⟨C, hC, L₁, htransport⟩ :=
    h_window_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L₂, hcoarse⟩ := h_stopped_coarse_operator_profile (1 / 200) (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨D, hD, L₃, hmass⟩ :=
    h_primitive_boundary_mass_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, _, -, Cw, -, _, -, L₄, hscale⟩ :=
    h_stopped_scale_window (1 / 72) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := thresholds Cw Cop
  obtain ⟨n, hn₁, hn⟩ := Auxiliary265.exists_entryJ_small c₀ (η / 2) (by positivity)
  refine ⟨Real.sqrt (C + C * (Real.sqrt (1 / c ^ 3) + D) + C * (8 * D)), by positivity,
    max (max L₁ L₂) (max (max L₃ L₄) n), ?_⟩
  intro L hL T H Hop Hcyc β hβ hstart hT op B k hk
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL₁, hL₂⟩, ⟨hL₃, hL₄⟩, hnL⟩ := hL
  have hLpos := hn₁.trans hnL
  have hηL := (hn L hnL).trans_lt (half_lt_self hη)
  have hj : entryJ L < η := lt_of_le_of_lt
    (le_mul_of_one_le_left (entryJ_pos hLpos).le (one_le_inv₀ hc₀ |>.mpr hc₀₁)) hηL
  obtain ⟨hβ₀, hle⟩ := Auxiliary269.lambda_le_of_stopped hLpos H hβ hstart hT
  let d := flowLambda L β
  have hd : 0 < d := (Auxiliary269.stopped_facts hLpos hβ hβ₀).2.1
  obtain ⟨hd₁, hε, htiny, -⟩ := hsmall d hd (hle.trans_lt hηL)
  have hlog : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd).mpr hd₁)
  obtain ⟨-, hwin, hall⟩ := hscale L hL₄ T H
  obtain ⟨-, -, -, hcomp, s, hsβ, hslo, htime⟩ := hwin β hβ hstart hT
  have hh : flowTime L β - flowTime L s = 1 / 72 * Real.log (1 / d) := by
    rw [htime, sub_sub_cancel]
  have hslt : s < β := hsβ.lt_of_ne fun he => by
    rw [he, sub_self] at hh
    exact (ne_of_lt (by positivity : 0 < 1 / 72 * Real.log (1 / d))) hh
  have hh' : flowTime L β - flowTime L s ≤ Real.log (1 / d) / 2 := by
    rw [hh]
    linarith only [hlog]
  obtain ⟨hint, -, -, hfull⟩ := htransport L hL₁ T H s β hslt hβ hstart hT hh'
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith only [Auxiliary269.one_le_entryS0 hLpos, hstart]
  have hG : c * d ^ (0.287 : ℝ) ≤ flowG L β := (hall β hβ hhalf hT).2.2.2.1
  have hG₀ : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG
  have hm : (boundaryMass L β).toReal ≤ D * flowG L β * d ^ (1 / 8 : ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hmass L hL₃ T H Hop β hβ hhalf hT).2).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hscrit : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hsβ).trans_lt hβ
  have hspos : 0 < s := NNReal.coe_pos.mp
    (lt_of_lt_of_le (by norm_num) (hall s hscrit hslo (htime.le.trans
      ((sub_le_self _ (by positivity)).trans hT))).1)
  have hwindow (b : ℝ≥0) (hb : b ∈ Set.Icc s β) :
      (boundaryMass L b).toReal ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) ∧
      op b k (B b) ≤ 1 / 16 := by
    have hbc : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hsb := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hbc).ne
    have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
    have hlo := hslo.trans hsb
    have hlen := (sub_le_sub_left hsb (flowTime L β)).trans_eq hh
    obtain ⟨hlam, hg, hξ, -⟩ := hcomp b hb.2 hlen
    constructor
    · have hdb := (Auxiliary269.stopped_facts hLpos hbc (hall b hbc hlo hbT).1).2.1
      exact window_mass hD hd hG₀ hdb hlam (hg.trans hε) (hmass L hL₃ T H Hop b hbc hlo hbT).2
    · have hext : 24 ≤ torusFreqNorm k * corrLength L b :=
        exterior hd htiny hlen (by unfold torusFreqNorm; positivity) hk (hξ.trans hε)
      rcases le_total (entryS0 L) (flowTime L b) with hafter | hbefore
      · exact coarse_block hLpos hbc k hext
          ((hcoarse L hL₂ T H Hop Hcyc b hbc hafter hbT).2.2.2 k)
      · exact entry_block hLpos Hop (hsmall _ (entryJ_pos hLpos) hj).2.2.2 hbc hlo hbefore k hext
  have hI := discounted_integral hspos hsβ hβ
    (show 0 ≤ 4 * D * flowG L β * d ^ (1 / 8 : ℝ) by positivity)
    (fun b hb => (hwindow b hb).1) hint
  exact transport_bound hc hd hd₁.le hC hD hG hh hm hI (hfull k fun b hb => (hwindow b hb).2)

end Auxiliary2852

set_option linter.unusedVariables false in
theorem wide_ball_operator_tail (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)) := by
  exact Auxiliary2852.core window_attachment_operator_transport stopped_coarse_operator_profile
    primitive_boundary_mass_estimates stopped_scale_window δ M c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6

end
