module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.CovarianceSign
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraph
import Z6.Foundations.TwoPoint
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.RareShapeReturnReductionAlt
import Z6.Proofs.RareShapeExitAndPairBoundsAlt
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux2

/-!
# Masked arm pairs, the rare-part reduction and the composition

`mask_bound`: the masked arm pairs of the baseline cost `C λ³`, below the target `G V²
λ^(-247/250)` by `G ≥ c λ^θ` and `V ≥ G²/4` for small `G`, and by the baseline exponent for `G ≥
λ^(11/40)`. `assembly`: the rare part `ν = 1/155` closes the pair estimate from the exploration
bound. `of_parts`: the composition with `rows_of_parts`.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem splitPair {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f F : Set (Fin 6 → ℤ) → ℝ≥0∞) (hF : ∀ B, F B ≤ f B)
    (loss : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    let pair (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A B * g A B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    pair (fun A B => f B * loss A B) =
      pair (fun A B => (f B - F B) * loss A B) + pair (fun A B => F B * loss A B) := by
  dsimp only
  rw [← ENNReal.add_div, ← Auxiliary45.rootBracket_pair_add hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
      ((f B - F B) * loss A B))
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
      (F B * loss A B))]
  congr 1
  apply congrArg (rootBracket L β)
  funext ω A
  refine tsum_congr fun B => ?_
  rw [← mul_add, ← add_mul, tsub_add_cancel_of_le (hF B)]

private theorem closePowers {d G V C R : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : 0 < G) (hV : 0 < V) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {N : ℝ≥0∞}
    (hN : N ≤ ENNReal.ofReal (R * G * V ^ 2 * d ^ (-247 / 250 : ℝ))) :
    ENNReal.ofReal (C * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2)) * N ≤
      ENNReal.ofReal (C * R * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) := by
  have he : 0 ≤ C * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2) := by positivity
  calc
    _ ≤ ENNReal.ofReal (C * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2)) *
          ENNReal.ofReal (R * G * V ^ 2 * d ^ (-247 / 250 : ℝ)) := by gcongr
    _ = ENNReal.ofReal (C * R * d ^ (2 - 1 / 155 - 3 / 100000 + -247 / 250 : ℝ)) := by
      rw [← ENNReal.ofReal_mul he, Real.rpow_add hd]
      congr 1
      field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (mul_nonneg hC hR))

namespace Auxiliary2110

/-- The masked arm pairs are below the exploration target. -/
theorem mask_bound : ∀ (δ : ℝ), δ ≤ 1e-8 → ∀ (η : ℝ), 0 < η → ∀ (Cb Cs cG : ℝ), 0 < cG →
    ∃ R₂ : ℝ, 0 < R₂ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (d G V : ℝ), 0 < d → d ≤ d₀ → 0 < G → G ≤ 1 → 0 < V → V ≤ 1 →
      cG * d ^ (2/7 + 8*δ) ≤ G →
      (G < d ^ (11/40 : ℝ) → ∀ v' : ℝ, 0 < v' → v' < d ^ (8/25 : ℝ) →
        v' / Real.sqrt V ≤ 2*v'/G) →
      (d ^ (11/40 : ℝ) ≤ G → d ^ 2 / (G * V ^ 2) *
        max (1 ^ (1/(1+1:ℝ)) * G ^ ((1:ℝ)/(1+1)) * Real.sqrt V) (1 * V ^ ((1+1:ℝ)/2)) ≤
          Cb * d ^ (1.03 + η)) →
      Cs * d ^ 3 ≤ R₂ * G * V ^ 2 * d ^ (-(247/250) : ℝ) := by
  intro δ hδ η hη Cb Cs cG hcG
  refine ⟨|Cs| * (Cb ^ 2 + 16 / cG ^ 5) + 1, by positivity, 1, one_pos, ?_⟩
  intro d G V hd hd1 hG hG1 hV hV1 hGc hsm hlg
  have hdneg : 1 ≤ d ^ (-(247 / 250) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have hGV : 0 ≤ G * V ^ 2 := by positivity
  suffices h : d ^ 3 ≤ (Cb ^ 2 + 16 / cG ^ 5) * (G * V ^ 2) by
    have hK : 0 ≤ Cb ^ 2 + 16 / cG ^ 5 := by positivity
    calc Cs * d ^ 3 ≤ |Cs| * d ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cs| * ((Cb ^ 2 + 16 / cG ^ 5) * (G * V ^ 2)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ (|Cs| * (Cb ^ 2 + 16 / cG ^ 5) + 1) * G * V ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg Cs) hK]
      _ ≤ _ := by
        have : 0 ≤ (|Cs| * (Cb ^ 2 + 16 / cG ^ 5) + 1) * G * V ^ 2 := by positivity
        nlinarith
  rcases lt_or_ge G (d ^ (11 / 40 : ℝ)) with hGs | hGl
  · have hp : 0 < d ^ (8 / 25 : ℝ) := Real.rpow_pos_of_pos hd _
    have h1 := hsm hGs (d ^ (8 / 25 : ℝ) / 2) (by positivity) (by linarith)
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
    have hsq : G ≤ 2 * Real.sqrt V := by
      rw [div_le_div_iff₀ hsV hG] at h1
      nlinarith
    have hV4 : G ^ 2 ≤ 4 * V := by
      have := Real.sq_sqrt hV.le
      nlinarith [sq_nonneg (Real.sqrt V), hG.le]
    have h4 : G ^ 4 ≤ 16 * V ^ 2 := by nlinarith [sq_nonneg G]
    have h5 : G ^ 5 ≤ 16 * (G * V ^ 2) := by nlinarith
    have hθ : (cG * d ^ (2 / 7 + 8 * δ)) ^ 5 ≤ G ^ 5 := pow_le_pow_left₀ (by positivity) hGc 5
    have hd5 : d ^ 3 ≤ (d ^ (2 / 7 + 8 * δ)) ^ 5 := by
      rw [← Real.rpow_mul_natCast hd.le]
      calc d ^ 3 = d ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast d 3).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by push_cast; linarith)
    have hc5 : 0 < cG ^ 5 := by positivity
    rw [mul_pow] at hθ
    have : d ^ 3 ≤ 16 / cG ^ 5 * (G * V ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc5]
      nlinarith
    nlinarith [sq_nonneg Cb]
  · have h := hlg hGl
    have hVe : (1 : ℝ) * V ^ ((1 + 1 : ℝ) / 2) = V := by norm_num
    rw [hVe] at h
    have hm : d ^ 2 / (G * V ^ 2) * V ≤ Cb * d ^ (1.03 + η) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans h
    have he : d ^ (1.03 + η) ≤ d := by
      calc d ^ (1.03 + η) ≤ d ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num; linarith)
        _ = d := Real.rpow_one d
    have hpos : 0 < d ^ (1.03 + η) := Real.rpow_pos_of_pos hd _
    have heq : d ^ 2 / (G * V ^ 2) * V = d ^ 2 / (G * V) := by field_simp
    rw [heq, div_le_iff₀ (by positivity)] at hm
    have hCb : 0 < Cb := by
      by_contra hc
      push Not at hc
      have : Cb * d ^ (1.03 + η) * (G * V) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hpos.le) (by positivity)
      nlinarith [sq_pos_of_pos hd]
    have h2 : d ^ 2 ≤ Cb * d * (G * V) := hm.trans (by gcongr)
    have h3 : d ≤ Cb * (G * V) := by nlinarith
    have h4 : d ^ 2 ≤ Cb ^ 2 * (G * V) ^ 2 := by nlinarith
    have h6 : (G * V) ^ 2 ≤ G * V ^ 2 := by nlinarith [mul_pos hG hV]
    have h7 : d ^ 3 ≤ d ^ 2 := by nlinarith [sq_nonneg d]
    have h8 : 0 ≤ 16 / cG ^ 5 * (G * V ^ 2) := by positivity
    nlinarith [sq_nonneg Cb]

set_option linter.unusedVariables false in
theorem assembly
    (h_rows : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
      (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
      ∃ R : ℝ, 0 < R ∧ ∃ Lrow : ℕ,
      ∀ L : ℕ, Lrow ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))
      (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) ≤ ENNReal.ofReal
          (R * flowG L β * flowV L β ^ 2 * flowLambda L β ^ (-247 / 250 : ℝ)))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => f B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)) := by
  have hrows := h_rows Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower
    rowWidth
  obtain ⟨τe₀, hτe₀, hrow⟩ := hrows
  refine ⟨τe₀, hτe₀, fun τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨R, hR, Lrow, rows⟩ := hrow τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨Crare, hCrare, Lrare, rare⟩ :=
    rare_shape_return_reduction C₀ hC₀ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cexit, hCexit, exit⟩ := rare_shape_exit_and_pair_bounds C₀ hC₀ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lexit, exit⟩ := exit (1 / 155) 100000 (by norm_num) (by norm_num)
  obtain ⟨Lsmall, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨3 + Crare * R, by positivity,
    max 1 (max Lsmall (max (max Lrare Lexit) Lrow)), ?_⟩
  intro L hL T hES β hβ hstart hstop
  have hhist := hES.1
  dsimp only
  intro f htrans hcap hmoment
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hb, hLambda⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhist hβ hstart hstop
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd := flowLambda_pos hL₁ (by linarith : (0 : ℝ) < β) hβ'
  have hd₁ := hLambda.trans (hsmall L (by omega) hL₁)
  have hGpos := (entry_pivotal_pointwise_inequalities hL₁ hβ).1
  have hVpos := flowV_pos hβ'
  obtain ⟨_, hrare⟩ := rare L (by omega) T hhist β hβ hstart hstop f htrans hcap hmoment
  obtain ⟨hexit, _⟩ := exit L (by omega) T hhist β hβ hstart hstop f htrans hcap hmoment
  have hrowL := rows L (by omega) T hES β hβ hstart hstop
  let F (A : Set (Fin 6 → ℤ)) :=
    if ENNReal.ofReal (flowLambda L β ^ (1 / 155 : ℝ)) < f A then f A else 0
  have hF (A : Set (Fin 6 → ℤ)) : F A ≤ f A := by
    dsimp only [F]
    split <;> simp
  have hsplit := splitPair hβ f F hF
    (fun A C => finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)
  dsimp only at hsplit
  rw [hsplit]
  have hclose := closePowers hd hd₁ hGpos hVpos hCrare.le hR.le hrowL
  have hsm : 3 * flowLambda L β ^ (1 + 1 / 155 : ℝ) ≤
      3 * flowLambda L β ^ (1 + 1 / 200 + 5 / 10000 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by norm_num)
  calc
    _ ≤ ENNReal.ofReal (3 * flowLambda L β ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) +
          ENNReal.ofReal (Crare * R * flowLambda L β ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) :=
      add_le_add (hexit.trans (ENNReal.ofReal_le_ofReal hsm)) (hrare.trans hclose)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

set_option linter.unusedVariables false in
/-- `ana:mixed-return#exponent-closure` from the baseline, the small-scale gain, the incoming mixture
`ana:positive-source#variation` and three local parts: the good-good arm pair `h_good`, the row
case analysis `h_rowcase` and the logarithmic window `h_logs`. -/
theorem of_parts
    (h_mixed_return_interpolated_baselines : ∀ (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cSrc η P : ℝ, 0 < C ∧ 0 < cSrc ∧ 0 < η ∧ 0 < P ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let V := flowV L β
            let d := flowLambda L β
            let k : ℝ := 48
            let m : ℕ := 100000
            let a := twoSourceExponent
            let h := twoSourceHeight L β
            let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
              let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
                flowLambda L b ^ (-(1/8) : ℝ)}
              let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
              if i = 0 then low else markedKernel L b x - low
            let x₀ := d ^ k * χ
            ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
            let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
            let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              (twoPointOff L (atχ s) A x y).toReal
            let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
                (s * sigmaOff L (atχ s) A x y / τ s A x y)
            let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
            let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              Real.exp (∫ r in s..χ, coeff r A x y / r)
            let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
            ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
                source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) ∧
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
                ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := good 0 s (y-x) + good 1 s (y-x)
                  let e := err s A x y
                  ENNReal.ofReal (factor s A x y * source s A x y *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm i)
                  (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
              (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
                (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3) ∧
              ∀ z ∈ Set.Icc x₀ χ,
              let u := z/χ
              let block := Set.Icc (max x₀ (z/2)) z
              let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
                factor s A x y * source s A x y / χ
              let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
                ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
                  good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
              let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
                (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
                  ∂rootedLaw L β) ^ (1 / (m : ℝ))
              ∀ v ∈ Set.Icc (d ^ k) 1,
                let bv := atχ (v*χ)
                let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
                ∀ j : Fin 2,
                  let base := h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V
                  let terminal := h j * V ^ ((1+a j)/2)
                  (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (C * d ^ (-ε) * base)) ∧
                  (1/2 < u → normRow j pv ≤ ENNReal.ofReal (C * d ^ (-ε) * terminal)) ∧
                  (d ^ (11/40 : ℝ) ≤ G →
                    d ^ 2 / (G * V ^ 2) * max base terminal ≤ C * d ^ (1.03 + η)))
    (h_mixed_return_small_scale_gain : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let V := flowV L β
            let d := flowLambda L β
            let a := twoSourceExponent
            let h := twoSourceHeight L β
            let θ := 2/7 + 8*δ
            G < d ^ (11/40 : ℝ) → ∀ v : ℝ, 0 < v → v < d ^ (8/25 : ℝ) →
              V ≤ M ^ 2 * d ^ (11/20 : ℝ) ∧
              v / Real.sqrt V ≤ 2*v/G ∧
              (∀ (j : Fin 2) (u : ℝ), 0 < u →
                (h j * V ^ (a j/2) * u ^ (-a j) * v) ^ (1/(1+a j)) * (G*u) ^ (a j/(1+a j)) =
                  (h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V) *
                    (v / Real.sqrt V) ^ (1/(1+a j))) ∧
              (∀ j : Fin 2, (v / Real.sqrt V) ^ (1/(1+a j)) ≤
                C * d ^ ((8/25 - θ)/(1+a j))) ∧
              (8/25 - 2/7) / (1 + a 0) = 3/175 ∧ (8/25 - 2/7) / (1 + a 1) = 4/175)
    (h_deleted_two_point_positive_variation : ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2))
    (h_good : ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    ∀ (cSrc Hb Φ : ℝ), 0 < cSrc → 0 ≤ Φ →
    let χ := chiReal L β
    let d := flowLambda L β
    let k : ℝ := 48
    let m : ℕ := 100000
    let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}
      let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
      if i = 0 then low else markedKernel L b x - low
    let x₀ := d ^ k * χ
    0 < x₀ → x₀ ≤ χ →
    ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    ContinuousOn atχ (Set.Icc x₀ χ) →
    let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (atχ s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
    (∀ s ∈ Set.Icc x₀ χ, 0 ≤ H s ∧ H s ≤ Hb) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y ≤ 2) →
    ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := good 0 s (y-x) + good 1 s (y-x)
          let e := err s A x y
          ENNReal.ofReal (factor s A x y * source s A x y *
            (if i = 1 then g else e) / ((g+e) * χ))
      (∀ z ∈ Set.Icc x₀ χ,
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        ∀ v ∈ Set.Icc (d ^ k) 1,
          let bv := atχ (v*χ)
          let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
          ∀ j : Fin 2, normRow j pv ≤ ENNReal.ofReal Φ) →
      (∫⁻ p, (sourceRowRate L β (arm 1)
          (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z-x)) p.1 p.2) ^ m
        ∂rootedLaw L β) ^ (1/(m : ℝ)) ≤
        ENNReal.ofReal (8 * cSrc * Hb ^ 4 * (Real.log (χ / x₀) + 1) ^ 2 * Φ))
    (h_rowcase : ∀ (cSrc Cbase ηb : ℝ) (hc : 0 < cSrc) (hη : 0 < ηb) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
        let k : ℝ := 48
        let m : ℕ := 100000
        let ε : ℝ := 1/100000
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          ∀ v ∈ Set.Icc (d ^ k) 1,
            let bv := atχ (v*χ)
            let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
            ∀ j : Fin 2,
              let base := h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V
              let terminal := h j * V ^ ((1+a j)/2)
              (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (Cbase * d ^ (-ε) * base)) →
              (1/2 < u → normRow j pv ≤ ENNReal.ofReal (Cbase * d ^ (-ε) * terminal)) →
              (d ^ (11/40 : ℝ) ≤ G →
                d ^ 2 / (G * V ^ 2) * max base terminal ≤ Cbase * d ^ (1.03 + ηb)) →
              normRow j pv ≤ ENNReal.ofReal (R₁ * G * V ^ 2 * d ^ (-(247/250) + 1/1000 : ℝ)))
    (h_logs : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ γ : ℝ≥0, γ ≤ β → entryS0 L / 2 ≤ flowTime L γ →
          flowLambda L β ^ (48 : ℝ) * chiReal L β ≤ chiReal L γ →
          0 < flowLambda L γ ∧ flowLambda L γ ≤ 1 ∧
            Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / flowLambda L β))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => f B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)) := by
  exact assembly (rows_of_parts h_mixed_return_interpolated_baselines
    h_mixed_return_small_scale_gain h_deleted_two_point_positive_variation h_good h_rowcase
    mask_bound h_logs) C₀ hC₀ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow
    rowPower rowWidth

end Auxiliary2110

end Z6
