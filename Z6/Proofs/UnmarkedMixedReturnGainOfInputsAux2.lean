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
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Concentration.MixedReturnParams
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Exploration bound of the unmarked mixed return from its parts

The composition of the inputs of `ana:mixed-return#exponent-closure` with the incoming mixture
(`ana:positive-source#variation`), the three row bounds (`ana:mixed-three`) and four local
estimates: the good-good arm pair, the row case analysis, the masked arm pairs and the logarithmic
window.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2110

/-- The closing arithmetic of the exploration bound: the masked pairs and the good-good pair. -/
theorem close_rows {d G V χ x₀ Cbase cSrc R₁ R₂ : ℝ} {X Mk N : ℝ≥0∞}
    (hd : 0 < d) (hd1 : d ≤ 1) (hχ : 0 < χ) (hx₀ : x₀ = d ^ (48 : ℝ) * χ)
    (hG : 0 < G) (hV : 0 < V) (hc : 0 < cSrc) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hX : X ≤ Mk + N) (hMk : Mk ≤ ENNReal.ofReal (Cbase * d ^ 3))
    (hN : N ≤ ENNReal.ofReal (8 * cSrc * (2 * Real.log (1 / d)) ^ 4 *
      (Real.log (χ / x₀) + 1) ^ 2 * (R₁ * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ))))
    (hA : Cbase * d ^ 3 ≤ R₂ * G * V ^ 2 * d ^ (-(247 / 250) : ℝ)) :
    X ≤ ENNReal.ofReal ((R₂ + 8 * cSrc * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) * R₁) * G * V ^ 2 *
      d ^ (-247 / 250 : ℝ)) := by
  have hlogx : Real.log (χ / x₀) = 48 * Real.log (1 / d) := by
    rw [hx₀, div_mul_cancel_right₀ hχ.ne', Real.log_inv, Real.log_rpow hd, one_div, Real.log_inv]
    ring
  rw [hlogx] at hN
  have hab := log_absorb hd hd1
  have hpow : d ^ (-(247 / 250) + 1 / 1000 : ℝ) * d ^ (-(1 / 1000) : ℝ) = d ^ (-247 / 250 : ℝ) := by
    rw [← Real.rpow_add hd]
    norm_num
  have hA' : Cbase * d ^ 3 ≤ R₂ * G * V ^ 2 * d ^ (-247 / 250 : ℝ) := by
    convert hA using 3
    norm_num
  have hB : 8 * cSrc * (2 * Real.log (1 / d)) ^ 4 * (48 * Real.log (1 / d) + 1) ^ 2 *
      (R₁ * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) ≤
      8 * cSrc * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) * R₁ * G * V ^ 2 * d ^ (-247 / 250 : ℝ) := by
    rw [← hpow]
    calc 8 * cSrc * (2 * Real.log (1 / d)) ^ 4 * (48 * Real.log (1 / d) + 1) ^ 2 *
          (R₁ * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ))
        = 8 * cSrc * ((2 * Real.log (1 / d)) ^ 4 * (48 * Real.log (1 / d) + 1) ^ 2) *
          (R₁ * G * V ^ 2) * d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by ring
      _ ≤ 8 * cSrc * (16 * 6000 ^ 4 * (49 * 6000) ^ 2 * d ^ (-(1 / 1000) : ℝ)) *
          (R₁ * G * V ^ 2) * d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by gcongr
      _ = _ := by ring
  refine hX.trans ((add_le_add (hMk.trans (ENNReal.ofReal_le_ofReal hA'))
    (hN.trans (ENNReal.ofReal_le_ofReal hB))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

set_option linter.unusedVariables false in
/-- The exploration bound `h_rows` of `assembly` from the baseline, the small-scale gain, the
incoming mixture and four local parts. -/
theorem rows_of_parts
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
    (h_mask : ∀ (δ : ℝ), δ ≤ 1e-8 → ∀ (η : ℝ), 0 < η → ∀ (Cb Cs cG : ℝ), 0 < cG →
    ∃ R₂ : ℝ, 0 < R₂ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (d G V : ℝ), 0 < d → d ≤ d₀ → 0 < G → G ≤ 1 → 0 < V → V ≤ 1 →
      cG * d ^ (2/7 + 8*δ) ≤ G →
      (G < d ^ (11/40 : ℝ) → ∀ v' : ℝ, 0 < v' → v' < d ^ (8/25 : ℝ) →
        v' / Real.sqrt V ≤ 2*v'/G) →
      (d ^ (11/40 : ℝ) ≤ G → d ^ 2 / (G * V ^ 2) *
        max (1 ^ (1/(1+1:ℝ)) * G ^ ((1:ℝ)/(1+1)) * Real.sqrt V) (1 * V ^ ((1+1:ℝ)/2)) ≤
          Cb * d ^ (1.03 + η)) →
      Cs * d ^ 3 ≤ R₂ * G * V ^ 2 * d ^ (-(247/250) : ℝ))
    (h_logs : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ γ : ℝ≥0, γ ≤ β → entryS0 L / 2 ≤ flowTime L γ →
          flowLambda L β ^ (48 : ℝ) * chiReal L β ≤ chiReal L γ →
          0 < flowLambda L γ ∧ flowLambda L γ ≤ 1 ∧
            Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / flowLambda L β))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
      (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          (R * flowG L β * flowV L β ^ 2 * flowLambda L β ^ (-247 / 250 : ℝ)) := by
  have hε : (0 : ℝ) < 1 / 100000 := by norm_num
  obtain ⟨Cbase, cSrc, ηb, Pb, hCbase, hcSrc, hηb, hPb, Lbase, hbase⟩ :=
    h_mixed_return_interpolated_baselines (1 / 100000) hε δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Csmall, hCsmall, Lsmall, hsmall⟩ :=
    h_mixed_return_small_scale_gain δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨τ₃, hτ₃, hrc⟩ := h_rowcase cSrc Cbase ηb hcSrc hηb Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₄, hτ₄, hvar⟩ := h_deleted_two_point_positive_variation 48 (by norm_num)
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cG, hcG, Lg, hscale⟩ := scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Llog, hlog⟩ := h_logs δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨R₂, hR₂, d₂, hd₂, hmask⟩ := h_mask δ hδ ηb hηb Cbase Cbase cG hcG
  refine ⟨min τ₃ τ₄, lt_min hτ₃ hτ₄,
    fun τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
      rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
      rowEnvelopeConst => ?_⟩
  obtain ⟨R₁, hR₁, Lrc, hrc⟩ := hrc τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Lv, hv⟩ := hvar τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ld, hLd⟩ := Auxiliary269.exists_entryJ_small hc₀
    (lt_min hd₂ (by norm_num : (0 : ℝ) < 1 / 3))
  refine ⟨R₂ + 8 * cSrc * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) * R₁, by positivity,
    max 1 (max (max Lbase Lsmall) (max (max Lrc Lv) (max Lg (max Llog Ld)))), ?_⟩
  intro L hL T hES β hβ hs hT g
  have hL₁ : 1 ≤ L := by omega
  have hhist : EntryHistory L δ M c₀ K K' T := hES.1
  obtain ⟨hb12, hLam⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhist hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < flowLambda L β := flowLambda_pos hL₁ (by linarith : (0 : ℝ) < β) hβ'
  have hdsmall := hLam.trans (hLd L (by omega) hL₁)
  have hdd₂ : flowLambda L β ≤ d₂ := hdsmall.trans (min_le_left _ _)
  have hd3 : flowLambda L β ≤ 1 / 3 := hdsmall.trans (min_le_right _ _)
  have hd1 : flowLambda L β ≤ 1 := by linarith
  obtain ⟨hG, hG1, hV, hV1⟩ := flowG_flowV_bounds hL₁ hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hGc := hscale L (by omega) T hhist β hβ hs hT
  obtain ⟨B, hBχ, hBc, hBwin, hduh, hE12⟩ := hv L (by omega) T hES β hβ hs hT
  have hchart : ∀ s ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      B s ≤ β ∧ chiReal L (B s) = s := fun s hsI => ⟨(hBwin s hsI).1, (hBwin s hsI).2.1⟩
  obtain ⟨err, herrm, hsplit, -, hmasked, hrowsB⟩ :=
    hbase L (by omega) T hhist β hβ hs hT B hchart
  have hx₀χ : flowLambda L β ^ (48 : ℝ) * chiReal L β ≤ chiReal L β :=
    mul_le_of_le_one_left hχ.le (Real.rpow_le_one hd.le hd1 (by norm_num))
  have hArm := arm_cover hx₀χ hχ B hBχ hBc cSrc err herrm hsplit
    (fun A x y => ⟨(hduh A x y).2.1, (hduh A x y).2.2⟩)
  have hsplitN := explorationNorm_le_masked_add_nat (L := L) (β := β) (m := 100000)
    (by norm_num) _ hArm
  have hx₀pos : 0 < flowLambda L β ^ (48 : ℝ) * chiReal L β :=
    mul_pos (Real.rpow_pos_of_pos hd _) hχ
  have hΦ : 0 ≤ R₁ * flowG L β * flowV L β ^ 2 *
      flowLambda L β ^ (-(247 / 250) + 1 / 1000 : ℝ) := by positivity
  have hH : ∀ s ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      0 ≤ Real.log (1 / flowLambda L (B s)) ∧
        Real.log (1 / flowLambda L (B s)) ≤ 2 * Real.log (1 / flowLambda L β) := by
    intro s hsI
    obtain ⟨hp, hp1, hl⟩ := hlog L (by omega) T hhist β hβ hs hT (B s) (hBwin s hsI).1
      (hBwin s hsI).2.2 (by rw [(hBwin s hsI).2.1]; exact hsI.1)
    exact ⟨Real.log_nonneg (one_le_one_div hp hp1), hl⟩
  have hb0 : flowLambda L β ^ (11/40 : ℝ) ≤ flowG L β →
      flowLambda L β ^ 2 / (flowG L β * flowV L β ^ 2) *
        max (1 ^ (1/(1+1:ℝ)) * flowG L β ^ ((1:ℝ)/(1+1)) * Real.sqrt (flowV L β))
          (1 * flowV L β ^ ((1+1:ℝ)/2)) ≤ Cbase * flowLambda L β ^ (1.03 + ηb) := by
    intro hGb
    have := (hrowsB (chiReal L β) ⟨hx₀χ, le_rfl⟩ 1 ⟨Real.rpow_le_one hd.le hd1 (by norm_num),
      le_rfl⟩ 0).2.2 hGb
    simpa [twoSourceExponent, twoSourceHeight] using this
  have hA := hmask (flowLambda L β) (flowG L β) (flowV L β) hd hdd₂ hG hG1 hV hV1 hGc
    (fun hGs v' h0 h1 => (hsmall L (by omega) T hhist β hβ hs hT hGs v' h0 h1).2.1) hb0
  have hN := h_good L β hβ cSrc (2 * Real.log (1 / flowLambda L β))
    (R₁ * flowG L β * flowV L β ^ 2 * flowLambda L β ^ (-(247 / 250) + 1 / 1000 : ℝ))
    hcSrc hΦ hx₀pos hx₀χ B hchart hBc hH (fun s hsI A x y => (hE12 A x y s hsI).2) err herrm
    hsplit (fun z hz v hv j => hrc L (by omega) T hES β hβ hs hT B hchart err herrm hsplit
      z hz v hv j (hrowsB z hz v hv j).1 (hrowsB z hz v hv j).2.1 (hrowsB z hz v hv j).2.2)
  rw [show (100000 : ℝ) = ((100000 : ℕ) : ℝ) by norm_num]
  exact close_rows hd hd1 hχ rfl hG hV hcSrc hR₁ hR₂ hsplitN hmasked hN hA

end Auxiliary2110

end Z6
