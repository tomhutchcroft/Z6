module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.TripleContactPairMoments

/-!
# Dyadic spatial row rate, conditional on its inputs

Each good row is dominated by its even translation majorant; the attachment weight is a sum of
interactions, so the row functional is dominated by the tested sum of `J * (K * g)`. The rooted
tree norm, used at the two endpoints `q₀/2` and `∞` and interpolated by a height split with a
constant uniform in the exponent, bounds that tested sum; the Fourier moment at `q₀` is absorbed
into `λ^(-ε)` together with its logarithmic growth.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2102

private theorem intensity_pos_of_entry' {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

private theorem corrLength_pos_of_entry' {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β) :
    0 < corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h0 : 0 < (β : ℝ) := intensity_pos_of_entry' hL β.coe_nonneg hs
  have hS := flowS_pos hL h0 hβ'
  have hχ := chiReal_pos hβ'
  have : 0 < xiSqReal L β := by
    unfold flowS at hS
    exact (div_pos_iff_of_pos_right hχ).1 hS
  exact Real.sqrt_pos.2 this

end Auxiliary2102

set_option linter.unusedVariables false in
/-- H is the lattice convolution of the actual translation majorant with g. The real exponent
convention includes p = ∞.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. `η` is the closeness of q₀ to 3, not an error power. The exponent is chosen before
`M`, `τe₀` and the later constants, so it does not depend on them. -/
theorem dyadic_spatial_row_rate_of_inputs
    (h_dyadic_two_source_majorants : ∀ (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (ς : ℝ) (hς : 0 < ς) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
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
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
          IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
            {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ flowLambda L (atχ s) ^ (-(1/8) : ℝ)}) ∧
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
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u))
    (h_rooted_test_interpolated_tree_norm : ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal))
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ M : ℝ,
    ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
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
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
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
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          ∀ (i : Fin 2) (g h : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
            (∀ x, HasSum (fun y => (major i y).toReal * g (x-y)) (h x)) →
            ∀ p : ℝ≥0∞, ENNReal.ofReal (q₀/2) ≤ p →
              normRow i g ≤ ENNReal.ofReal (C * d ^ (-ε) * V ^ (1 - q₀/2 * p.toReal⁻¹)) *
                scaledNorm L β p h := by
  refine ⟨1, one_pos, fun M q₀ hq₀ hq₀' => ?_⟩
  have hq4 : q₀ ≤ 4 := by linarith
  obtain ⟨τe₀, hτe₀, hF⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, fun τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨CF, -, hFp⟩ := hF τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, LF, hFL⟩ := hFp q₀ hq₀
  obtain ⟨C₁, hC₁, L₁, h₁⟩ := h_rooted_test_interpolated_tree_norm (m : ℝ)
    (by exact_mod_cast hm) q₀ (by linarith) hq4 (ENNReal.ofReal (q₀ / 2)) le_rfl δ M c₀ K K'
    hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₂, h₂⟩ := h_rooted_test_interpolated_tree_norm (m : ℝ)
    (by exact_mod_cast hm) q₀ (by linarith) hq4 ⊤ le_top δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨CM, -, LM, hM⟩ := h_dyadic_two_source_majorants k cSrc hk hc 1 one_pos δ M c₀ K K'
    hδ hc₀ hc₀₁
  refine ⟨(C₂ + C₁) * (1 + Cp + Cp * (4 / ε) ^ 4), by positivity,
    max (max (max LF L₁) (max L₂ LM)) (max ⌈c₀⁻¹⌉₊ 1), ?_⟩
  intro L hL T hT β hβ hs hT' χ V d qPart x₀ atχ hatχ H τ coeff source factor good err herr
    hsrc z hz block mass ρ major normRow i g h hg hh p hp
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hLF, hL₁⟩, hL₂, hLM⟩, hLc, hL1⟩ := hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hξ : 0 < corrLength L β := Auxiliary2102.corrLength_pos_of_entry' hL1 hβ hs
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc hT.1 hβ hs hT'
  -- the two-source majorants: row domination and finite mass
  obtain ⟨-, -, hM2⟩ := hM L hLM T hT.1 β hβ hs hT' atχ hatχ
  obtain ⟨-, -, hρle, hmass, -, -⟩ := hM2 err herr hsrc z hz
  have hfin : ∀ y, major i y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass i))
      (le_tsum _ y)
  have hq : ∀ b y, qPart i b (-y) = qPart i b y := by
    intro b y
    simp only [qPart, Auxiliary426.marked_neg, Auxiliary2102.fourier_low_neg]
  have heven : ∀ y, major i (-y) = major i y := by
    intro y
    simp only [major, good, hq]
  have hh0 : ∀ x, 0 ≤ h x := fun x =>
    (hh x).nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hg _)
  have hrow := Auxiliary2102.row_le_tested L β (ρ i) (major i) (fun A x y => hρle i A x y) heven hfin
    g h hg hh
  have hcval : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 =
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) := by
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hχ.le,
      ENNReal.ofReal_div_of_pos (by positivity)]
  have hstep1 : normRow i g ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := by
    refine Auxiliary2102.lp_const_le (rootedLaw L β) m hm
      (fun q => sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) q.1 q.2)
      (fun q => testedSum (Auxiliary2102.convJ L h) q.1 q.2) _ ENNReal.ofReal_ne_top
      (fun q => ?_) (Auxiliary343.aestronglyMeasurable_rootedLaw L β _)
    rw [← hcval]
    exact hrow q.1 q.2
  -- the uniform rooted tree norm
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m : ℝ) :=
    ENNReal.one_le_ofReal.2 (by exact_mod_cast hm)
  have hT1 := Auxiliary2102.tree_uniform hβ hξ (ENNReal.ofReal (m : ℝ)) hP1 C₁ C₂ q₀ hC₁ hC₂.le
    (by linarith) (fun g' hg' => h₁ L hL₁ T hT.1 β hβ hs hT' g' hg')
    (fun g' hg' => h₂ L hL₂ T hT.1 β hβ hs hT' g' hg') p hp (Auxiliary2102.convJ L h)
    (Auxiliary2102.convJ_lt_top L h hh0)
  have he : q₀ / (2 * p.toReal) = q₀ / 2 * p.toReal⁻¹ := by ring
  rw [he] at hT1
  -- the Fourier moment
  obtain ⟨-, hint, hbound⟩ := hFL L hLF T hT β hβ hs hT'
  have hΦ := Auxiliary2102.phi_norm_pow_le hβ (by linarith : (0 : ℝ) < q₀) hint hbound
  have hρ : p.toReal = 0 ∨ q₀ / 2 ≤ p.toReal := by
    by_cases hptop : p = ⊤
    · left
      simp [hptop]
    · right
      have := ENNReal.toReal_mono hptop hp
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hΦf := Auxiliary2102.phi_factor_le _ (by linarith) hΦ hρ
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_trans (ENNReal.one_le_ofReal.2 (by linarith)) hp
  have hconv := Auxiliary2102.scaledNorm_convJ_le hL1 β hp1 h hh0
  have hlog := Auxiliary2102.log_absorb hd0 hd1 hε hCp.le
  have hA0 : 0 ≤ Cp * (1 + Real.log (1 / flowLambda L β) ^ 4) := by positivity
  have hVp : 0 ≤ flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) := by positivity
  show normRow i g ≤ ENNReal.ofReal ((C₂ + C₁) * (1 + Cp + Cp * (4 / ε) ^ 4) *
      flowLambda L β ^ (-ε) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹)) * scaledNorm L β p h
  have hkey : ∀ (a b e : ℝ) (S : ℝ≥0∞), 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a * (ENNReal.ofReal b * ENNReal.ofReal e * S) =
        ENNReal.ofReal (a * b * e) * S := by
    intro a b e S ha hb
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
    ring
  calc normRow i g ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := hstep1
    _ ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
        (ENNReal.ofReal ((C₂ + C₁) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹)) *
          ENNReal.ofReal (1 + Cp * (1 + Real.log (1 / flowLambda L β) ^ 4)) *
          scaledNorm L β p h) := by
        gcongr
        refine hT1.trans ?_
        gcongr
        · rw [ENNReal.ofReal_add zero_le_one hA0, ENNReal.ofReal_one]
          exact hΦf
    _ = ENNReal.ofReal ((C₂ + C₁) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) *
          (1 + Cp * (1 + Real.log (1 / flowLambda L β) ^ 4))) * scaledNorm L β p h := by
        rw [hkey _ _ _ _ (by positivity) (by positivity)]
        congr 2
        field_simp
    _ ≤ _ := by
        gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        calc (C₂ + C₁) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) *
              (1 + Cp * (1 + Real.log (1 / flowLambda L β) ^ 4))
            ≤ (C₂ + C₁) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) *
              ((1 + Cp + Cp * (4 / ε) ^ 4) * flowLambda L β ^ (-ε)) := by gcongr
          _ = _ := by ring

end Z6
