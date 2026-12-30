module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.DyadicDeletedSourceBlockBoundsAux

/-! # Dyadic deleted-source block bounds -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem history_lambda_lower {c d e j : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdhalf : d ≤ 1 / 2) (hdc : d ≤ c ^ 2) (hdj : d ≤ c⁻¹ * j)
    (he : d ≤ e ∨ c * j ≤ e) : d ^ 2 ≤ e := by
  rcases he with h | h
  · exact (by nlinarith [mul_nonneg hd.le (show 0 ≤ 1 - d by linarith)] : d ^ 2 ≤ d).trans h
  · have hj : d * c ≤ j := (le_div_iff₀ hc).mp (by simpa [inv_mul_eq_div] using hdj)
    linarith [mul_le_mul_of_nonneg_right hdc hd.le, mul_le_mul_of_nonneg_left hj hc.le]

private theorem history_point_bounds {L : ℕ} {β γ : ℝ≥0} {x y Cw : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (htx : flowTime L β = Real.log x) (hty : flowTime L γ = Real.log y)
    (hd : 0 < flowLambda L β) (hdhalf : flowLambda L β ≤ 1 / 2)
    (hLam : 0 < flowLambda L γ)
    (hlo : flowLambda L β ^ 2 ≤ flowLambda L γ)
    (hhi : flowLambda L γ ≤ 2 * flowLambda L β)
    (hZ : 0 < zetaReal L β)
    (hζ : |zetaReal L γ / (zetaReal L β * Real.exp (-2 * (flowTime L β - flowTime L γ))) - 1| ≤
      Cw * flowLambda L β * Real.log (1 / flowLambda L β))
    (hε : Cw * flowLambda L β * Real.log (1 / flowLambda L β) ≤ 1 / 2) :
    0 ≤ Real.log (1 / flowLambda L γ) ∧
    Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / flowLambda L β) ∧
    1 / 2 * (zetaReal L β * (y / x) ^ 2) ≤ zetaReal L γ ∧
    zetaReal L γ ≤ 3 / 2 * (zetaReal L β * (y / x) ^ 2) := by
  have hlog0 : 0 ≤ Real.log (1 / flowLambda L γ) :=
    Real.log_nonneg ((le_div_iff₀ hLam).2 (by linarith))
  have hlog := Real.log_le_log (one_div_pos.mpr hLam)
    (one_div_le_one_div_of_le (sq_pos_of_pos hd) hlo)
  have hlog' : Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / flowLambda L β) := by
    simpa [one_div, Real.log_inv, Real.log_pow] using hlog
  have hr : Real.exp (-(flowTime L β - flowTime L γ)) = y / x := by
    rw [neg_sub, Real.exp_sub, hty, htx, Real.exp_log hy, Real.exp_log hx]
  have hr2 : Real.exp (-2 * (flowTime L β - flowTime L γ)) = (y / x) ^ 2 := by
    rw [← hr, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hD : 0 < zetaReal L β * (y / x) ^ 2 := mul_pos hZ (sq_pos_of_pos (div_pos hy hx))
  rw [hr2] at hζ
  obtain ⟨hlo', hhi'⟩ := abs_le.mp (hζ.trans hε)
  exact ⟨hlog0, hlog', (le_div_iff₀ hD).mp (by linarith), (div_le_iff₀ hD).mp (by linarith)⟩

set_option linter.unusedVariables false in
/-- A partial block can start at any point between max(x₀,z/2) and z. The majorant is common to all
such lower endpoints. The good part uses the proportional split of the source by the two
majorants.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem dyadic_deleted_source_block_bounds_of_inputs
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
    (h_clipped_deleted_source_bounds : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v))
    (h_stopped_marked_energy_and_late_fourier : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ ∧
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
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
    (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)) := by
  classical
  obtain ⟨τv, hτv, hv⟩ := h_deleted_two_point_positive_variation W hW Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τs, hτs, hs⟩ := h_clipped_deleted_source_bounds W hW P hP Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τi, hτi, hi⟩ := h_stopped_marked_energy_and_late_fourier Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, Cw, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window W 1 hW.le zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lsm, hsm⟩ := Auxiliary349.small_coupling c₀ Cw hc₀
  obtain ⟨Le, hLe⟩ := eventually_atTop.1
    (Auxiliary603.tendsto_entryR.eventually_ge_atTop (2 * Cb))
  refine ⟨min τv (min τs τi), lt_min hτv (lt_min hτs hτi), ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  simp only [le_min_iff] at hτ
  obtain ⟨Lv, hvar⟩ := hv τe hτe hτ.1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cs, hCs, Ls, hsrc⟩ := hs τe hτe hτ.2.1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Ci, hCi, _, _, henergy⟩ := hi τe hτe hτ.2.2 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Li, henergy⟩ := henergy 4 (by norm_num)
  let A := max Ci CI
  have hA : 0 < A := hCi.trans_le (le_max_left ..)
  let C := 768 * Cs * (1 + Real.sqrt A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max 1 (max Lv (max Ls (max Li (max Lw (max Lsm Le))))), ?_⟩
  intro L hL T hStand β hβ hstart hend x v₀ x₀
  simp only [max_le_iff] at hL
  obtain ⟨hL, hLv, hLs, hLi, hLw, hLsm, hLLe⟩ := hL
  have hEntry := hStand.1
  obtain ⟨_, hwindow, hbelow⟩ := hw L hLw T hEntry
  obtain ⟨B, hBx, hBc, hB, hvInt, hE⟩ := hvar L hLv T hStand β hβ hstart hend
  obtain ⟨Bs, _, _, hBs, err₀, herr₀, hsrc₀⟩ := hsrc L hLs T hStand β hβ hstart hend
  refine ⟨B, hBx, hBc, hB, ?_⟩
  intro τ σ H a b E
  have hsub (y : ℝ) (hy : y ∈ Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hB y hy).1).trans_lt hβ
  have hsubs (y : ℝ) (hy : y ∈ Icc x₀ x) : (Bs y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hBs y hy).1).trans_lt hβ
  have hχinv (y : ℝ) (hy : y ∈ Icc x₀ x) : chiReal L (B y) = y := (hB y hy).2.1
  have hB_eq (y : ℝ) (hy : y ∈ Icc x₀ x) : Bs y = B y := by
    apply NNReal.coe_injective
    exact (Auxiliary745.chi_strictMonoOn hL).1.injOn (Auxiliary745.coe_mem hL (hsubs y hy))
      (Auxiliary745.coe_mem hL (hsub y hy)) ((hBs y hy).2.1.trans (hχinv y hy).symm)
  have hBmono : MonotoneOn B (Icc x₀ x) := by
    intro y hy z hz h
    apply NNReal.coe_le_coe.mp
    exact (Auxiliary745.chi_strictMonoOn hL).1.le_iff_le (Auxiliary745.coe_mem hL (hsub y hy))
      (Auxiliary745.coe_mem hL (hsub z hz)) |>.mp (by simpa only [hχinv y hy, hχinv z hz] using h)
  have htp (y : ℝ) (hy : y ∈ Icc x₀ x) : flowTime L (B y) = Real.log y := by
    rw [flowTime, hχinv y hy]
  have htime (y : ℝ) (hy : y ∈ Icc x₀ x) : flowTime L (B y) ≤ T := by
    have hy0 := chiReal_pos (L := L) (β := (B y : ℝ)) (by simpa using hsub y hy)
    rw [hχinv y hy] at hy0
    exact (htp y hy).le.trans ((Real.log_le_log hy0 hy.2).trans hend)
  have hhalf (y : ℝ) (hy : y ∈ Icc x₀ x) : (1 / 2 : ℝ) ≤ B y :=
    (hbelow (B y) (hsub y hy) (hB y hy).2.2 (htime y hy)).1
  have hpos (y : ℝ) (hy : y ∈ Icc x₀ x) : 0 < (B y : ℝ) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hhalf y hy)
  let d := flowLambda L β
  have hx : 0 < x := chiReal_pos (by simpa using hβ)
  have hentry := Auxiliary269.lambda_le_of_stopped hL hEntry hβ hstart hend
  have hd : 0 < d := flowLambda_pos hL (by linarith [hentry.1]) (by simpa using hβ)
  obtain ⟨hdhalf, hdsmall, hε⟩ := hsm L hLsm d hd hentry.2
  have hx₀ : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hd _) hx
  have hx₀x : x₀ ≤ x := mul_le_of_le_one_left hx.le
    (Real.rpow_le_one hd.le (hdhalf.trans (by norm_num)) hW.le)
  have hZ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hH (y : ℝ) (hy : y ∈ Icc x₀ x) :
      0 ≤ H y ∧ H y ≤ 2 * H x ∧
      1 / 2 * (zetaReal L β * (y / x) ^ 2) ≤ zetaReal L (B y) ∧
      zetaReal L (B y) ≤ 3 / 2 * (zetaReal L β * (y / x) ^ 2) := by
    have hy0 := hx₀.trans_le hy.1
    have hdiff : flowTime L β - flowTime L (B y) ≤ W * Real.log (1 / d) := by
      rw [htp y hy]
      exact Auxiliary349.history_time hd hx hy.1
    obtain ⟨hl, _, _, hz⟩ :=
      (hwindow β hβ hstart hend).2.2.2.1 (B y) (hB y hy).1 hdiff
    have hly := flowLambda_pos hL (hpos y hy) (by simpa using hsub y hy)
    have hlow : d ^ 2 ≤ flowLambda L (B y) := by
      apply history_lambda_lower hc₀ hd hdhalf hdsmall hentry.2
      by_cases hlate : entryS0 L ≤ flowTime L (B y)
      · exact Or.inl ((hwindow β hβ hstart hend).2.2.1 (B y) (hB y hy).1 hlate).2.2.2
      · exact Or.inr (hEntry.2 (B y) (hsub y hy) (hB y hy).2.2 (le_of_not_ge hlate)).2.1
    have h := history_point_bounds hx hy0 rfl (htp y hy) hd hdhalf hly hlow hl hZ hz hε
    have hHx : H x = Real.log (1 / flowLambda L β) := by
      change Real.log (1 / flowLambda L (B x)) = _
      rw [hBx]
    rw [hHx]
    exact h
  have henergy' (z : ℝ) (hz : z ∈ Icc x₀ x) : markedSquareIntegral L (B z) ≤ A := by
    by_cases hz' : entryS0 L ≤ flowTime L (B z)
    · exact ((henergy L hLi T hStand (B z) (hsub z hz) hz' (htime z hz)).1).trans (le_max_left ..)
    · have hmargin : Cb * entryR L ≤ entryS0 L / 2 := by
        have hR := one_le_entryR hL
        change _ ≤ entryR L ^ 2 / 2
        calc
          _ ≤ (entryR L / 2) * entryR L := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hLe L hLLe))
            (zero_le_one.trans hR)
          _ = entryR L ^ 2 / 2 := by ring
      exact (hStand.2.2.1 (B z) (hsub z hz) (hmargin.trans (hB z hz).2.2)
        (le_of_not_ge hz')).2.trans (le_max_right ..)
  apply Auxiliary349.assemble_blocks hL hx hx₀ hx₀x hBc hsub hpos hχinv hBmono hCs hC hA
    (Z := zetaReal L β) (P := P) (err₀ := err₀)
    hZ.le (fun U u v y => a U u v y / y) b E
  · exact fun U u v => ⟨(hvInt U u v).1, (hvInt U u v).2.1⟩
  · intro U u v y
    dsimp [b]
    ring
  · exact hE
  · exact hH
  · exact henergy'
  · intro U u y hy
    simpa only [hB_eq y hy] using herr₀ U u y hy
  · intro U u v y hy
    have hs := hsrc₀ U u v y hy
    dsimp only at hs
    simpa only [hB_eq y hy] using hs
  · rfl

end Z6
