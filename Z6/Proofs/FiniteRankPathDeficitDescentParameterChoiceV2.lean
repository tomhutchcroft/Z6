module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Choice of rank and range for the path-deficit descent -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem v2_exists_odd_rank (n₀ : ℕ) {CM ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Odd N ∧ max 2701 (n₀ + 1) ≤ N ∧ CM / (N : ℝ) ≤ ε / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (CM / (ε / 2))
  let m := max (max 2701 (n₀ + 1)) k
  let N := 2 * m + 1
  have hm : max 2701 (n₀ + 1) ≤ m := le_max_left _ _
  have hkN : k ≤ N := (le_max_right (max 2701 (n₀ + 1)) k).trans (by dsimp [m, N]; omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  refine ⟨N, ⟨m, rfl⟩, hm.trans (by dsimp [N]; omega), (div_le_iff₀ hN).2 ?_⟩
  have h := (div_le_iff₀ (by positivity : 0 < ε / 2)).1
    (hk.trans (by exact_mod_cast hkN : (k : ℝ) ≤ N))
  rwa [mul_comm] at h

/-- Half the damping from the minimal time separation absorbs the initial inverse power. -/
private theorem aux36_eventually_entry_damping {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, Real.exp (-(entryS0 L) / 8) ≤ (c₀ * entryJ L) ^ C := by
  filter_upwards [tendsto_log_rangeCount.eventually_ge_atTop (max (16 * C) (-Real.log c₀)),
    eventually_ge_atTop (1 : ℕ)] with L hlog hL
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hlarge := (le_max_left (16 * C) (-Real.log c₀)).trans hlog
  have hc := (le_max_right (16 * C) (-Real.log c₀)).trans hlog
  have hlog0 : 0 ≤ Real.log (rangeCount L) := (by positivity : 0 ≤ 16 * C).trans hlarge
  have hquad := mul_le_mul_of_nonneg_right hlarge hlog0
  have hlin := mul_le_mul_of_nonneg_right hc hC.le
  rw [entryS0_eq, Real.rpow_def_of_pos (mul_pos hc₀ (entryJ_pos hL)), Real.log_mul hc₀.ne',
    entryJ, Real.log_inv]
  · apply Real.exp_le_exp.mpr
    nlinarith only [hlog0, hquad, hlin]
  · exact (inv_pos.mpr hD).ne'

private theorem aux36_eventually_entry_power_small {c₀ A d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * (c₀⁻¹ * entryJ L) ^ d ≤ ε / 2 := by
  have hbase : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹
  have hpow := hbase.rpow_const_nhds_zero hd
  have hlim : Tendsto (fun L => A * (c₀⁻¹ * entryJ L) ^ d) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul A
  exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).mono fun _ h => h.le

private theorem aux36_damped_le_power {x y C q gap s₀ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hgap : s₀ / 2 ≤ gap) (hlog : 4 * q * Real.log (1 / x) ≤ gap)
    (hentry : Real.exp (-s₀ / 8) ≤ y ^ C) :
    Real.exp (-gap / 2) * y ^ (-C) ≤ x ^ q := by
  have hquarter : Real.exp (-gap / 4) ≤ x ^ q := by
    rw [Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    rw [one_div, Real.log_inv] at hlog
    linarith only [hlog]
  have hinitial : Real.exp (-gap / 4) * y ^ (-C) ≤ 1 := calc
    _ ≤ y ^ C * y ^ (-C) := by
      exact mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr (by linarith only [hgap])).trans hentry) (by positivity)
    _ = 1 := by rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  calc
    _ = Real.exp (-gap / 4) * (Real.exp (-gap / 4) * y ^ (-C)) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ x ^ q * 1 := mul_le_mul hquarter hinitial (by positivity) (by positivity)
    _ = _ := mul_one _

set_option linter.unusedVariables false in
theorem finite_rank_path_deficit_descent_parameter_choice_of_inputs_v2
    (h_second_moment_and_spatial_path_deficit_descent_bound :
      ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
        ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        1 ≤ profileOrder →
        ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
                ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Θ := C * flowLambda L β ^ d N ce +
              C * Real.exp (-(flowTime L β - flowTime L βs) / 2) * flowLambda L βs ^ (-C)
            let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
            let eA (n : ℕ) [NeZero n] (i : Fin n) :=
              normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
            let eK (n : ℕ) [NeZero n] :=
              normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
            let eξ (n : ℕ) [NeZero n] :=
              spatialPathDeficitCoeff L β n -
                (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
            ∀ (n : ℕ) [NeZero n], n ≤ N →
              (∀ r : ℕ, n ≤ r → r ≤ N →
                (∏ l ∈ Finset.Ico n r, ((l : ℝ) + 2) / ((l : ℝ) + 1)) =
                  ((r : ℝ) + 1) / ((n : ℝ) + 1) ∧
                (((r : ℝ) + 1) / ((n : ℝ) + 1)) * (((r : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹) ∧
              CM / ((N : ℝ) * ((n : ℝ) + 1)) *
                (∑ r ∈ Finset.Ico n N, ((1 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) +
                  2 / (((r : ℝ) + 2) * ((r : ℝ) + 3)))) ≤
                3 * CM / ((N : ℝ) * n * ((n : ℝ) + 1)) ∧
              |eK n| + |eξ n| ≤ CM / ((N : ℝ) * ((n : ℝ) + 1)) + C * Θ ∧
              ∀ i : Fin n, |eH n| + |eA n i| + |eK n| + |eξ n| ≤ CM / (N : ℝ) + C * Θ)
    (h_scalar_and_marked_path_deficit_descent_bound :
      ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
        ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        1 ≤ profileOrder →
        ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
                ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Θ := C * flowLambda L β ^ d N ce +
              C * Real.exp (-(flowTime L β - flowTime L βs) / 2) * flowLambda L βs ^ (-C)
            let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
            let eA (n : ℕ) [NeZero n] (i : Fin n) :=
              normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
            ∀ (n : ℕ) [NeZero n], n ≤ N →
              (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 2) / (r : ℝ)) =
                (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) ∧
              (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 3) / ((r : ℝ) + 1)) =
                ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ∧
              |eH n| ≤ CM / ((N : ℝ) * n * ((n : ℝ) + 1)) + Θ ∧
              ∀ i : Fin n, |eA n i| ≤ CM / ((N : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) + Θ)
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ n₀ : ℕ, ∀ ε > (0 : ℝ),
    ∃ N : ℕ, Odd N ∧ max 2701 (n₀ + 1) ≤ N ∧ CM / (N : ℝ) ≤ ε / 2 ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ d C p : ℝ, 0 < d → 0 < C → 0 < p →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
            ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let damped := Real.exp (-(flowTime L β - flowTime L βs) / 2) *
          flowLambda L βs ^ (-C)
        damped ≤ flowLambda L β ^ p ∧ (C + C ^ 2) * flowLambda L β ^ d ≤ ε / 2 ∧
        let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
        let eA (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
        let eK (n : ℕ) [NeZero n] :=
          normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eξ (n : ℕ) [NeZero n] :=
          spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          |eH n| + |eA n i| + |eK n| + |eξ n| ≤ ε := by
  obtain ⟨D, hDpos, hLast⟩ :=
    h_second_moment_and_spatial_path_deficit_descent_bound Cboundary hCboundary Cb CopAbs
      δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, hFirst⟩ :=
    h_scalar_and_marked_path_deficit_descent_bound Cboundary hCboundary Cb CopAbs
      δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  intro M
  obtain ⟨CMlast, hCMlast, hLast⟩ := hLast M
  obtain ⟨CMfirst, hCMfirst, hFirst⟩ := hFirst M
  let CM := max CMlast CMfirst
  refine ⟨CM, hCMfirst.trans_le (le_max_right _ _), ?_⟩
  intro n₀ ε hε
  obtain ⟨N, hNodd, hNrank, hNε⟩ := v2_exists_odd_rank n₀ (CM := CM) hε
  have hNmin : 2701 ≤ N := (le_max_left _ _).trans hNrank
  have hNpos : 0 < N := by omega
  let instN : NeZero N := ⟨hNpos.ne'⟩
  obtain ⟨τlast, hτlast, hLast⟩ := hLast N hNmin hNodd
  obtain ⟨τfirst, hτfirst, _⟩ := hFirst N hNmin hNodd
  refine ⟨N, hNodd, hNrank, hNε, min τlast τfirst, lt_min hτlast hτfirst, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hOrder d C p hd hC hp γ ce Ce hγ hce hCe
  obtain ⟨B, hB, Llast, hLast⟩ := hLast τe hτe (hτe₀.trans (min_le_left _ _))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hOrder γ ce Ce hγ hce hCe
  have hd' := hDpos N ce hNmin hNodd hce
  -- One log window supplies the damping at both the requested and the descent exponent.
  let q := max p (D N ce)
  have hq : 0 < q := hp.trans_le (le_max_left _ _)
  obtain ⟨_, _, _, _, _, _, _, _, Lwin, hwin⟩ := h_stopped_scale_window (4 * q) 1
    (by positivity) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  have hrange : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧ Llast ≤ L ∧ Lwin ≤ L ∧
      Real.exp (-(entryS0 L) / 8) ≤ (c₀ * entryJ L) ^ C ∧
      Real.exp (-(entryS0 L) / 8) ≤ (c₀ * entryJ L) ^ B ∧
      (C + C ^ 2) * (c₀⁻¹ * entryJ L) ^ d ≤ ε / 2 ∧
      (B ^ 2 + B ^ 2) * (c₀⁻¹ * entryJ L) ^ D N ce ≤ ε / 2 ∧
      c₀⁻¹ * entryJ L ≤ 1 := by
    have hsmall : ∀ᶠ L : ℕ in atTop, c₀⁻¹ * entryJ L ≤ 1 := by
      have h := Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹
      rw [mul_zero] at h
      exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hL => hL.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop Llast,
      eventually_ge_atTop Lwin, aux36_eventually_entry_damping hc₀ hC, aux36_eventually_entry_damping hc₀ hB,
      aux36_eventually_entry_power_small hd hε, aux36_eventually_entry_power_small hd' hε, hsmall] with
      L hL hLl hLw hEC hEB hPC hPB hsmall
    exact ⟨hL, hLl, hLw, hEC, hEB, hPC, hPB, hsmall⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hrange
  refine ⟨L₀, ?_⟩
  intro L hL T hStanding hRank βs hβs hs β hβ ht hT
  obtain ⟨hL1, hLl, hLw, hEC, hEB, hPC, hPB, hsmall⟩ := hL₀ L hL
  have hHistory : EntryHistory L δ M c₀ K K' T := hStanding.1
  obtain ⟨hβhalf, hupper⟩ := Auxiliary269.lambda_le_of_stopped hL1 hHistory hβ ht hT
  have hx : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith only [hβhalf]) (by simpa using hβ)
  have hx1 := hupper.trans hsmall
  have hs₀ : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hsle : flowTime L βs ≤ entryS0 L := by rw [hs]; linarith only [hs₀]
  have hylower := (hHistory.2 βs hβs hs.ge hsle).2.1
  have hj := mul_pos hc₀ (entryJ_pos hL1)
  have hy := hj.trans_le hylower
  obtain ⟨_, _, _, _, βw, _, hw, hwt⟩ := (hwin L hLw T hHistory).2.1 β hβ ht hT
  rw [hwt, ← hs] at hw
  have hlog : 4 * q * Real.log (1 / flowLambda L β) ≤ flowTime L β - flowTime L βs := by
    linarith only [hw]
  have hgap : entryS0 L / 2 ≤ flowTime L β - flowTime L βs := by
    rw [hs]
    linarith only [ht]
  have hdampC := aux36_damped_le_power hx hy hgap hlog
    (hEC.trans (Real.rpow_le_rpow hj.le hylower hC.le))
  have hdampB := aux36_damped_le_power hx hy hgap hlog
    (hEB.trans (Real.rpow_le_rpow hj.le hylower hB.le))
  have hpowC : (C + C ^ 2) * flowLambda L β ^ d ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hupper hd.le) (by positivity)).trans hPC
  refine ⟨hdampC.trans (Real.rpow_le_rpow_of_exponent_ge hx hx1 (le_max_left _ _)), hpowC, ?_⟩
  dsimp only
  intro n hnz hn i
  have hnN : n ≤ N := hn.trans ((Nat.le_succ n₀).trans ((le_max_right _ _).trans hNrank))
  obtain ⟨_, _, _, hsum⟩ := hLast L hLl T hStanding hRank βs hβs hs β hβ ht hT n hnN
  have hDamp := hdampB.trans (Real.rpow_le_rpow_of_exponent_ge hx hx1 (le_max_right _ _))
  have herror :
      B * (B * flowLambda L β ^ D N ce +
        B * Real.exp (-(flowTime L β - flowTime L βs) / 2) * flowLambda L βs ^ (-B)) ≤ ε / 2 :=
    calc
      _ = B ^ 2 * flowLambda L β ^ D N ce +
          B ^ 2 * (Real.exp (-(flowTime L β - flowTime L βs) / 2) * flowLambda L βs ^ (-B)) := by ring
      _ ≤ (B ^ 2 + B ^ 2) * flowLambda L β ^ D N ce := by
        rw [add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hDamp (sq_nonneg B)) _
      _ ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hupper hd'.le) (by positivity)).trans hPB
  have hboundary : CMlast / (N : ℝ) ≤ ε / 2 :=
    (div_le_div_of_nonneg_right (le_max_left CMlast CMfirst) (by positivity)).trans hNε
  exact (hsum i).trans (by linarith only [hboundary, herror])

end Z6
