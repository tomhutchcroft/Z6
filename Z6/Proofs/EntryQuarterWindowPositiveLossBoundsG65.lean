module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8

/-!
# Quarter-window positive loss bounds

Conditional on the coarse-history calibration input: the calibration on the final window gives
`lossP / U` and `lossQ / U` within tolerance of one, where `U = G^2 chi^3 lambda`.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

theorem entry_quarter_window_positive_loss_bounds_of_inputs_g65
    (h_entry_apply_coarse_history_calibration :
      ∃ Cboundary > (0 : ℝ),
      ∀ (n₀ rankMax : ℕ) (ε ν : ℝ), 1 ≤ n₀ → 0 < ε → 0 < ν →
      ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧ Cboundary / N ≤ ε / 3 ∧
      ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ c > (0 : ℝ), ∀ order : ℕ, 1 ≤ order →
      ∃ K₁ K C : ℝ, 0 < K₁ ∧ K₁ ≤ K ∧ 0 < C ∧
      ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let j := entryJ L
        let H := Real.log (1 / j)
        let a := entryS0 L / 16
        let aStar := a + K₁ * H
        let finalStart := a + K * H
        let ranks := max rankMax (N + 3)
        0 < j ∧ j < j₀ ∧ 1 + entryS0 L ≤ j⁻¹ ∧ finalStart ≤ entryS0 L / 8 ∧
        EntryFixedRank Cboundary ranks ν γ c order C L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          aStar ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          F20b.EarlyTopRank ranks γ c C L β ∧ F20b.EarlyCycleSystem ranks ν c order C L β ∧
          F20b.EarlyLossSystem Cboundary ranks ν c order C L β ∧
          ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
            let Θ := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
            |normalizedPathDeficit L β n - cycleConst (n + 1)| +
            |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
            |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
            |spatialPathDeficitCoeff L β n -
              (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤
              Cboundary / N + Θ) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        finalStart ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ n₀ + 2 →
          (∀ i : Fin q, i ≠ 0 →
            cycleSum L β q (markVector [0, i]) < ⊤ ∧
            |normalizedCycleSum L β q (markVector [0, i]) - cycleConst q| ≤ ε ∧
            |spatialCycleCoeff L β q i - spatialCycleConst q i.val| ≤ ε) ∧
          (∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
            let target := if Function.Injective m then threeMarkConstDistinct q else threeMarkConstDoubled q
            cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β q (markVector (List.ofFn m)) - target| ≤ ε) ∧
          (2700 ≤ q → Even q →
            cycleSum L β q (markVector [0, 0]) < ⊤ ∧
            |normalizedCycleSum L β q (markVector [0, 0]) - (cycleConst (q - 1) + 2 * cycleConst q)| ≤ ε ∧
            ∀ i : Fin q, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
              let f (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (q - i.val + 1) *
                profilePsi (p + w) ^ (i.val + 1)
              Integrable f omegaMeasure ∧
              ‖phasedCycleSum L β q i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β q : ℂ) -
                (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          |normalizedPathDeficit L β n - cycleConst (n + 1)| +
          |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
          |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
          |spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
        let U := cycleUnitU L β 2
        let ζ := zetaReal L β
        0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
        |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
          |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
          |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
          |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ ε ∧
        |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ ε
    ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → EntryPositiveLosses L := by
  obtain ⟨Cb, -, h⟩ := h_entry_apply_coarse_history_calibration
  obtain ⟨N, -, -, -, γ₀, hγ₀, hcal⟩ := h 1 0 1 1 le_rfl one_pos one_pos
  obtain ⟨c, -, hc⟩ := hcal γ₀ hγ₀ le_rfl
  obtain ⟨K₁, K, C, -, -, -, j₀, -, L₀, hL₀, hL⟩ := hc 1 le_rfl
  refine ⟨L₀, hL₀, fun L hL' β hβ h1 h2 => ?_⟩
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have h3 := (hL L hL').2.2.2.2.2.2 β hβ
    (le_trans (hL L hL').2.2.2.1 (by linarith)) h2
  obtain ⟨hU, -, hPfin, -, -, -, hE, -⟩ := h3.2.2
  have hUe : cycleUnitU L β 2 =
      (flowG L β ^ 2 * chiReal L β ^ 3) * flowLambda L β := by
    unfold cycleUnitU; ring
  have hχ : 0 ≤ chiReal L (β : ℝ) := by unfold chiReal; exact ENNReal.toReal_nonneg
  have hN0 : 0 ≤ flowG L β ^ 2 * chiReal L β ^ 3 := by positivity
  have hNpos : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hUe; linarith
    · exact h0
  have hlam : 0 < flowLambda L β := by
    by_contra hneg
    rw [not_lt] at hneg
    have : (flowG L β ^ 2 * chiReal L β ^ 3) * flowLambda L β ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN0 hneg
    linarith
  have hP : |(lossP L β).toReal / cycleUnitU L β 2 - 1| ≤ 1 := by
    linarith [abs_nonneg (lossQ L β / cycleUnitU L β 2 - 1),
      abs_nonneg ((lossP2 L β).toReal / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2),
      abs_nonneg (normalizedMarkedPathDeficit L β 1 0 - 1 / 4),
      abs_nonneg (normalizedSecondMomentPathDeficit L β 1 - 3 / 2)]
  have hQ : |lossQ L β / cycleUnitU L β 2 - 1| ≤ 1 := by
    linarith [abs_nonneg ((lossP L β).toReal / cycleUnitU L β 2 - 1),
      abs_nonneg ((lossP2 L β).toReal / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2),
      abs_nonneg (normalizedMarkedPathDeficit L β 1 0 - 1 / 4),
      abs_nonneg (normalizedSecondMomentPathDeficit L β 1 - 3 / 2)]
  have hP2 : (lossP L β).toReal ≤ 2 * cycleUnitU L β 2 := by
    have := (abs_le.mp hP).2
    rw [sub_le_iff_le_add, div_le_iff₀ hU] at this
    linarith
  have hQ2 : lossQ L β ≤ 2 * cycleUnitU L β 2 := by
    have := (abs_le.mp hQ).2
    rw [sub_le_iff_le_add, div_le_iff₀ hU] at this
    linarith
  show lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal (6 * flowLambda L β) ∧
    lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ 3 * flowLambda L β
  constructor
  · apply ENNReal.div_le_of_le_mul
    rw [← ENNReal.ofReal_mul (by linarith)]
    rw [← ENNReal.ofReal_toReal hPfin.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [hUe] at hP2
    nlinarith
  · rw [div_le_iff₀ hNpos]
    rw [hUe] at hQ2
    nlinarith

end Z6
