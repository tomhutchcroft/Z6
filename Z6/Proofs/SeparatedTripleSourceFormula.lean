module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Evolution.MarkResidualAndKernelIdentities
public import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FourierMarkNorm

/-!
# Separated triple source formula

The source formula consists of the integrability of `q̂²`, the bound `I_J ≤ I` (as `‖Ĵ‖ ≤ 1`), and
a rearrangement of the real prefactor of `U`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem norm_interactionHat_le_one {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    ‖∑' z, (interaction L z : ℂ) * mFourier z θ‖ ≤ 1 := by
  have hs : HasSum (interaction L) 1 := by
    have := (Bridge.summable_interaction L).hasSum
    rwa [Auxiliary269.tsum_interaction_eq_one hL] at this
  refine tsum_of_norm_bounded hs fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L z)]
  exact mul_le_of_le_one_right (Bridge.interaction_nonneg L z) (Auxiliary23.norm_mFourier_apply_le θ z)

set_option linter.unusedVariables false in
theorem separated_triple_source_formula_of_inputs
    (h_separated_triple_contact_initial_value : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ A : Finset (Fin 6 → ℤ),
            let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
            cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
          h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_separated_triple_transport_parameters : ∀ (L : ℕ) (β b : ℝ≥0),
        let d := flowLambda L β
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let x := chiReal L β
        let y := x * d ^ (2 * (11/5000) : ℝ)
        chiReal L b ∈ Set.Icc y x →
        ∃ (mV mS : ℕ) (RV RS : ℝ), mV = ⌈n b / 100⌉₊ ∧
          mS = ⌈n b * d ^ (23/1000 : ℝ)⌉₊ ∧
          RV = zetaReal L b * d ^ (2/100000 : ℝ) ∧
          RS = zetaReal L b * d ^ (2*(23/1000) + 2/100000 : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
          (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
        let pairYZ (b : ℝ≥0) :=
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                  (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let U (b : ℝ≥0) := ENNReal.ofReal (24 * n b * M₀ /
          (continuumC4 * mS b * zetaReal L b) * (zetaReal L b / RS b) ^ 2 *
          flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b
        ∀ b : ℝ≥0, b ≤ β → y ≤ chiReal L b →
          Integrable (fun θ => (markedKernelHat L b θ).re ^ 2) (nuMeasure L b) ∧
          I_J b ≤ ENNReal.ofReal (markedSquareIntegral L b) ∧
          U b = ENNReal.ofReal (24 * n b * M₀ * (zetaReal L b / RS b) ^ 2 * flowLambda L b /
            (continuumC4 * mS b * zetaReal L b * flowG L b ^ 3)) * pairYZ b * I_J b := by
  intro d κ ι₀ κM x y M₀ n mS RS I_J pairYZ U b hb _
  have hb' : (b : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hb) hβ
  have hint : Integrable (fun θ => (markedKernelHat L b θ).re ^ 2) (nuMeasure L b) :=
    (Auxiliary75.marked_fourier hb' 0).2
  refine ⟨hint, ?_, ?_⟩
  · have h1 : ∀ θ : UnitAddTorus (Fin 6),
        (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
      intro θ
      have : ‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ ≤ 1 := by
        exact_mod_cast norm_interactionHat_le_one hL θ
      exact pow_le_one₀ (bot_le) (by exact_mod_cast this)
    calc I_J b ≤ ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b :=
          lintegral_mono fun θ => mul_le_of_le_one_left' (h1 θ)
      _ = ENNReal.ofReal (markedSquareIntegral L b) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => sq_nonneg _)).symm
  · show ENNReal.ofReal _ * _ * _ = ENNReal.ofReal _ * _ * _
    refine congrArg₂ _ (congrArg₂ _ (congrArg ENNReal.ofReal ?_) rfl) rfl
    ring

end Z6
