module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
import Z6.Assembly.LongAlternatingRunRowBounds
import Z6.Proofs.AlternatingMiddlePathVertexEstimatesOfInputs

/-! # `alternating_middle_path_vertex_estimates` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

/-- The middle block resolves both contact ends. Its marked version sums over the uniform mark before
dividing by ζ. The middle block is summed over translations of the second endpoint shape. The
endpoint row is the L² size of the 48-fold block row.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem alternating_middle_path_vertex_estimates (k : ℕ) (hk : 1 ≤ k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let G := flowG L β
        let χ := chiReal L β
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let plain : ContactMultiplier := fun η A b c =>
          (((∑' u : A, if onPath η b c u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let marked : ContactMultiplier := fun η A b _ =>
          (((∑' v : A, ∑' u : A, if onPath η b v u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let vol : ContactMultiplier := fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)
        let translated := fun (f : ContactMultiplier) (A H : Finset (Fin 6 → ℤ))
            (z : Fin 6 → ℤ) => (markedContactKernel L β f A (z +ᵥ H)).re
        let gamma := fun f A H => ∑' z, translated f A H z
        let kernel := fun (A B : Finset (Fin 6 → ℤ)) =>
          gamma (fun _ _ _ _ => 1) A B /
            (G ^ 2 * χ * A.card * B.card)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let F := fun (A : Finset (Fin 6 → ℤ)) =>
          Real.sqrt (volumeBiasedReal L β fun D =>
            ‖(B^[47]) (finLift fun C => (kernel A C : ℂ)) D‖ ^ 2)
        let D := attachRate L β 1
        let D₂ := attachRate L β 2
        (∀ (A H : Finset (Fin 6 → ℤ)), A.Nonempty → H.Nonempty →
          Summable (translated plain A H) ∧ Summable (translated marked A H) ∧
          gamma plain A H ≤
            (G * χ) ^ 2 * A.card * H.card * D A * D H ∧
          gamma marked A H ≤
            (G * χ) ^ 2 * A.card * H.card * zetaReal L β * D A * D₂ H +
            χ * gamma vol A H) ∧
        (∀ insertMark : Bool,
          let multiplier := if insertMark then marked else plain
          let factor := if insertMark then zetaReal L β else 1
          volumeBiasedReal L β (finLift fun A =>
            volumeBiasedReal L β (finLift fun H =>
              F A * F H * gamma multiplier A H /
                (G ^ 2 * χ * A.card * H.card * factor))) ≤ C * χ) := by
  exact
    have h_long_alternating_run_row_bounds := @Z6.long_alternating_run_row_bounds
    @Z6.alternating_middle_path_vertex_estimates_of_inputs (@h_long_alternating_run_row_bounds) k hk
        Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
