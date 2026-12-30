module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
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
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux2
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux9

/-!
# Filtered finite coefficients: reduction to the closure identification

This file proves `clock_filtered_finite_coefficient_comparison_of_inputs`. The transfer is applied
to every cycle separately, so the family size is only bounded before `L`. The integrability conjunct
is `closure_integrable_test_of_le`.
-/

public section

open Classical
open Classical Filter MeasureTheory UnitAddTorus Set
open Filter MeasureTheory UnitAddTorus
open Filter MeasureTheory UnitAddTorus Asymptotics
open MeasureTheory
open MeasureTheory ProbabilityTheory UnitAddTorus
open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped NNReal ENNReal BigOperators Pointwise
open scoped NNReal ENNReal Topology Classical
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2574
/-- Each mark weight is continuous in the radius. -/
theorem continuous_clockMarkWeight (a : Fin 3) : Continuous (clockMarkWeight a) := by
  have h : clockMarkWeight a = fun r => ![(1 : ℝ), r, r + 2 * r ^ 2] a := rfl
  rw [h]
  fin_cases a <;> simp <;> fun_prop

/-- On the unit interval a product of mark weights is at most three per position. -/
theorem abs_prod_clockMarkWeight_le {n : ℕ} (a : Fin n → Fin 3) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : |∏ l, clockMarkWeight (a l) r| ≤ (3 : ℝ) ^ n := by
  have h1 : ∀ b : Fin 3, |clockMarkWeight b r| ≤ 3 := by
    intro b
    obtain ⟨h0, h1⟩ := hr
    fin_cases b <;> simp [clockMarkWeight, abs_le] <;> constructor <;> nlinarith
  rw [Finset.abs_prod]
  calc ∏ l, |clockMarkWeight (a l) r| ≤ ∏ _l : Fin n, (3 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => h1 (a l)
    _ = 3 ^ n := by simp

/-! ### Reduction of the comparison to the closure identification -/

/-- Reduction of the comparison to one bridge hypothesis: for every coefficient pair, a finite family
of terminal decorated cycles (size bounded by `T₀`, fixed before `L`) satisfying the side
conditions of the terminal transfer, such that (a) near one quarter the closure coefficient is a
polynomial of degree at most `3q+5` plus the real part of the combination of the genuine cycle
terms, and (b) at every continuum point the closing weight times the resolvent coefficient is, on
`(3/16, 5/16)`, a polynomial of degree at most `3q+5` plus the real part of the same combination
of cycle densities. The transfer is applied to every cycle separately; the integrability conjunct
is `closure_integrable_test_of_le`; the filter is moved through the continuum integral by
`model_filter_swap`. -/
theorem comparison_of_bridge
    (h_clock_terminal_coefficient_cycle_transfer : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (q : ℕ)
      (_hq : IsClockCutOrder q) (Ce : ℝ) (B : ℝ) (_hB : 0 ≤ B)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      (∀ (first cuts : ℕ), q ≤ cuts → cuts ≤ q + 1 →
        ∃ p : ℕ, (p = first + 3 ∨ p = first + 4) ∧ Odd p ∧
          first + 3 ≤ p ∧ p + 3 ≤ first + cuts) ∧
      (∀ (p p' last first' : ℕ), p + 3 ≤ last → last ≤ first' → first' + 3 ≤ p' →
        p + 6 ≤ p') ∧
      ∀ profileOrder : ℕ, 1 ≤ profileOrder →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ t : ℕ, t ≤ 8 * (q + 2) ^ 3 →
          ∀ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) →
          let g (j : Fin t) := ContactGraph.cycle (k j)
          ∀ (root : (j : Fin t) → Fin (g j).n), (∀ j, (root j).val = 0) →
          ∀ (a : (j : Fin t) → Fin (g j).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
            (∀ j, a j (root j) = 2) → (∀ j, (∑ l, a j l) ≤ 4) →
          ∀ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (g j).n),
            (∀ j, 1 ≤ d j ∧ d j ≤ 3) →
            (∀ j i, (g j).odd (pos j i) = true ∧ a j (pos j i) = 0) →
            (∀ j i e l, (g j).ends e = (pos j i, l) ∨ (g j).ends e = (l, pos j i) → a j l = 0) →
            (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) →
          let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
          ∀ P : Fin t → Polynomial ℂ, (∀ j z, z ∈ D → ‖(P j).eval z‖ ≤ B) →
          let n := clockScale L β
          let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
              (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
            pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
          let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
              (ℓ : Fin (g j).m → Site × Site) :=
            ∏ i, clockTest n z (N j η ℓ i)
          let closedMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
            exposureSum L β (g j) (root j)
              (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
              (fun cfg _ _ => cfg none) (a j) test
          let openMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
            open Classical in
            let interior := {e : Fin (g j).m // 0 < e.val ∧ e.val + 1 < (g j).m}
            ∫⁻ cfg, ∑' A : Fin (g j).n → Finset Site,
              if (0 : Site) ∈ A (root j) ∧ Function.Injective A then
                ∑' ℓ : Fin (g j).m → Site × Site,
                  ∑' v : (i : Fin (g j).n) → Fin (a j i) → Site,
                    ∑' R : interior ↪ Bond,
                      let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                      if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                          (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                            (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                          (∀ e, (ℓ e).1 ∈ A ((g j).ends e).1 ∧ (ℓ e).2 ∈ A ((g j).ends e).2) ∧
                          (∀ l s, v l s ∈ A l) then
                        (∏ e : Fin (g j).m, if 0 < e.val ∧ e.val + 1 < (g j).m then 1 else
                          ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                          test (fun _ => closed) A ℓ v / ((A (root j)).card : ℝ≥0∞)
                      else 0
              else 0 ∂percolationMeasure L β
          let genuine (j : Fin t) (z : ℂ) :=
            let part (p : ℂ → ℝ) :=
              exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
            Complex.mk (part Complex.re - part (fun u => -u.re))
              (part Complex.im - part (fun u => -u.im))
          let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
            ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
          let E (j : Fin t) (z : ℂ) := genuine j z - ∫ w, density j z w ∂omegaMeasure
          let error (z : ℂ) := ∑ j, (P j).eval z * E j z
          1 ≤ n ∧
          (∀ j, closedMass j (fun _ _ _ _ => 1) < ⊤) ∧
          (∀ j (z : ℝ), z ∈ Set.Icc 0 (1 / 2) →
            let test : LabelledTest (g j) (a j) := fun η _ ℓ _ =>
              ENNReal.ofReal (F j (z : ℂ) η ℓ).re
            closedMass j test < ⊤ ∧ openMass j test < ⊤ ∧
            closedMass j test =
              ENNReal.ofReal (switchingFactor L β ^ (2 * k j - 2)) * openMass j test) ∧
          (∀ j z, z ∈ D → Integrable (density j z) omegaMeasure) ∧
          (∀ j, AnalyticOnNhd ℂ (E j) D ∧ (∀ z ∈ D, ‖E j z‖ ≤ C) ∧
            ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
              Integrable (density j (z : ℂ)) omegaMeasure ∧
              ‖E j (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
          AnalyticOnNhd ℂ error D ∧ (∀ z ∈ D, ‖error z‖ ≤ C) ∧
          (∀ z ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
          ∀ m ≥ 3 * q + 10,
            ‖clockFilter m error‖ ≤ C * 8 ^ m * flowLambda L β ^ (c / 2))
    (h_clock_finite_resolvent_geometric_model : ∀ (q : ℕ) (_hq : IsClockCutOrder q) (m : ℕ) (_hm : 3 * q + 10 ≤ m)
      (n : ℝ) (_hn : 1 ≤ n),
      (∀ (r : ℝ) (z : ℝ), 1 + z * r ≠ 0 →
        let A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r
        let u := -MvPowerSeries.C r * clockShiftSeries n z * A
        let R := (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)⁻¹
        (∀ (l i : ℕ), i ≤ 2 →
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i) (A ^ (l + 1)) =
            ∑ a ∈ (Finset.univ.filter fun a : Fin (l + 1) → Fin 3 => (∑ k, (a k).val) = i),
              ∏ k, clockMarkWeight (a k) r / ((a k).val.factorial : ℝ)) ∧
        (∀ l : ℕ,
          MvPowerSeries.truncTotal 3 (∑ k ∈ Finset.range l, u ^ k * A) +
            MvPowerSeries.truncTotal 3 (u ^ l * R) = clockFiniteResolvent n z r) ∧
        (∀ (z' : ℝ) (N : ℕ), clockTest n z N * Real.exp (z' * (N : ℝ) / n) =
          clockTest n (n * (1 - (1 - z / n) * Real.exp (z' / n))) N) ∧
        (∀ N : ℕ,
          let σ := MvPowerSeries.X (R := ℝ) (1 : Fin 2)
          MvPowerSeries.truncTotal 3
            ((MvPowerSeries.C (1 - z / n) *
                (1 + MvPowerSeries.C n⁻¹ * σ + MvPowerSeries.C (1 / (2 * n ^ 2)) * σ ^ 2)) ^ N) =
            MvPowerSeries.truncTotal 3
              ((1 - MvPowerSeries.C n⁻¹ * clockShiftSeries n z) ^ N))) ∧
      ∀ i j : ℕ, i + j ≤ 2 →
        let a := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
        let coefficient (r z : ℝ) := (clockFiniteResolvent n z r).coeff a
        (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coefficient r) (1 / 4)) ∧
        Integrable (fun w => let r := profilePsi w
          r ^ 2 * clockMarkWeight 2 r * clockFilter m (coefficient r)) omegaMeasure)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ)
    (h_bridge :
      ∃ B : ℝ, 0 ≤ B ∧ ∃ T₀ : ℕ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ profileOrder : ℕ, 1 ≤ profileOrder →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ m ≥ 3 * q + 10, 1 ≤ clockScale L β →
            let n := clockScale L β
            let pairs := ((Finset.range 3) ×ˢ (Finset.range 3)).filter fun ij => ij.1 + ij.2 ≤ 2
            let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
              clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
                ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
            let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
            let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
              (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
            ∀ ij ∈ pairs,
            ∃ t : ℕ, t ≤ T₀ ∧
            ∃ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) ∧
            ∃ root : (j : Fin t) → Fin (ContactGraph.cycle (k j)).n, (∀ j, (root j).val = 0) ∧
            ∃ (a : (j : Fin t) → Fin (ContactGraph.cycle (k j)).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
            (∀ j, a j (root j) = 2) ∧ (∀ j, (∑ l, a j l) ≤ 4) ∧
            ∃ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (ContactGraph.cycle (k j)).n),
            (∀ j, 1 ≤ d j ∧ d j ≤ 3) ∧
            (∀ j i, (ContactGraph.cycle (k j)).odd (pos j i) = true ∧ a j (pos j i) = 0) ∧
            (∀ j i e l, (ContactGraph.cycle (k j)).ends e = (pos j i, l) ∨
              (ContactGraph.cycle (k j)).ends e = (l, pos j i) → a j l = 0) ∧
            (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) ∧
            ∃ P : Fin t → Polynomial ℂ,
              (∀ j z, z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) → ‖(P j).eval z‖ ≤ B) ∧
            let g (j : Fin t) := ContactGraph.cycle (k j)
            let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
                (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
              pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
            let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
                (ℓ : Fin (g j).m → Site × Site) :=
              ∏ i, clockTest n z (N j η ℓ i)
            let genuine (j : Fin t) (z : ℂ) :=
              let part (p : ℂ → ℝ) :=
                exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
              Complex.mk (part Complex.re - part (fun u => -u.re))
                (part Complex.im - part (fun u => -u.im))
            let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
              let r := profilePsi w
              let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
              ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
            ∃ Q : Polynomial ℝ, Q.natDegree ≤ 3 * q + 5 ∧
              (data ij =ᶠ[𝓝 (1 / 4 : ℝ)] fun x : ℝ =>
                Q.eval x + (∑ j, (P j).eval (x : ℂ) * genuine j (x : ℂ)).re) ∧
              ∃ Qm : EuclideanSpace ℝ (Fin 6) → Polynomial ℝ,
                (∀ w, (Qm w).natDegree ≤ 3 * q + 5) ∧
                ∀ w, ∀ x ∈ Set.Ioo (3 / 16 : ℝ) (5 / 16),
                  profilePsi w ^ 2 * clockMarkWeight 2 (profilePsi w) * coeff ij (profilePsi w) x =
                    (Qm w).eval x + (∑ j, (P j).eval (x : ℂ) * density j (x : ℂ) w).re) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let n := clockScale L β
          let pairs := ((Finset.range 3) ×ˢ (Finset.range 3)).filter fun ij => ij.1 + ij.2 ≤ 2
          let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
            clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
              ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
          let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
          let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
            (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
          let model (ij : ℕ × ℕ) (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            r ^ 2 * clockMarkWeight 2 r * clockFilter m (coeff ij r)
          (∀ ij ∈ pairs,
            (∀ z ∈ Set.Icc (0 : ℝ) n, Integrable (fun p : Finset Site × ℕ =>
              test ij z (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β)) ∧
            ContDiffAt ℝ (m : ℕ) (data ij) (1 / 4) ∧
            (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coeff ij r) (1 / 4)) ∧
            Integrable (model ij) omegaMeasure) ∧
          (∑ ij ∈ pairs, |clockFilter m (data ij) - (∫ w, model ij w ∂omegaMeasure)|) ≤
            C * 8 ^ m * flowLambda L β ^ c := by

  obtain ⟨B, hB, T₀, τb, hτb, hbr⟩ := h_bridge
  obtain ⟨c, hc, τt, hτt, htr⟩ := h_clock_terminal_coefficient_cycle_transfer Cb CopAbs δ M_B c₀
    K K' hδ hc₀ hc₀₁ q hq Ce B hB rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c / 2, by positivity, min τb τt, lt_min hτb hτt, ?_⟩
  intro τe hτe hτe' Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨C, hC, L₁, hL₁⟩ := (htr τe hτe (hτe'.trans (min_le_right _ _)) Klook rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst).2.2 profileOrder hpo
  obtain ⟨L₂, hL₂⟩ := hbr τe hτe (hτe'.trans (min_le_left _ _)) Klook rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst profileOrder hpo
  refine ⟨9 * ((T₀ : ℝ) + 1) * C, by positivity, max L₁ L₂, ?_⟩
  intro L hL T hES hCS hSV hPL β hβ h1 h2 m hm n pairs test data coeff model
  have htrL := hL₁ L (le_of_max_le_left hL) T hES hCS hSV hPL β hβ h1 h2
  have hempty := htrL 0 (Nat.zero_le _) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)
  have hn1 : 1 ≤ n := hempty.1
  have hbrL := hL₂ L (le_of_max_le_right hL) T hES hCS hSV hPL β hβ h1 h2 m hm hn1
  set X := C * 8 ^ m * flowLambda L β ^ (c / 2) with hXdef
  have hX : 0 ≤ X := (norm_nonneg _).trans (hempty.2.2.2.2.2.2.2.2 m hm)
  have hone : 1 ≤ 8 * (q + 2) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmem : (1 / 4 : ℂ) ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) :=
    Metric.mem_closedBall_self (by norm_num)
  have key : ∀ ij ∈ pairs, ContDiffAt ℝ (m : ℕ) (data ij) (1 / 4) ∧
      |clockFilter m (data ij) - (∫ w, model ij w ∂omegaMeasure)| ≤ T₀ * X := by
    intro ij hij
    obtain ⟨t, ht, k, hk, root, hroot, a, ha, ha2, ha4, d, pos, hd, hodd, hends, hrot, P, hP,
      Q, hQ, hB1, Qm, hQm, hmodid⟩ := hbrL ij hij
    have hk2 : ∀ j, 2 ≤ k j := fun j => by
      have := (hk j).1
      have := hq.2.2
      omega
    have hsw := model_filter_swap k d hk2
      (fun j r => ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r)
      (fun j => continuous_finsetProd _ fun l _ => continuous_clockMarkWeight _)
      (M := ∑ j', (3 : ℝ) ^ (ContactGraph.cycle (k j')).n)
      (fun j r hr => (abs_prod_clockMarkWeight_le _ hr).trans
        (Finset.single_le_sum (f := fun j' => (3 : ℝ) ^ (ContactGraph.cycle (k j')).n)
          (fun _ _ => by positivity) (Finset.mem_univ j)))
      P hP m (fun w x => profilePsi w ^ 2 * clockMarkWeight 2 (profilePsi w) *
        coeff ij (profilePsi w) x) Qm (fun w => lt_of_le_of_lt (hQm w) (by omega)) hmodid
    have hmc := hsw.1
    have hB2 := (integral_congr_ae (μ := omegaMeasure) (f := fun w => model ij w)
      (g := fun w => clockFilter m (fun x => profilePsi w ^ 2 * clockMarkWeight 2 (profilePsi w) *
        coeff ij (profilePsi w) x)) (Filter.Eventually.of_forall fun w => by
          simp only [model, clockFilter, smul_eq_mul]
          rw [iteratedDeriv_const_mul_field]
          ring)).trans hsw.2
    have hT := fun j : Fin t => htrL 1 hone (fun _ => k j) (fun _ => hk j) (fun _ => root j)
      (fun _ => hroot j) (fun _ => a j) (fun _ l => ha j l) (fun _ => ha2 j) (fun _ => ha4 j)
      (fun _ => d j) (fun _ => pos j) (fun _ => hd j) (fun _ i => hodd j i)
      (fun _ i e l => hends j i e l) (fun _ i l => hrot j i l) (fun _ => P j)
      (fun _ z hz => hP j z hz)
    obtain ⟨hcd, hfilt⟩ := assemble_filter Finset.univ
      (fun j _ => (hT j).2.2.2.2.2.1 _ hmem) (fun j _ => (hT j).2.2.2.2.2.2.2.2 m hm) Q
      (lt_of_le_of_lt hQ (by omega)) hmc
      (hB1.mono fun x hx => by
        refine hx.trans ?_
        simp only [Finset.univ_unique, Finset.sum_singleton, mul_sub, Finset.sum_sub_distrib,
          Complex.sub_re]
        ring)
    refine ⟨hcd, ?_⟩
    rw [hB2]
    refine hfilt.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hX
  have hcard : pairs.card ≤ 9 := by decide
  have hmod := (h_clock_finite_resolvent_geometric_model q hq m hm n hn1).2
  refine ⟨fun ij hij => ⟨closure_integrable_test_of_le hβ hn1 ij, (key ij hij).1, ?_, ?_⟩, ?_⟩
  · have hij2 : ij.1 + ij.2 ≤ 2 := (Finset.mem_filter.mp hij).2
    exact (hmod ij.1 ij.2 hij2).1
  · have hij2 : ij.1 + ij.2 ≤ 2 := (Finset.mem_filter.mp hij).2
    exact (hmod ij.1 ij.2 hij2).2
  · calc (∑ ij ∈ pairs, |clockFilter m (data ij) - (∫ w, model ij w ∂omegaMeasure)|)
        ≤ ∑ _ij ∈ pairs, (T₀ : ℝ) * X :=
          Finset.sum_le_sum fun ij hij => (key ij hij).2
      _ = (pairs.card : ℝ) * ((T₀ : ℝ) * X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (((T₀ : ℝ) + 1) * X) := by
          gcongr
          · exact_mod_cast hcard
          · linarith
      _ = 9 * ((T₀ : ℝ) + 1) * C * 8 ^ m * flowLambda L β ^ (c / 2) := by
          rw [hXdef]; ring

end Auxiliary2574

theorem clock_filtered_finite_coefficient_comparison_of_inputs
    (h_clock_terminal_coefficient_cycle_transfer : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
        (hq : IsClockCutOrder q) (Ce : ℝ) (B : ℝ) (hB : 0 ≤ B)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ c > (0 : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        (∀ (first cuts : ℕ), q ≤ cuts → cuts ≤ q + 1 →
          ∃ p : ℕ, (p = first + 3 ∨ p = first + 4) ∧ Odd p ∧
            first + 3 ≤ p ∧ p + 3 ≤ first + cuts) ∧
        (∀ (p p' last first' : ℕ), p + 3 ≤ last → last ≤ first' → first' + 3 ≤ p' →
          p + 6 ≤ p') ∧
        ∀ profileOrder : ℕ, 1 ≤ profileOrder →
          ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          EntryStrictVariance Ce L →
          EntryPositiveLosses L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ t : ℕ, t ≤ 8 * (q + 2) ^ 3 →
            ∀ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) →
            let g (j : Fin t) := ContactGraph.cycle (k j)
            ∀ (root : (j : Fin t) → Fin (g j).n), (∀ j, (root j).val = 0) →
            ∀ (a : (j : Fin t) → Fin (g j).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
              (∀ j, a j (root j) = 2) → (∀ j, (∑ l, a j l) ≤ 4) →
            ∀ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (g j).n),
              (∀ j, 1 ≤ d j ∧ d j ≤ 3) →
              (∀ j i, (g j).odd (pos j i) = true ∧ a j (pos j i) = 0) →
              (∀ j i e l, (g j).ends e = (pos j i, l) ∨ (g j).ends e = (l, pos j i) → a j l = 0) →
              (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) →
            let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
            ∀ P : Fin t → Polynomial ℂ, (∀ j z, z ∈ D → ‖(P j).eval z‖ ≤ B) →
            let n := clockScale L β
            let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
                (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
              pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
            let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
                (ℓ : Fin (g j).m → Site × Site) :=
              ∏ i, clockTest n z (N j η ℓ i)
            let closedMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
              exposureSum L β (g j) (root j)
                (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
                (fun cfg _ _ => cfg none) (a j) test
            let openMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
              open Classical in
              let interior := {e : Fin (g j).m // 0 < e.val ∧ e.val + 1 < (g j).m}
              ∫⁻ cfg, ∑' A : Fin (g j).n → Finset Site,
                if (0 : Site) ∈ A (root j) ∧ Function.Injective A then
                  ∑' ℓ : Fin (g j).m → Site × Site,
                    ∑' v : (i : Fin (g j).n) → Fin (a j i) → Site,
                      ∑' R : interior ↪ Bond,
                        let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                        if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                            (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                              (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                            (∀ e, (ℓ e).1 ∈ A ((g j).ends e).1 ∧ (ℓ e).2 ∈ A ((g j).ends e).2) ∧
                            (∀ l s, v l s ∈ A l) then
                          (∏ e : Fin (g j).m, if 0 < e.val ∧ e.val + 1 < (g j).m then 1 else
                            ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                            test (fun _ => closed) A ℓ v / ((A (root j)).card : ℝ≥0∞)
                        else 0
                else 0 ∂percolationMeasure L β
            let genuine (j : Fin t) (z : ℂ) :=
              let part (p : ℂ → ℝ) :=
                exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
              Complex.mk (part Complex.re - part (fun u => -u.re))
                (part Complex.im - part (fun u => -u.im))
            let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
              let r := profilePsi w
              let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
              ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
            let E (j : Fin t) (z : ℂ) := genuine j z - ∫ w, density j z w ∂omegaMeasure
            let error (z : ℂ) := ∑ j, (P j).eval z * E j z
            1 ≤ n ∧
            (∀ j, closedMass j (fun _ _ _ _ => 1) < ⊤) ∧
            (∀ j (z : ℝ), z ∈ Set.Icc 0 (1 / 2) →
              let test : LabelledTest (g j) (a j) := fun η _ ℓ _ =>
                ENNReal.ofReal (F j (z : ℂ) η ℓ).re
              closedMass j test < ⊤ ∧ openMass j test < ⊤ ∧
              closedMass j test =
                ENNReal.ofReal (switchingFactor L β ^ (2 * k j - 2)) * openMass j test) ∧
            (∀ j z, z ∈ D → Integrable (density j z) omegaMeasure) ∧
            (∀ j, AnalyticOnNhd ℂ (E j) D ∧ (∀ z ∈ D, ‖E j z‖ ≤ C) ∧
              ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
                Integrable (density j (z : ℂ)) omegaMeasure ∧
                ‖E j (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
            AnalyticOnNhd ℂ error D ∧ (∀ z ∈ D, ‖error z‖ ≤ C) ∧
            (∀ z ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
            ∀ m ≥ 3 * q + 10,
              ‖clockFilter m error‖ ≤ C * 8 ^ m * flowLambda L β ^ (c / 2))
    (h_clock_finite_resolvent_geometric_model : ∀ (q : ℕ) (hq : IsClockCutOrder q) (m : ℕ) (hm : 3 * q + 10 ≤ m)
        (n : ℝ) (hn : 1 ≤ n),
        (∀ (r : ℝ) (z : ℝ), 1 + z * r ≠ 0 →
          let A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r
          let u := -MvPowerSeries.C r * clockShiftSeries n z * A
          let R := (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)⁻¹
          (∀ (l i : ℕ), i ≤ 2 →
            MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i) (A ^ (l + 1)) =
              ∑ a ∈ (Finset.univ.filter fun a : Fin (l + 1) → Fin 3 => (∑ k, (a k).val) = i),
                ∏ k, clockMarkWeight (a k) r / ((a k).val.factorial : ℝ)) ∧
          (∀ l : ℕ,
            MvPowerSeries.truncTotal 3 (∑ k ∈ Finset.range l, u ^ k * A) +
              MvPowerSeries.truncTotal 3 (u ^ l * R) = clockFiniteResolvent n z r) ∧
          (∀ (z' : ℝ) (N : ℕ), clockTest n z N * Real.exp (z' * (N : ℝ) / n) =
            clockTest n (n * (1 - (1 - z / n) * Real.exp (z' / n))) N) ∧
          (∀ N : ℕ,
            let σ := MvPowerSeries.X (R := ℝ) (1 : Fin 2)
            MvPowerSeries.truncTotal 3
              ((MvPowerSeries.C (1 - z / n) *
                  (1 + MvPowerSeries.C n⁻¹ * σ + MvPowerSeries.C (1 / (2 * n ^ 2)) * σ ^ 2)) ^ N) =
              MvPowerSeries.truncTotal 3
                ((1 - MvPowerSeries.C n⁻¹ * clockShiftSeries n z) ^ N))) ∧
        ∀ i j : ℕ, i + j ≤ 2 →
          let a := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
          let coefficient (r z : ℝ) := (clockFiniteResolvent n z r).coeff a
          (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coefficient r) (1 / 4)) ∧
          Integrable (fun w => let r := profilePsi w
            r ^ 2 * clockMarkWeight 2 r * clockFilter m (coefficient r)) omegaMeasure)
    (h_clock_closure_cut_cycle_identification : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
        (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞),
        let n := clockScale L β
        let weight (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
                ∂percolationMeasure L β
        let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
          (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
            pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
        let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
          if p.val = 0 then 0 else
            ((Finset.range N).filter fun e =>
              e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
        let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
          ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let closure : ℝ≥0∞ :=
          ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
            ∑' N : ℕ, F18.seedClockMass L β F E b c N *
              (weight F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
              (ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹) *
                ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
                  Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site))))
        let g := ContactGraph.cycle k
        let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
          fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A
        let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
          (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
        let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
            ℕ :=
          if p.val = 0 then 0 else
            pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
        closure = ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
          ∑ π : Fin i → Fin (2 * k),
            if ∀ s, (π s).val ≠ 0 then
              exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun ω _ _ => ω none) (marks π)
                (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π)
            else 0)
    (h_clock_segment_cut_even_rank_decomposition : ∀ (q : ℕ) (hq : IsClockCutOrder q),
        ∃ Cq : ℕ, ∀ (n : ℝ), 1 ≤ n → ∀ (i j d k : ℕ), i + j ≤ 2 → d ≤ j →
          1 ≤ k → k ≤ i + d + 1 →
          ∃ terms : Finset ((Fin k → Fin (q + 2)) × Finset (Fin k)), terms.card ≤ Cq ∧
            (∀ a ∈ terms,
              let order := fun l => (a.1 l).val
              let rank := 2 + d + ∑ l, order l
              (∀ l ∉ a.2, order l ≤ q) ∧
              (a.2.Nonempty →
                (∀ l ∈ a.2, order l = q ∨ order l = q + 1) ∧
                (a.2.filter fun l => order l = q + 1).card ≤ 1 ∧
                Even rank ∧ q + 2 ≤ rank ∧ rank ≤ 3 * q + 6 ∧ rank + 2 ≤ clockMaxRank q) ∧
              (a.2 = ∅ → d + ∑ l, order l ≤ 3 * q + 5)) ∧
            ∀ (N gap gap' : Fin k → ℕ), (∀ l, gap l ≤ q) → (∀ l, gap' l ≤ q + 1) →
            (let coeff (l : Fin k) (o : ℕ) := (n ^ o)⁻¹ * (N l).choose o
             let remainder (l : Fin k) (o h : ℕ) (z : ℝ) :=
               (n ^ o)⁻¹ * ∑ E ∈ (Finset.range (N l)).powersetCard o,
                 clockTest n z (((Finset.range (N l)).filter fun e =>
                   e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)
             let poly (a : (Fin k → Fin (q + 2)) × Finset (Fin k)) (z : ℝ) :=
               (1 - z / n) ^ d * ∏ l, (-z) ^ (a.1 l).val
             (∀ z : ℝ,
               (1 - z / n) ^ d * ∏ l, clockTest n z (N l) =
                 ∑ a ∈ terms, poly a z * ∏ l,
                   if l ∈ a.2 then
                     remainder l (a.1 l).val (if (a.1 l).val = q then gap l else gap' l) z
                   else coeff l (a.1 l).val) ∧
             ∀ a ∈ terms, a.2 = ∅ → ∀ m ≥ 3 * q + 10, clockFilter m (poly a) = 0))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let n := clockScale L β
          let pairs := ((Finset.range 3) ×ˢ (Finset.range 3)).filter fun ij => ij.1 + ij.2 ≤ 2
          let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
            clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
              ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
          let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
          let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
            (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
          let model (ij : ℕ × ℕ) (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            r ^ 2 * clockMarkWeight 2 r * clockFilter m (coeff ij r)
          (∀ ij ∈ pairs,
            (∀ z ∈ Set.Icc (0 : ℝ) n, Integrable (fun p : Finset Site × ℕ =>
              test ij z (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β)) ∧
            ContDiffAt ℝ (m : ℕ) (data ij) (1 / 4) ∧
            (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coeff ij r) (1 / 4)) ∧
            Integrable (model ij) omegaMeasure) ∧
          (∑ ij ∈ pairs, |clockFilter m (data ij) - (∫ w, model ij w ∂omegaMeasure)|) ≤
            C * 8 ^ m * flowLambda L β ^ c := by
  obtain ⟨Cq, hC⟩ := h_clock_segment_cut_even_rank_decomposition q hq
  refine Auxiliary2574.comparison_of_bridge h_clock_terminal_coefficient_cycle_transfer
    h_clock_finite_resolvent_geometric_model Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
    rowLoss rowDecay rowWindow rowPower rowWidth ⟨4, by norm_num, 8 * Cq, 1, one_pos, ?_⟩
  intro τe _ _ Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder _
  refine ⟨1, fun L hL T _ _ _ _ β hβ _ _ m _ hn1 => ?_⟩
  exact Auxiliary2574.bridge_core h_clock_closure_cut_cycle_identification q hq Cq hC hL hβ hn1

end Z6
