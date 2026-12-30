module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import Z6.Proofs.TripleContactPairMoments

/-! # Uniform and curvature bounds for the labelled clock remainder -/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in
theorem labelled_clock_remainder_bounds_of_inputs
    (h_labelled_clock_remainder_uniform_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ‖f k‖ ≤ C * lam ^ c * unit))
    (h_labelled_clock_remainder_even_partial_bound :
      ∀
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ j : ℕ, 1 ≤ j → ∀ M_B : ℝ, ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) f k ∧
            ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
              (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
              C * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit)
    (h_labelled_clock_remainder_laplacian_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          ContDiffAt ℝ 2 f 0 ∧
          ‖Laplacian.laplacian f 0‖ ≤ C * lam ^ (c / 2) * unit * ξ ^ 2)
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (J : ℕ), ∃ C > (0 : ℝ), ∃ Cder : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J → 0 < Cder j) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ‖f k‖ ≤ C * lam ^ c * unit) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
              ContDiffAt ℝ (2 * j : ℕ) f k ∧
              ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
                (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
                Cder j * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit) ∧
          ContDiffAt ℝ 2 f 0 ∧
          ‖Laplacian.laplacian f 0‖ ≤ C * lam ^ (c / 2) * unit * ξ ^ 2 := by
  classical
  intro M_B
  obtain ⟨cUniform, hcUniform, τUniform, hτUniform, uniformForTolerance⟩ :=
    h_labelled_clock_remainder_uniform_bound Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨cLaplacian, hcLaplacian, τLaplacian, hτLaplacian, laplacianForTolerance⟩ :=
    h_labelled_clock_remainder_laplacian_bound Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min cUniform cLaplacian, lt_min hcUniform hcLaplacian, ?_⟩
  refine ⟨min τUniform τLaplacian, lt_min hτUniform hτLaplacian, ?_⟩
  intro τe hτe hτeLe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst J
  obtain ⟨CUniform, hCUniform, LUniform, hLUniform, uniformForRange⟩ :=
    uniformForTolerance τe hτe (hτeLe.trans (min_le_left _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨CLaplacian, hCLaplacian, LLaplacian, _, laplacianForRange⟩ :=
    laplacianForTolerance τe hτe (hτeLe.trans (min_le_right _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  let orders := Finset.Icc 1 J
  have orderEstimate (j : orders) :=
    h_labelled_clock_remainder_even_partial_bound δ c₀ K K' hδ hc₀ hc₀₁ j
      (Finset.mem_Icc.mp j.property).1 M_B
  choose D hD N _hN hEstimate using orderEstimate
  let Cder (j : ℕ) := if hj : j ∈ orders then D ⟨j, hj⟩ else 1
  let Lbase := max (max LUniform LLaplacian) ⌈c₀⁻¹⌉₊
  have hL₀ : 1 ≤ Lbase :=
    hLUniform.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨max CUniform CLaplacian, hCUniform.trans_le (le_max_left _ _), Cder, ?_,
    max Lbase (Finset.univ.sup N), hL₀.trans (le_max_left _ _), ?_⟩
  · intro j hj hJ
    have hm : j ∈ orders := Finset.mem_Icc.mpr ⟨hj, hJ⟩
    change 0 < (if hm : j ∈ orders then D ⟨j, hm⟩ else 1)
    rw [dite_eq_left hm]
    exact hD ⟨j, hm⟩
  intro L hL T hStanding hStopped hVariance β hβ hs hT
  have hLbase : Lbase ≤ L := (le_max_left _ _).trans hL
  have hLUniform' : LUniform ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLbase)
  have hLLaplacian' : LLaplacian ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLbase)
  have ⟨_, hLambdaLe⟩ := Auxiliary242.lambda_le_one (hL₀.trans hLbase)
    ((le_max_right _ _).trans hLbase) hStanding.1 hβ hs hT
  dsimp only
  intro z hz
  obtain ⟨hξ, hUnit, hLambda, hClock, hFrequency, hUniform⟩ :=
    uniformForRange L hLUniform' T hStanding hStopped hVariance β hβ hs hT z hz
  obtain ⟨_, _, _, _, _, hSmooth, hLaplacian⟩ :=
    laplacianForRange L hLLaplacian' T hStanding hStopped hVariance β hβ hs hT z hz
  refine ⟨hξ, hUnit, hLambda, hClock, hFrequency, ?_, ?_, hSmooth, ?_⟩
  · intro k hk
    refine (hUniform k hk).trans (mul_le_mul_of_nonneg_right ?_ hUnit.le)
    refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg hLambda.le _)
      (hCUniform.le.trans (le_max_left _ _))
    exact Real.rpow_le_rpow_of_exponent_ge hLambda hLambdaLe (min_le_left _ _)
  · intro j hj hJ k hk
    have hm : j ∈ orders := Finset.mem_Icc.mpr ⟨hj, hJ⟩
    let i : orders := ⟨j, hm⟩
    have hi : N i ≤ L :=
      (Finset.le_sup (f := N) (Finset.mem_univ i)).trans ((le_max_right _ _).trans hL)
    have H := (hEstimate i L hi T hStanding.1 hStopped β hβ hs hT z hz).2.2.2.2.2
    simpa only [Cder, dite_eq_left hm] using H k hk
  · exact hLaplacian.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_ge hLambda hLambdaLe
            (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
          (Real.rpow_nonneg hLambda.le _) (hCLaplacian.le.trans (le_max_right _ _)))
        hUnit.le) (sq_nonneg _))

end Z6
