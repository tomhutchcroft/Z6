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

/-!
# Joint Fourier envelopes

The two contraction envelopes give the general estimate with common constants. The three-fifths
threshold supplies its contraction premise throughout the capped lookback.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The radius in the convergence bound may be enlarged by a fixed scale-comparison factor. The
three-fifths case chooses a sufficiently small H2 tolerance for each envelope loss.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. In both conjuncts the bundle tolerance threshold τe₀ is chosen after the
envelope loss ε. In the first conjunct the contraction premise keeps its own tolerance τ ≤ τ₀,
separate from the bundle's τe. -/
theorem marked_and_two_point_fourier_envelopes_of_inputs_v2
    (h_two_point_fourier_envelope_of_contraction :
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ))
    (h_marked_fourier_envelope_of_contraction :
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      (markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε)))
    (h_mark_contraction_at_three_fifths :
    ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ R > (0 : ℝ), ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τ Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      R ≤ torusFreqNorm θ * corrLength L β → a * flowLambda L β ^ (3 / 5 : ℝ) ≤ phi L β θ →
          ‖markRayleigh L β θ‖ ≤ τ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ)) ∧
    (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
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
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))) := by
  refine (and_iff_left_of_imp ?_).mpr ?_
  · -- At three-fifths use the bundle tolerance for the contraction as well.
    obtain ⟨τc, hτc, hcon⟩ := h_mark_contraction_at_three_fifths Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    intro general ε hε
    obtain ⟨τ₀, hτ₀, τe₀, hτe₀, env⟩ := general ε hε
    refine ⟨min (min τ₀ τe₀) τc, lt_min (lt_min hτ₀ hτe₀) hτc, ?_⟩
    intro τe hτe hsmall Klook p h r n Re ae ρ b cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
    have hs1 : τe ≤ min τ₀ τe₀ := (le_min_iff.mp hsmall).1
    obtain ⟨R, hR, a, ha, L₁, contract⟩ :=
      hcon τe hτe (le_min_iff.mp hsmall).2 Klook p h r n
        Re ae ρ b cut CI Cweak Cop Cprofile Cmark Cform
        Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
    obtain ⟨C, hC, L₂, bound⟩ :=
      env τe hτe (le_min_iff.mp hs1).2 Klook p h r n
        Re ae ρ b cut CI Cweak Cop Cprofile Cmark Cform
        Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv (3 / 5) R a (by norm_num) hR ha
    refine ⟨C, hC, max L₁ L₂, ?_⟩
    intro L hL T standing
    apply bound L (max_le_iff.mp hL).2 T standing τe hτe (le_min_iff.mp hs1).1
    intro β hβ _ hT θ s hsβ hs _
    have hsc : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hsβ).trans_lt hβ
    have htime : flowTime L s ≤ flowTime L β := by
      apply Real.log_le_log
      · exact chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
      rw [chiReal_coe, chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (susceptibility_mono L hsβ)
    exact contract L (max_le_iff.mp hL).1 T standing s hsc hs (htime.trans hT) θ
  · -- Both inputs use just the entry history, independently of the bundle tolerance.
    intro ε hε
    obtain ⟨τφ, hτφ, point⟩ :=
      h_two_point_fourier_envelope_of_contraction δ M c₀ K K' hc₀ hc₀1 ε hε
    obtain ⟨τq, hτq, marked⟩ :=
      h_marked_fourier_envelope_of_contraction δ M c₀ K K' hc₀ hc₀1 ε hε
    refine ⟨min τφ τq, lt_min hτφ hτq, 1, zero_lt_one, ?_⟩
    intro τe _ _ Klook p h r n Re ae ρ b cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv κ R a hκ hR ha
    obtain ⟨Cφ, hCφ, Lφ, boundφ⟩ := point κ R a hκ hR ha
    obtain ⟨Cq, _, Lq, boundq⟩ := marked κ R a hκ hR ha
    refine ⟨max Cφ Cq, hCφ.trans_le (le_max_left _ _), max Lφ Lq, ?_⟩
    intro L hL T standing τ hτ hsmall contract β hβ hentry hT θ
    have hlam : 0 ≤ flowLambda L β := by
      unfold flowLambda continuumC4
      have := flowS_nonneg L β
      positivity
    have hx : 0 ≤ torusFreqNorm θ * corrLength L β :=
      mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L β)
    constructor
    · exact (boundq L (max_le_iff.mp hL).2 T standing.1 τ hτ (le_min_iff.mp hsmall).2
        contract β hβ hentry hT θ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact (boundφ L (max_le_iff.mp hL).1 T standing.1 τ hτ (le_min_iff.mp hsmall).1
        contract β hβ hentry hT θ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Z6
