module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Phased cycle generator remainder

Combine the phased merger estimate, the directional moments and the spatial curvature equation.
The interpolation order is independent of the requested moment order. Both error estimates use the
smaller of the two exponents, since the coupling is at most one for sufficiently large ranges. The
contraction tolerance is the smaller of the two tolerances supplied by the merger and the
curvature inputs.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped ENNReal NNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2133

theorem interpolation_order {d : ℝ} (hd : 0 < d) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * d * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ) ≥ d := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * d + 2) / d)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m, Nat.succ_le_of_lt (by exact_mod_cast hm0), ?_⟩
  rw [div_lt_iff₀ hd] at hm
  field_simp
  linarith

theorem adjust_error {x A B lam a b : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ 1) (hAB : A ≤ B) (hB : 0 ≤ B) (hab : b ≤ a)
    (hx : x ≤ A * lam ^ a) : x ≤ B * lam ^ b :=
  hx.trans (mul_le_mul hAB (Real.rpow_le_rpow_of_exponent_ge hlam hle hab)
    (by positivity) hB)

end Auxiliary2133

set_option linter.unusedVariables false in
/-- The three inputs combined into the phased cycle generator remainder. -/
theorem phased_cycle_generator_remainder_of_inputs
    (h_phased_cycle_merger_equation_and_error : ∀ (R : ℕ),
    ∃ c > (0 : ℝ), c ≤ ((1 / 250 : ℝ) / 8) / 16 ∧
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      (∀ w : Space, ‖w‖ * ξ ≤ 1 →
        0 < phi L β (θ w) ∧
        ∀ v : Space, (v = w ∨ v = -w) →
        ∀ A S : Finset Site, Disjoint A S → A.Nonempty →
          let unit := G * χ * A.card
          let delTerm := fun x : Site =>
            (attachWeight L A x : ℂ) * phasedDeletionIncrement L β A S x v
          let loss := (∑' x, delTerm x) / (unit : ℂ)
          let terms (ω : Bond → Bool) := fun H : clustersOff (S ∪ A) ω =>
            ((mergeRate L A H).toReal : ℂ) * finLift (fourierVolume v) H
          0 < unit ∧ Summable delTerm ∧ ‖loss‖ ≤ contactLoss L β 1 A S ∧
          (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' H, terms ω H) μ ∧
          (∫ ω, ∑' H, terms ω H ∂μ) =
            (G * χ : ℝ) * (rs w * fourierVolume v A +
              (A.card : ℂ) * (markResidual L β (θ v) A - loss))) ∧
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        cycleSum L β r (markVector [0, i]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.succ]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.castSucc]) < ⊤ ∧
        ∀ w : Space, ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c))
    (h_phased_cycle_high_derivative_moment_bounds : ∀ (R j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          DifferentiableWithinAt ℝ (fun b => phase b r i w) (Ici 0) (β : ℝ) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_spatial_cycle_normalized_curvature_equation : ∀ (R : ℕ),
    ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ, 1 ≤ j →
    2 * c * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) ≥ c →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        (∀ e : Fin 6,
          ‖iteratedDeriv 2 (fun u : ℝ =>
            err r i ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) /
              ((G * χ * cycleUnitU L β r : ℝ) : ℂ)) 0‖ ≤ C * lam ^ c) ∧
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ c)
    (R : ℕ) :
    ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ,
    ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ c ∧
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ) := by
  obtain ⟨c, hc, _, merger⟩ := h_phased_cycle_merger_equation_and_error R
  obtain ⟨d, hd, curvature⟩ := h_spatial_cycle_normalized_curvature_equation R
  obtain ⟨m, hm, hinterp⟩ := Auxiliary2133.interpolation_order hd
  refine ⟨min c d, lt_min hc hd, ?_⟩
  intro δ M c₀ K K' hc₀ hc₀1 hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₁, hτ₁, hmer⟩ := merger δ c₀ K K' hc₀ hc₀1 hδ
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  obtain ⟨τ₂, hτ₂, hcur⟩ := curvature δ M c₀ K K' hc₀ hc₀1 hδ
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τ hτ hτle Klook profileOrder h r₀ N Re ae rad thr cut CI Cweak Cop Cprofile Cmark
    Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv j
  obtain ⟨C, hC, LC, hLC, mer⟩ := hmer τ hτ (hτle.trans (min_le_left _ _)) Klook profileOrder h
    r₀ N Re ae rad thr cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow
    Csplit Cenv
  obtain ⟨D, hD, LD, curv⟩ := hcur τ hτ (hτle.trans (min_le_right _ _)) Klook profileOrder h
    r₀ N Re ae rad thr cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow
    Csplit Cenv m hm hinterp
  obtain ⟨Cj, hCj, Lj, moments⟩ :=
    h_phased_cycle_high_derivative_moment_bounds R j δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L₁, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  refine ⟨max C D, Cj, hC.trans_le (le_max_left _ _), hCj, max (max LC LD) (max Lj L₁), ?_⟩
  intro L hL T H β hβ hs ht
  simp only [max_le_iff] at hL
  have hL1 := hLC.trans hL.1.1
  obtain ⟨hb, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ hs ht
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hpos := flowLambda_pos hL1 (show 0 < (β : ℝ) by linarith only [hb]) hβ'
  have hG := flowG_nonneg hβ'
  have hχ := chiReal_pos hβ'
  have hle := hlam.trans (hsmall L hL.2.2 hL1)
  intro lam G χ ξ θ c₂ s₂ phase rs main err spatialErr derivative r inst hr hrR i hi
  have hU : 0 ≤ cycleUnitU L β r := by
    unfold cycleUnitU
    positivity
  have hcurv := curv L hL.1.2 T H β hβ hs ht r hr hrR i hi
  have hmerger := (mer L hL.1.1 T H β hβ hs ht).2 r hr hrR i hi
  have hmom := moments L hL.2.1 T H.1 β hβ hs ht r hr hrR i hi
  have hmax : 0 ≤ max C D := hD.le.trans (le_max_right _ _)
  refine ⟨hcurv.2.1, Auxiliary2133.adjust_error hpos hle (le_max_right _ _) hmax
    (min_le_right _ _) hcurv.2.2, ?_⟩
  intro w hw
  obtain ⟨hder, herr⟩ := hmerger.2.2.2 w hw
  refine ⟨hder, ?_, (hmom w hw).2⟩
  apply Auxiliary2133.adjust_error hpos hle _ _ (mul_le_mul_of_nonneg_left (min_le_left c d)
    (by norm_num : (0 : ℝ) ≤ 2)) herr
  · gcongr
    exact le_max_left _ _
  · positivity

end Z6
