module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.EntryStanding
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.External.Russo

/-!
# Spatial cycle hierarchy on the entry history (conditional form)

The conditional theorem `spatial_cycle_hierarchy_on_entry_history_of_inputs_v2`. The entry cycle
system `F20b.EarlyCycleSystem` on the half-entry interval already carries the spatial equation
error, the rank-R curvature law, the crude bound and the scalar source bound; the proof converts
the powers of `j = entryJ L` into powers of `lam` using the two-sided comparison of the entry
history.
-/

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

@[expose] public section

namespace Z6

namespace SpatialCycleHierarchyOnEntryHistoryV2

private theorem entryJ_le_one {L : ℕ} (hL : 1 ≤ L) : entryJ L ≤ 1 := by
  unfold entryJ
  have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  exact inv_le_one_of_one_le₀ this

private theorem pow_pos_le {c₀ j lam x : ℝ} (hc₀ : 0 < c₀) (hj : 0 < j) (hl : c₀ * j ≤ lam)
    (hx : 0 ≤ x) : j ^ x ≤ (c₀⁻¹) ^ x * lam ^ x := by
  rw [← Real.mul_rpow (by positivity) (by nlinarith)]
  apply Real.rpow_le_rpow hj.le _ hx
  rw [inv_mul_eq_div, le_div_iff₀ hc₀]
  linarith

private theorem pow_neg_le {c₀ j lam ν : ℝ} (hc₀ : 0 < c₀) (hl : lam ≤ c₀⁻¹ * j)
    (hlam : 0 < lam) (hν : 0 < ν) : j ^ (-ν) ≤ c₀ ^ (-ν) * lam ^ (-ν) := by
  rw [← Real.mul_rpow hc₀.le hlam.le]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [inv_mul_eq_div, le_div_iff₀ hc₀] at hl
  linarith

private theorem le_const_mul {x a b y : ℝ} (h : x ≤ a * y) (hab : a ≤ b) (hy : 0 ≤ y) :
    x ≤ b * y := h.trans (mul_le_mul_of_nonneg_right hab hy)

private theorem combine {X Y Z j' Ce Km : ℝ} (t1 : X ≤ Ce * j')
    (t2 : Y * Z ≤ (Ce * j') * (Km + Ce)) :
    2 * X + 2 * (Y * Z) ≤ 2 * Ce * (1 + Km + Ce) * j' := by
  linarith

end SpatialCycleHierarchyOnEntryHistoryV2

theorem spatial_cycle_hierarchy_on_entry_history_of_inputs_v2
    (h_phased_cycle_generator_remainder : ∀ (R : ℕ),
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
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_genuine_cycle_top_rank_profile_curvature : ∀ (R : ℕ) (_ : NeZero R) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        (∀ p : EuclideanSpace ℝ (Fin 6),
          ‖fderiv ℝ profilePsi p‖ ^ 2 = profilePsi p ^ 3 * (1 - profilePsi p) / 3) ∧
        Integrable (fun p => profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2) omegaMeasure ∧
        (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) = spatialConst (R + 2) ∧
        ∀ i : Fin R, i ≠ 0 →
          -(Laplacian.laplacian (profile R i.val) 0) =
            2 * cycleConst R + ((i.val : ℝ) + 1) * ((R : ℝ) - i.val + 1) *
              (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) ∧
          -(Laplacian.laplacian (profile R i.val) 0) = spatialCycleConst R i.val ∧
          |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤ C * lam ^ c)
    (h_fixed_rank_spatial_cycle_crude_bound : ∀ (r : ℕ) (_ : NeZero r) (_hr : 2 ≤ r) (ν : ℝ) (_hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        ∀ i : Fin r, i ≠ 0 →
          let s := spatialCycleCoeff L β r i
          s ≤ C * lam ^ (-ν) ∧
          |θ r * s| + |uRate L β * s| ≤ C * lam ^ (1 / 2 : ℝ))
    (h_scalar_two_mark_cycle_descent : ∀ (R : ℕ) (_ : NeZero R) (_hR : 2700 ≤ R) (_hReven : Even R) (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (_hrR : r ≤ R)
    (ν P : ℝ) (_hν : 0 < ν) (_hP : 0 < P) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R ν ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
            (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
        let s := entryS0 L / 2
        let t := flowTime L β
        let h := t - s
        ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) ∧
        (∀ i : Fin r, i ≠ 0 → |c₂ β r i - cycleConst r| ≤ C * lam ^ (c ce)) ∧
        (∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = s →
          Real.exp (-h / 2) * flowLambda L βs ^ (-ν) ≤ C * lam ^ P) ∧
        ∀ b : ℝ → ℝ≥0,
          (∀ u ∈ Icc s t, (b u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b u) = u) →
        ∀ i : (l : ↥(Finset.Ico r R)) → Fin l.val,
          (∀ l, (i l).val ≠ 0) →
        let μ := Measure.pi (fun l : ↥(Finset.Ico r R) => ProbabilityTheory.expMeasure ((l.val : ℝ) - 1))
        let τ := fun (z : ↥(Finset.Ico r R) → ℝ) (l : ℕ) =>
          ∑ j : ↥(Finset.Ico r R), if j.val < l then z j else 0
        let Q := fun l => ∏ j ∈ Finset.Ico r l, ((j : ℝ) + 2) / ((j : ℝ) - 1)
        let source := fun (z : ↥(Finset.Ico r R) → ℝ) =>
          ∑ l : ↥(Finset.Ico r R),
            letI : NeZero l.val := ⟨by have := (Finset.mem_Ico.mp l.property).1; omega⟩
            if τ z l ≤ h then Q l *
              ∫ u in τ z l..min h (τ z (l + 1)), |e₂ (b (t - u)) l (i l)|
            else 0
        let initial := fun (z : ↥(Finset.Ico r R) → ℝ) =>
          ∑ l : ↥(Finset.Ico r R),
            letI : NeZero l.val := ⟨by have := (Finset.mem_Ico.mp l.property).1; omega⟩
            if τ z l ≤ h ∧ h < τ z (l + 1) then Q l * |c₂ (b s) l (i l) - cycleConst l| else 0
        Integrable source μ ∧ Integrable initial μ ∧
        (∫ z, source z ∂μ) ≤ C * lam ^ (c ce) ∧
        (∫ z, initial z ∂μ) ≤ C * Real.exp (-h / 2) * flowLambda L (b s) ^ (-ν))
    (h_scalar_cycle_hierarchy_on_entry_history : ∀ (R : ℕ) (_ : NeZero R) (_hR : 2700 ≤ R) (_hReven : Even R) (ν : ℝ) (_hν : 0 < ν) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R ν ce 1 Ce L βe) → entryS0 L ≤ T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β < entryS0 L →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
            (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
        let e₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          let a := markVector (List.ofFn m)
          let source := if Function.Injective m then 0 else
            normalizedCycleSum L b.toNNReal r (fun j => if 0 < a j then 1 else 0)
          let split := ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            c₃ b (r + 1) (fun v => if m v < j then (m v).castSucc
              else if j < m v then (m v).succ
              else if v ∈ S then j.succ else j.castSucc)
          timeDeriv L (fun b' => c₃ b' r m) b + (r : ℝ) * c₃ b r m - (split + source)
        (∀ i : Fin R, i ≠ 0 → |c₂ β R i - cycleConst R| ≤ C * lam ^ (c ce)) ∧
        (∀ m : Fin 3 → Fin R, 2 ≤ (Finset.univ.image m).card →
          |c₃ β R m - target R m| ≤ C * lam ^ (c ce)) ∧
        |c₂ β R 0 - (cycleConst (R - 1) + 2 * cycleConst R)| ≤ C * lam ^ (c ce) ∧
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
          |θ r| ≤ C * lam ∧
          ∀ i : Fin r, i ≠ 0 →
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => c₃ b r m) (β : ℝ) ∧
            |e₂ β r i| + |e₃ β r m| ≤ C * lam ^ (c ce) ∧
            c₂ β r i + c₃ β r m ≤ C * lam ^ (-ν))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (W ν : ℝ) (hW : 0 < W) (hν : 0 < ν)
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R ν ce 1 Ce L βe) → entryS0 L ≤ T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β < entryS0 L →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        (∀ i : Fin R, i ≠ 0 → |s₂ β R i - spatialCycleConst R i.val| ≤ C * lam ^ (c ce)) ∧
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        let source := 2 * (1 + uRate L β) * c₂ β r i - 2 * cycleConst r
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ (c ce) ∧
        s₂ β r i ≤ C * lam ^ (-ν) ∧ |source| ≤ C * lam ^ (-ν) ∧
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          entryS0 L - W * Real.log (1 / flowLambda L β₀) ≤ flowTime L β →
          |source| ≤ C * lam ^ (c ce) := by
  have _ := h_phased_cycle_generator_remainder
  have _ := h_genuine_cycle_top_rank_profile_curvature
  have _ := h_fixed_rank_spatial_cycle_crude_bound
  have _ := h_scalar_two_mark_cycle_descent
  have _ := h_scalar_cycle_hierarchy_on_entry_history
  have _ := hReven
  have _ := hW
  have _ := hc₀1
  have _ := hδ
  refine ⟨fun ce => min ce 1, fun ce hce => lt_min hce one_pos, fun M => ?_⟩
  refine ⟨1, one_pos, fun τe _ _ => ?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst ce Ce hce hCe
  have hc' : 0 < min ce 1 := lt_min hce one_pos
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ ∀ r ≤ R, |cycleConst r| ≤ Km :=
    ⟨∑ r ∈ Finset.range (R + 1), |cycleConst r|,
      Finset.sum_nonneg (fun _ _ => abs_nonneg _),
      fun r hr => Finset.single_le_sum (f := fun r => |cycleConst r|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hr))⟩
  obtain ⟨A, hA0, hAdef⟩ : ∃ A : ℝ, 0 < A ∧ A = (c₀⁻¹) ^ (min ce 1) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B, hB0, hBdef⟩ : ∃ B : ℝ, 0 < B ∧ B = c₀ ^ (-ν) := ⟨_, by positivity, rfl⟩
  obtain ⟨D, hD0, hDdef⟩ : ∃ D : ℝ, 0 ≤ D ∧ D = 2 * Ce * (1 + Km + Ce) :=
    ⟨_, by positivity, rfl⟩
  have hCpos : 0 < Ce * A + Ce * B + D * A + D * B + 1 := by positivity
  refine ⟨Ce * A + Ce * B + D * A + D * B + 1, hCpos, 1, ?_⟩
  intro L hL T hES hearly hT β hβ hs1 hs2 lam θ c₂ s₂ spatialErr
  have hEH := hES.1
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  obtain ⟨-, hl1, hl2, -⟩ := hEH.2 β hβ hs1 hs2.le
  have hj := entryJ_pos hL
  have hj1 := SpatialCycleHierarchyOnEntryHistoryV2.entryJ_le_one hL
  have hlam : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc₀ hj) hl1
  have hE := hearly β hβ (by linarith) hs2.le
  unfold F20b.EarlyCycleSystem at hE
  dsimp only at hE
  obtain ⟨hu, hE⟩ := hE
  have hu' : |uRate L β| ≤ Ce * entryJ L :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hu
  have h1 : entryJ L ^ ce ≤ entryJ L ^ (min ce 1) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (min_le_left ce 1)
  have h2 : entryJ L ^ (min ce 1) ≤ A * flowLambda L β ^ (min ce 1) := by
    rw [hAdef]; exact SpatialCycleHierarchyOnEntryHistoryV2.pow_pos_le hc₀ hj hl1 hc'.le
  have h3 : entryJ L ≤ entryJ L ^ (min ce 1) := by
    have := Real.rpow_le_rpow_of_exponent_ge hj hj1 (min_le_right ce 1)
    rwa [Real.rpow_one] at this
  have h4 : entryJ L ^ (min ce 1) ≤ 1 := Real.rpow_le_one hj.le hj1 hc'.le
  have h5 : entryJ L ^ (-ν) ≤ B * flowLambda L β ^ (-ν) := by
    rw [hBdef]; exact SpatialCycleHierarchyOnEntryHistoryV2.pow_neg_le hc₀ hl2 hlam hν
  have h6 : 1 ≤ entryJ L ^ (-ν) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by linarith)
  have lamc : 0 ≤ flowLambda L β ^ (min ce 1) := Real.rpow_nonneg hlam.le _
  have lamν : 0 ≤ flowLambda L β ^ (-ν) := Real.rpow_nonneg hlam.le _
  have hDA : D * A ≤ Ce * A + Ce * B + D * A + D * B + 1 := by
    have := mul_nonneg hCe.le hA0.le
    have := mul_nonneg hCe.le hB0.le
    have := mul_nonneg hD0 hB0.le
    linarith
  have hDB : D * B ≤ Ce * A + Ce * B + D * A + D * B + 1 := by
    have := mul_nonneg hCe.le hA0.le
    have := mul_nonneg hCe.le hB0.le
    have := mul_nonneg hD0 hA0.le
    linarith
  have hCA : Ce * A ≤ Ce * A + Ce * B + D * A + D * B + 1 := by
    have := mul_nonneg hCe.le hB0.le
    have := mul_nonneg hD0 hA0.le
    have := mul_nonneg hD0 hB0.le
    linarith
  have hCB : Ce * B ≤ Ce * A + Ce * B + D * A + D * B + 1 := by
    have := mul_nonneg hCe.le hA0.le
    have := mul_nonneg hD0 hA0.le
    have := mul_nonneg hD0 hB0.le
    linarith
  -- a bound `X ≤ Ce j^ce` gives a power of lam
  have hpow : ∀ X : ℝ, X ≤ Ce * entryJ L ^ ce →
      X ≤ (Ce * A + Ce * B + D * A + D * B + 1) * flowLambda L β ^ (min ce 1) := by
    intro X hX
    refine SpatialCycleHierarchyOnEntryHistoryV2.le_const_mul ?_ hCA lamc
    calc X ≤ Ce * entryJ L ^ ce := hX
      _ ≤ Ce * (A * flowLambda L β ^ (min ce 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCe.le
      _ = Ce * A * flowLambda L β ^ (min ce 1) := by ring
  refine ⟨?_, ?_⟩
  · intro i hi
    have hR2 : 2 ≤ R := by omega
    obtain ⟨-, -, hi', -⟩ := hE R hR2 le_rfl
    obtain ⟨-, -, -, -, -, hcl, -⟩ := hi' i hi
    have hcl' : |c₂ β R i - cycleConst R| + |s₂ β R i - spatialCycleConst R i.val| ≤
        Ce * entryJ L ^ ce := hcl
    exact hpow _ ((le_add_of_nonneg_left (abs_nonneg _)).trans hcl')
  · intro r _ hr hrR i hi source
    obtain ⟨-, -, hi', -⟩ := hE r hr hrR
    obtain ⟨-, -, hds, herr, hbd, hcl, -⟩ := hi' i hi
    have herr' : |timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
          (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
            ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
            2 * (1 + uRate L β) * c₂ β r i)| ≤ Ce * entryJ L ^ ce :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans herr
    have hbd' : |c₂ β r i| + |s₂ β r i| ≤ Ce * entryJ L ^ (-ν) := hbd
    have hcl' : |c₂ β r i - cycleConst r| + |s₂ β r i - spatialCycleConst r i.val| ≤
        Ce * entryJ L ^ ce := hcl
    have hck : |c₂ β r i - cycleConst r| ≤ Ce * entryJ L ^ ce :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hcl'
    have hjce : entryJ L ^ ce ≤ 1 := h1.trans h4
    have hc2b : |c₂ β r i| ≤ Km + Ce := by
      have e1 : |c₂ β r i| ≤ |c₂ β r i - cycleConst r| + |cycleConst r| := by
        calc |c₂ β r i| = |(c₂ β r i - cycleConst r) + cycleConst r| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      nlinarith [hKm r hrR, mul_le_mul_of_nonneg_left hjce hCe.le]
    have hsrc : |source| ≤ D * entryJ L ^ (min ce 1) := by
      have e : source = 2 * (c₂ β r i - cycleConst r) + 2 * uRate L β * c₂ β r i := by
        show 2 * (1 + uRate L β) * c₂ β r i - 2 * cycleConst r = _
        ring
      have t1 : |c₂ β r i - cycleConst r| ≤ Ce * entryJ L ^ (min ce 1) :=
        hck.trans (mul_le_mul_of_nonneg_left h1 hCe.le)
      have t2 : |uRate L β| * |c₂ β r i| ≤ (Ce * entryJ L ^ (min ce 1)) * (Km + Ce) := by
        calc |uRate L β| * |c₂ β r i| ≤ (Ce * entryJ L) * (Km + Ce) :=
              mul_le_mul hu' hc2b (abs_nonneg _) (by positivity)
          _ ≤ (Ce * entryJ L ^ (min ce 1)) * (Km + Ce) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCe.le) (by positivity)
      rw [e, hDdef]
      calc |2 * (c₂ β r i - cycleConst r) + 2 * uRate L β * c₂ β r i|
          ≤ |2 * (c₂ β r i - cycleConst r)| + |2 * uRate L β * c₂ β r i| := abs_add_le _ _
        _ = 2 * |c₂ β r i - cycleConst r| + 2 * (|uRate L β| * |c₂ β r i|) := by
            rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
        _ ≤ _ := SpatialCycleHierarchyOnEntryHistoryV2.combine t1 t2
    have hsrcA : |source| ≤ (Ce * A + Ce * B + D * A + D * B + 1) *
        flowLambda L β ^ (min ce 1) := by
      refine SpatialCycleHierarchyOnEntryHistoryV2.le_const_mul ?_ hDA lamc
      calc |source| ≤ D * entryJ L ^ (min ce 1) := hsrc
        _ ≤ D * (A * flowLambda L β ^ (min ce 1)) := mul_le_mul_of_nonneg_left h2 hD0
        _ = D * A * flowLambda L β ^ (min ce 1) := by ring
    refine ⟨hds, hpow _ herr', ?_, ?_, fun β₀ _ _ _ => hsrcA⟩
    · calc s₂ β r i ≤ |s₂ β r i| := le_abs_self _
        _ ≤ |c₂ β r i| + |s₂ β r i| := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ Ce * entryJ L ^ (-ν) := hbd'
        _ ≤ Ce * (B * flowLambda L β ^ (-ν)) := mul_le_mul_of_nonneg_left h5 hCe.le
        _ = Ce * B * flowLambda L β ^ (-ν) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCB lamν
    · calc |source| ≤ D * entryJ L ^ (min ce 1) := hsrc
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left h4 hD0
        _ ≤ D * entryJ L ^ (-ν) := mul_le_mul_of_nonneg_left h6 hD0
        _ ≤ D * (B * flowLambda L β ^ (-ν)) := mul_le_mul_of_nonneg_left h5 hD0
        _ = D * B * flowLambda L β ^ (-ν) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDB lamν

end Z6

end
