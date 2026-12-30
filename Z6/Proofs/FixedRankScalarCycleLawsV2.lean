module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.TripleContactPairMoments

/-!
# Fixed-rank scalar cycles

At an even rank of at least 2700 the top-rank estimates apply directly to all placements in the
conclusion. At other ranks, the two descents give separate exponents. Their pointwise minimum
works on the stopped interval by the large-range bound on the flow scale.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open Classical Filter MeasureTheory UnitAddTorus Set

namespace Z6

theorem fixed_rank_scalar_cycle_laws_of_inputs_v2
    (h_scalar_cycle_top_rank_values :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ, 0 < c ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
          let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
            if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
          (∀ i : Fin R, i ≠ 0 → |c₂ β R i - cycleConst R| ≤ C * lam ^ c) ∧
          (∀ m : Fin 3 → Fin R, 2 ≤ (Finset.univ.image m).card →
            |c₃ β R m - target R m| ≤ C * lam ^ c) ∧
          |c₂ β R 0 - (cycleConst (R - 1) + 2 * cycleConst R)| ≤ C * lam ^ c)
    (h_scalar_two_mark_cycle_descent :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (_ : r ≤ R)
      (ν P : ℝ) (_ : 0 < ν) (_ : 0 < P) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
      (_ : 0 < c₀) (_ : c₀ ≤ 1)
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
    (h_scalar_three_mark_cycle_descent :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (r : ℕ) (_ : NeZero r) (_ : 2 ≤ r) (_ : r ≤ R)
      (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1)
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
          F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
          let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
            if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
          let e₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            let a := markVector (List.ofFn m)
            let source := if Function.Injective m then 0 else
              normalizedCycleSum L b.toNNReal r (fun j => if 0 < a j then 1 else 0)
            let split := ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
              c₃ b (r + 1) (fun v => if m v < j then (m v).castSucc
                else if j < m v then (m v).succ
                else if v ∈ S then j.succ else j.castSucc)
            timeDeriv L (fun b' => c₃ b' r m) b + (r : ℝ) * c₃ b r m - (split + source)
          (r : ℝ) * cycleConst (r + 1) = ((r : ℝ) + 3) * cycleConst (r + 2) ∧
          (r : ℝ) * threeMarkConstDoubled r =
            ((r : ℝ) + 2) * threeMarkConstDoubled (r + 1) + 2 * cycleConst (r + 2) + cycleConst r ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            DifferentiableAt ℝ (fun b => c₃ b r m) (β : ℝ) ∧
            |e₃ β r m| ≤ C * lam ^ (c ce) ∧
            |c₃ β r m - target r m| ≤ C * lam ^ (c ce))
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)) := by
  by_cases htop : 2700 ≤ r ∧ Even r
  · -- At rank r itself the same-cluster estimate comes with the other two.
    obtain ⟨c, hc, top⟩ := h_scalar_cycle_top_rank_values r inferInstance htop.1 htop.2
      Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨fun _ => c, fun _ _ => hc, ?_⟩
    intro M
    obtain ⟨τ₀, hτ₀, topM⟩ := top M
    refine ⟨τ₀, hτ₀, ?_⟩
    intro τ hτ hτle Klook p q n k Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
      Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo _ce _Ce _hce _hCe
    obtain ⟨C, hC, L₀, bound⟩ := topM τ hτ hτle Klook p q n k Re ae radius threshold cut
      CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo
    refine ⟨C + C, add_pos hC hC, L₀, ?_⟩
    intro L hL T H _early β hβ hs ht
    obtain ⟨two, three, same⟩ := bound L hL T H β hβ hs ht
    constructor
    · intro i hi m hm
      rw [add_mul]
      exact add_le_add (two i hi) (three m hm)
    · intro _ _
      rw [add_mul]
      exact same.trans (le_add_of_nonneg_right ((abs_nonneg _).trans same))
  · -- Only placements occupying at least two positions are required here.
    obtain ⟨hrR, hlarge⟩ := max_le_iff.mp hR
    have : NeZero R := ⟨by omega⟩
    obtain ⟨a, ha, two⟩ := h_scalar_two_mark_cycle_descent R inferInstance hlarge hReven
      r inferInstance hr hrR (1 / 2) 1 (by norm_num) one_pos Cb CopAbs δ c₀ K K'
      hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨b, hb, three⟩ := h_scalar_three_mark_cycle_descent R inferInstance hlarge hReven
      r inferInstance hr hrR Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow
      rowPower rowWidth
    refine ⟨fun ce => min (a ce) (b ce), fun ce hce => lt_min (ha ce hce) (hb ce hce), ?_⟩
    intro M
    obtain ⟨τ₂, hτ₂, twoM⟩ := two M
    obtain ⟨τ₃, hτ₃, threeM⟩ := three M
    refine ⟨min τ₂ τ₃, lt_min hτ₂ hτ₃, ?_⟩
    intro τ hτ hτle Klook p q n k Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
      Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo ce Ce hce hCe
    obtain ⟨A, hA, L₂, bound₂⟩ := twoM τ hτ (le_min_iff.mp hτle).1 Klook p q n k
      Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail
      Cpiv Csrc Ctrace Csplit Cenv hpo ce Ce hce hCe
    obtain ⟨B, hB, L₃, bound₃⟩ := threeM τ hτ (le_min_iff.mp hτle).2 Klook p q n k
      Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail
      Cpiv Csrc Ctrace Csplit Cenv hpo ce Ce hce hCe
    refine ⟨A + B, add_pos hA hB, max (max L₂ L₃) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
    intro L hL T H early β hβ hs ht
    refine ⟨?_, fun h₁ h₂ => (htop ⟨h₁, h₂⟩).elim⟩
    intro i hi m hm
    obtain ⟨hL₂, hL₃⟩ := max_le_iff.mp (max_le_iff.mp hL).1
    obtain ⟨hL₁, hLc⟩ := max_le_iff.mp (max_le_iff.mp hL).2
    obtain ⟨hl, hu⟩ := Auxiliary242.lambda_le_one hL₁ hLc H.1 hβ hs ht
    have hi' := (bound₂ L hL₂ T H early β hβ hs ht).2.1 i hi
    have hm' := ((bound₃ L hL₃ T H early β hβ hs ht).2.2 m hm).2.2
    rw [add_mul]
    exact add_le_add
      (hi'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl hu (min_le_left _ _)) hA.le))
      (hm'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl hu (min_le_right _ _)) hB.le))

end Z6
