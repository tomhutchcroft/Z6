module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.AlternatingCycleNearDeletionCharge
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary1292

/-- The marked local test of the path is invariant under translating the whole configuration. -/
private theorem test_shift (m : ℝ) (z : Fin 6 → ℤ) (η : Odd → Conf) (A : Tup p) (ℓ : Lab p) :
    test m η A ℓ = test m (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) := by
  have hU : p.evenUnion (fun i => (A i).image (· + z)) = (p.evenUnion A).image (· + z) := by
    ext x
    simp only [ContactGraph.evenUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, ⟨a, ha, hb⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have hS := Auxiliary276.clusterOff_shiftConfig (p.evenUnion A) z (η mid) (ℓ l₀).2
  have hcard : ((A j₀).image (· + z)).card = (A j₀).card :=
    Finset.card_image_of_injective _ (add_left_injective z)
  have hinj : Function.Injective (· + z : (Fin 6 → ℤ) → Fin 6 → ℤ) := add_left_injective z
  simp only [test, cost, frac, gap, hU, hS, hcard]
  have hmem : (ℓ e₀).1 + z ∈ (· + z) '' clusterOff (p.evenUnion A) (η mid) (ℓ l₀).2 ↔
      (ℓ e₀).1 ∈ clusterOff (p.evenUnion A) (η mid) (ℓ l₀).2 := hinj.mem_set_image
  have hgap : (((A j₀).image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) \
      ((· + z) '' clusterOff (p.evenUnion A) (η mid) (ℓ l₀).2) =
      (· + z) '' (((A j₀ : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) \
        clusterOff (p.evenUnion A) (η mid) (ℓ l₀).2) := by
    rw [Finset.coe_image, Set.image_sdiff hinj]
  rw [hgap, hinj.encard_image]
  simp only [hmem]

theorem alternating_cycle_near_deletion_charge_of_inputs_v2
    (h_individual_open_path_laws : ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
        let c := min (Γ / 32) (2e-5 / 4)
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let cutoffMass := fun j =>
          exposureG L β g root (marks j) (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1))
        let loss := fun j => exposureIe L β g root (marks j) (fun _ _ _ _ => 1) -
            exposureIall L β g root (marks j) (fun _ _ _ _ => 1)
        (∀ j : Fin g.n, |mass none - 1| + |mass (some j) - 1| ≤ C * lam ^ c ∧
          |cutoffMass none - 1| + |cutoffMass (some j) - 1| ≤ C * lam ^ c) ∧
        (∀ j : Option (Fin g.n), (∀ i, j = some i → g.odd i = true) →
          0 ≤ loss j ∧ loss j ≤ C * lam ^ c))
    (h_alternating_cycle_local_path_test_bound : ∀ (k q : ℕ) (_hq : Even q) (hk : max 1424 (q + 896) ≤ 2 * k) (ν : ℝ) (_hν : 0 < ν) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ start : Fin g.n, g.odd start = false →
        let p := ContactGraph.path q false
        let pRoot : Fin p.n := ⟨0, Nat.zero_lt_succ q⟩
        let embed := fun (i : Fin p.n) =>
          (⟨(start.val + i.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.n)
        let edge := fun (e : Fin p.m) =>
          (⟨(start.val + e.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.m)
        ∀ F : ((i : {i : Fin p.n // p.odd i = true}) → Bond → Bool) →
            (Fin p.n → Finset (Fin 6 → ℤ)) → (Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞,
          (∀ η A ℓ, F η A ℓ ≤ 1) →
          (∀ A ℓ, Measurable fun η => F η A ℓ) →
          (∀ (z : Fin 6 → ℤ) η A ℓ, F η A ℓ =
            F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
              (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))) →
        let internal := fun (A : Finset (Fin 6 → ℤ)) (η : Bond → Bool) (e : Bond) =>
          if ∀ x ∈ e.val, x ∈ A then η e else false
        let aF := exposureIe L β p pRoot (markVector [pRoot, Fin.last q])
          (fun η A ℓ _ => F (fun i => internal (A i) (η i)) A ℓ)
        exposureIe L β g root a (fun η A ℓ _ =>
          F (fun i => internal (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) ≤
          C * (lam + lam ^ (-4 * ν) * (Real.sqrt aF + lam ^ (2e-6 : ℝ))))
    (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let cTrace : ℝ := 2e-6
        let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
        γ ≤ γstar →
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
        let near := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) (j : Fin g.n) =>
          (Finset.univ.filter fun i => g.odd i = false ∧ min (arc i j) (arc j i) ≤ 897).biUnion A
        let m := lam ^ γ * zetaReal L β
        let left := fun (j : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
          (ℓ ((finRotate (2 * k)).symm j)).2
        let p := ContactGraph.path 1794 false
        let pRoot : Fin p.n := ⟨0, by decide⟩
        let center : Fin p.n := ⟨897, by decide⟩
        let pNear := fun (η : Fin p.n → Bond → Bool) (A : Fin p.n → Finset (Fin 6 → ℤ))
            (ℓ : Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
          clusterOff (p.evenUnion A) (η center) (ℓ ⟨896, by decide⟩).2
        let local₁ := exposureIe L β p pRoot (markVector [pRoot, Fin.last 1794]) (fun η A ℓ _ =>
          if (ℓ ⟨897, by decide⟩).1 ∉ pNear η A ℓ then 1 else 0)
        let local₂ := exposureIe L β p pRoot (markVector [pRoot, Fin.last 1794]) (fun η A ℓ _ =>
          if 4 * m ≤ ((A center).card : ℝ) then
            ((A center : Set (Fin 6 → ℤ)) \ pNear η A ℓ).encard / (A center).card else 0)
        local₁ ≤ C * lam ^ cPath ∧ local₂ ≤ C * lam ^ (cPath / 2) ∧
        ∀ j : Fin g.n, g.odd j = true →
          let retain := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) ℓ =>
            clusterOff (near A j) (η j) (left j ℓ)
          let f₁ : LabelledTest g a := fun η A ℓ _ =>
            if 4 * m ≤ ((A j).card : ℝ) ∧ (ℓ j).1 ∉ retain η A ℓ then 1 else 0
          let f₂ : LabelledTest g a := fun η A ℓ _ =>
            if 4 * m ≤ ((A j).card : ℝ) then
              ((A j : Set (Fin 6 → ℤ)) \ retain η A ℓ).encard / (A j).card else 0
          let loss := exposureIe L β g root a (fun η A ℓ v =>
            if 4 * m ≤ ((A j).card : ℝ) ∧
              ((ℓ j).1 ∉ retain η A ℓ ∨
                ((retain η A ℓ).encard : ℝ≥0∞) < ENNReal.ofReal (2 * m) ∨
                ∃ u, v j u ∉ retain η A ℓ) then 1 else 0)
          loss ≤ exposureIe L β g root a (fun η A ℓ v => f₁ η A ℓ v + 4 * f₂ η A ℓ v) ∧
          exposureIe L β g root a (fun η A ℓ v => f₁ η A ℓ v + 4 * f₂ η A ℓ v) ≤
            C * lam ^ (γ / 4) := by
  have he : Even 1794 := ⟨897, rfl⟩
  have hc : 0 < c / 64 := by norm_num [c, min_def]
  obtain ⟨τa, hτa, ha⟩ := h_individual_open_path_laws 1794 (by decide) he Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, hb'⟩ := h_alternating_cycle_local_path_test_bound k 1794 he (by omega)
    (c / 64) hc Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τa τb, lt_min hτa hτb, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  obtain ⟨D,hD,Ld,hd⟩ := ha τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B,hB,Lb,hb⟩ := hb' τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst hpo
  let Q := B * (1 + (Real.sqrt D + 1))
  let C := max D (5 * Q)
  have hDC : D ≤ C := le_max_left _ _
  refine ⟨C,hD.trans_le hDC,max (max Ld Lb) (max 1 ⌈c₀⁻¹⌉₊),?_⟩
  intro L hL T H β hβ hs hT lam g root cPath cTrace γstar hstar a ha ha₂ ha₄
    arc near m left p pRoot center pNear local₁ local₂
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLd,hLb⟩,hL₁,hLc⟩ := hL
  obtain ⟨hu,hu'⟩ := Auxiliary242.lambda_le_one hL₁ hLc H.1 hβ hs hT
  have hg : γ ∈ Set.Ioc 0 (c / 2) :=
    ⟨hγ, (le_min_iff.mp (le_min_iff.mp hstar).2).1⟩
  -- Use the deletion clause with the two endpoint marks, then with the center marked too.
  have hp := (hd L hLd T H β hβ hs hT false).2
  have h₁ := (hp none (by simp)).2
  have h₂ := (hp (some j₀) (by intro i hi; cases hi; decide)).2
  have hc' : min ((1 / (1000 * ((↑(1794 : ℕ) : ℝ) + 1))) / 32) (2e-5 / 4) = c := by
    norm_num [c]
  rw [hc'] at h₁ h₂
  obtain ⟨hfirst,hsecond,htest⟩ := path_bounds hβ hD hu hu' hg.2 h₁ h₂
  refine ⟨hfirst.trans (mul_le_mul_of_nonneg_right hDC (Real.rpow_nonneg hu.le _)),
    hsecond.trans (mul_le_mul_of_nonneg_right hDC (Real.rpow_nonneg hu.le _)), ?_⟩
  intro j hj retain f₁ f₂ loss
  have hf := raw_lt (g := .cycle k) (r := root) hβ (by rfl)
    (fun i => ⟨i, Or.inl rfl⟩) (.inl ⟨k,rfl⟩) a
  refine ⟨charge (j := j) a (ha j) hβ hf m j (retained j), ?_⟩
  obtain ⟨s,hs₀,hs₁⟩ := transfer hβ hk root a m j hj hf
  -- The local-test premise is applied once to the weighted sum divided by five.
  have hx := hb L hLb T H β hβ hs hT a ha ha₂ ha₄ s hs₀ (test m)
    (fun _ _ _ => cost_div ..) (meas_test m)
    (fun z η A ℓ => test_shift m z η A ℓ)
  have hy : mass L β g root a (bill m j) / 5 ≤ Q * lam ^ (γ / 4) :=
    hs₁.trans (hx.trans (tail_bound hu hu' hD hB hg.2 htest))
  change mass L β g root a (bill m j) ≤ C * lam ^ (γ / 4)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 5 * Q ≤ C from le_max_right _ _)
    (Real.rpow_nonneg hu.le _))
  rw [mul_assoc, mul_comm (5 : ℝ)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hy

end Z6
