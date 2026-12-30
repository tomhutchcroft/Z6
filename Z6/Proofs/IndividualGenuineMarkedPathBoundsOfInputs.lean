module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.IndividualGenuineMarkedPathBoundsOfInputsAux
import Z6.Assembly.StoppedScaleWindow

/-! cyc:open-path base:window -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem individual_genuine_marked_path_bounds_of_inputs_v2
    (h_alternating_open_path_mass_upper : ∀ (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let one := fun _ : Set (Fin 6 → ℤ) => (1 : ℂ)
        let D₁ := finLift (fun A => ((attachRate L β 1 A : ℝ) : ℂ))
        let D₂ := finLift (fun A => ((attachRate L β 2 A : ℝ) : ℂ))
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let BZ := markedBlock L β (fun _ A _ _ => (normalizedVolume L β A : ℂ))
        let innerB := fun f h => (clusterInner L β f h).re
        let plain := exposureIe L β g root baseMarks (fun _ _ _ _ => 1)
        plain = (if oddStart then innerB D₁ ((B^[n / 2 - 1]) D₁)
          else innerB one ((B^[n / 2]) one)) ∧
        plain ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ) ∧
        ∀ j : Fin g.n, g.odd j = true →
          let marked := exposureIe L β g root (marks (some j)) (fun _ _ _ _ => 1)
          marked = (if oddStart then
            if j = root ∨ j = Fin.last n then innerB D₂ ((B^[n / 2 - 1]) D₁)
            else innerB D₁ ((B^[j.val / 2 - 1]) (BZ ((B^[(n - j.val) / 2 - 1]) D₁)))
          else innerB one ((B^[j.val / 2]) (BZ ((B^[(n - j.val) / 2]) one)))) ∧
          marked ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ))
    (h_cutoff_cycle_positive_sandwich : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let Ie := exposureIe L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      let G := exposureG L β g root a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G) ∧
      ((g.odd root = false ∨ Inv F) → G ≤ Ie + boundaryError L β g root a γ) ∧
      (exposureIe L β g root a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g root a (cut (fun _ _ _ _ => 1)) = deletionError L β g root a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureG L β g root a (cut joint) ≤
          exposureIe L β g root a (cut joint) + boundaryError L β g root a γ)
    (h_small_cluster_seeded_cycle_and_path : ∀ (r n : ℕ) (inst : NeZero r) (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let lam := flowLambda L β
        let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          if ∃ i, normalizedVolume L β (q i) < lam ^ γ then 1 else 0
        let bound (d : ℕ) := ENNReal.ofReal (C * lam ^ (γ / (if d = 2 then 16 else 32)))
        (∀ a : Fin r → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycle a small ≤ bound d) ∧
        (∀ a : Fin (n + 1) → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
          rawPath a < ⊤ ∧ path n a small ≤ bound d))
    (h_odd_first_path_shared_boundary_bound : ∀ (n : ℕ) (hn : 2 ≤ n) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let G := flowG L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        ∀ j : Option (Fin g.n),
          boundaryError L β g root (marks j) Γ ≤
            C * lam ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G)
    (h_genuine_open_path_coefficient_bounds : ∀ (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        |mass none - 1| ≤ C * lam ^ (1 / (2 * ((n : ℝ) + 1))) ∧
        |(∑ j : Fin g.n, mass (some j)) - ((n : ℝ) + 1)| ≤
          C * lam ^ (1 / (6 * ((n : ℝ) + 1))))
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
        let c := min (Γ / 32) (2e-5 / 4)
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let cutoffMass := fun j =>
          exposureG L β g root (marks j) (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1))
        ∀ j : Fin g.n,
          mass (some j) ≤ 1 + C * lam ^ c ∧ 1 - C * lam ^ c ≤ mass (some j) ∧
          |cutoffMass (some j) - 1| ≤ C * lam ^ c := by
  classical
  let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  let c : ℝ := min (Γ / 32) (2e-5 / 4)
  let d : ℝ := 1 - (30 * (n : ℝ) + 35) * Γ
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hΓ₁ : Γ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * ((n : ℝ) + 1))).2
    linarith
  have hcΓ : c ≤ Γ / 32 := min_le_left _ _
  have hcalt : c ≤ 2e-5 / 4 := min_le_right _ _
  have hcsum : c ≤ 1 / (6 * ((n : ℝ) + 1)) := hcΓ.trans (by
    dsimp [Γ]
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith)
  have hcbd : c ≤ d - 0.287 / 2 := by
    apply hcalt.trans
    have hb : (30 * (n : ℝ) + 35) * Γ ≤ 0.035 := by
      dsimp [Γ]
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * ((n : ℝ) + 1))).2
      linarith
    dsimp [d]
    linarith
  obtain ⟨τa, hτa, ha⟩ := h_alternating_open_path_mass_upper n hn heven Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, hb⟩ := h_odd_first_path_shared_boundary_bound n hn Γ hΓ le_rfl Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τa τb, lt_min hτa hτb, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ca, hCa, Na, ha⟩ := ha τe hτe (hτe'.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cbd, hCbd, Nb, hb⟩ := hb τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cs, hCs, Ns, hs⟩ := h_small_cluster_seeded_cycle_and_path 3 n ⟨by decide⟩
    (by decide) (by omega) Γ hΓ hΓ₁ δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨Ct, hCt, Nt, ht⟩ :=
    h_genuine_open_path_coefficient_bounds n hn heven δ M c₀ K K' hc₀ hc₀1
  obtain ⟨q, hq, _, _, _, _, _, _, Nw, hw⟩ :=
    stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  let U := Ca + Cbd / Real.sqrt q + Cs
  have hU : 0 < U := by dsimp [U]; positivity
  let C := Ct + ((n : ℝ) + 1) * U + Cs
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max (max (max Na Ns) (max Nb Nt)) (max (max 1 ⌈c₀⁻¹⌉₊) Nw), ?_⟩
  intro L hL T hstand β hβ htime hT
  have hist := hstand.1
  have hL₁ : 1 ≤ L := by omega
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := by omega
  obtain ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc hist hβ htime hT
  let lam := flowLambda L β
  let ε := lam ^ c
  have hε : 0 ≤ ε := Real.rpow_nonneg hlam.le _
  have hpow {r : ℝ} (hr : c ≤ r) : lam ^ r ≤ ε :=
    Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hr
  have htime' : entryS0 L / 2 ≤ flowTime L β := by
    have h := sq_nonneg (entryR L)
    rw [← entryS0] at h
    linarith
  have hG := ((hw L (by omega) T hist).2.2 β hβ htime' hT).2.2.2.1
  have hGpos : 0 < flowG L β :=
    (mul_pos hq (Real.rpow_pos_of_pos hlam _)).trans_le hG
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := Auxiliary214.zetaReal_pos' hβ
  let marks (j : Fin (n + 1)) : Fin (n + 1) → ℕ := markVector [0, Fin.last n, j]
  have hu (b : Bool) (j : Fin (n + 1)) :
      0 ≤ exposureUnit L β (ContactGraph.path n b) (marks j) := by
    change 0 ≤ cycleUnitT L β n * zetaReal L β ^ _
    unfold cycleUnitT
    positivity
  let mass (j : Fin (n + 1)) :=
    exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) (marks j) (fun _ _ _ _ => 1)
  let cut (j : Fin (n + 1)) := exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) (marks j)
    (withCutoff L β (ContactGraph.path n false) (marks j) Γ (fun _ _ _ _ => 1))
  have hsmall (j : Fin (n + 1)) :
      cut j ≤ mass j ∧ mass j ≤ cut j + Cs * ε := by
    have hcount : ∑ i, marks j i = 3 := by
      simpa only [marks, markVector, Multiset.coe_count, Multiset.coe_card, List.length_cons,
        List.length_nil] using
        (Multiset.sum_count_eq_card (s := Finset.univ)
          (m := Multiset.ofList ([0, Fin.last n, j] : List (Fin (n + 1))))
          (fun _ _ => Finset.mem_univ _))
    have hfirst : 0 < marks j 0 := List.count_pos_iff.mpr (by simp)
    have hlast : 0 < marks j (Fin.last n) := List.count_pos_iff.mpr (by simp)
    obtain ⟨hf, hbound⟩ := (hs L (by omega) T hist β hβ htime hT).2
      (marks j) (Or.inr hcount) hfirst hlast
    have hsplit := Auxiliary2670.aux9_cutoff_split L β (ContactGraph.path n false) (0 : Fin (n + 1))
      (marks j) Γ (hu false j) hf
    obtain ⟨hle, heq, _⟩ := hsplit
    have htarget : 0 ≤ Cs * lam ^ (Γ / 32) := by positivity
    have hreal := (ENNReal.ofReal_le_ofReal_iff htarget).mp (by
      simpa only [hcount, show ¬(3 : ℕ) = 2 by decide, ite_false] using hbound)
    exact ⟨hle, heq.le.trans (add_le_add_right
      (hreal.trans (mul_le_mul_of_nonneg_left (hpow hcΓ) hCs.le)) _)⟩
  have hbd (b : Bool) (j : Fin (n + 1)) :
      boundaryError L β (ContactGraph.path n b) (0 : Fin (n + 1)) (marks j) Γ ≤ Cbd / Real.sqrt q * ε := by
    have hraw := hb L (by omega) T hstand β hβ htime hT b (some j)
    have hsqrt : Real.sqrt (q * lam ^ (0.287 : ℝ)) ≤ Real.sqrt (flowG L β) :=
      Real.sqrt_le_sqrt hG
    refine hraw.trans ?_
    calc
      Cbd * lam ^ d / Real.sqrt (flowG L β) ≤
          Cbd * lam ^ d / Real.sqrt (q * lam ^ (0.287 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr (mul_pos hq (Real.rpow_pos_of_pos hlam _))) hsqrt
      _ = Cbd / Real.sqrt q * lam ^ (d - 0.287 / 2) := by
        have hlam₀ : 0 < lam := hlam
        rw [Real.sqrt_mul hq.le, Real.sqrt_eq_rpow (lam ^ (0.287 : ℝ)),
          ← Real.rpow_mul hlam₀.le, show (0.287 : ℝ) * (1 / 2) = 0.287 / 2 by ring,
          Real.rpow_sub hlam₀ d (0.287 / 2)]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ Cbd / Real.sqrt q * ε :=
        mul_le_mul_of_nonneg_left (hpow hcbd) (by positivity)
  have hupper (j : Fin (n + 1)) : mass j ≤ 1 + U * ε := by
    let b := !(j.val % 2 == 1)
    let g := ContactGraph.path n b
    have hj : g.odd j = true := by
      change ((j.val % 2 == 1) != !(j.val % 2 == 1)) = true
      cases (j.val % 2 == 1) <;> rfl
    have halt := (ha L (by omega) T hstand β hβ htime hT b).2.2 j hj |>.2
    have hcut := Auxiliary2670.aux9_alternating_cutoff_le L β n b (marks j) Γ hβ hL₁ (hu b j)
    have hsand := (h_cutoff_cycle_positive_sandwich L hL₁ β hβ Γ hΓ g
      (Or.inr ⟨n, b, rfl⟩) (0 : Fin (n + 1)) (marks j) (fun _ => 1) (fun _ => le_rfl)
      (fun _ _ _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2.1
      (Or.inr fun _ _ _ _ _ => rfl)
    have hcompare : cut j ≤
        exposureIe L β g (0 : Fin (n + 1)) (marks j) (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1)) +
          boundaryError L β g (0 : Fin (n + 1)) (marks j) Γ := by
      have hh : exposureG L β g (0 : Fin (n + 1)) (marks j)
          (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1)) ≤
          exposureIe L β g (0 : Fin (n + 1)) (marks j)
            (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1)) +
            boundaryError L β g (0 : Fin (n + 1)) (marks j) Γ := by
        simpa only [Finset.prod_const_one, mul_one] using hsand
      exact hh
    have hi : exposureIe L β g (0 : Fin (n + 1)) (marks j) (fun _ _ _ _ => 1) ≤ 1 + Ca * ε :=
      halt.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hpow hcalt) hCa.le) _)
    have h := (hsmall j).2.trans (add_le_add_left (hcompare.trans
      (add_le_add (hcut.trans hi) (hbd b j))) _)
    dsimp only [U]
    linarith only [h, add_mul Ca (Cbd / Real.sqrt q) ε, add_mul (Ca + Cbd / Real.sqrt q) Cs ε]
  have hsum : (n : ℝ) + 1 - Ct * ε ≤ ∑ j, mass j := by
    have h := (ht L (by omega) T hist β hβ htime hT).2
    have hbound := h.trans (mul_le_mul_of_nonneg_left (hpow hcsum) hCt.le)
    have hlo := (abs_le.mp hbound).1
    change -(Ct * ε) ≤ (∑ j, mass j) - ((n : ℝ) + 1) at hlo
    linarith
  dsimp only
  intro j
  change Fin (n + 1) at j
  change mass j ≤ 1 + C * ε ∧ 1 - C * ε ≤ mass j ∧ |cut j - 1| ≤ C * ε
  have herase : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, mass i ≤
      (n : ℝ) * (1 + U * ε) := by
    refine (Finset.sum_le_sum fun i _ => hupper i).trans_eq ?_
    have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase j).card = n := by simp
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) mass
    (Finset.mem_univ j)
  have hlow : 1 - (Ct + (n : ℝ) * U) * ε ≤ mass j := by
    nlinarith only [hsum, herase, hsplit]
  have hUε : 0 ≤ U * ε := mul_nonneg hU.le hε
  have hCtε : 0 ≤ Ct * ε := mul_nonneg hCt.le hε
  have hCsε : 0 ≤ Cs * ε := mul_nonneg hCs.le hε
  have hUεn : 0 ≤ (n : ℝ) * (U * ε) := mul_nonneg hnR hUε
  have hCeq : C * ε = Ct * ε + (n : ℝ) * (U * ε) + U * ε + Cs * ε := by
    dsimp only [C]
    ring
  have hlowCut := (hsmall j).2
  have hupCut := (hsmall j).1.trans (hupper j)
  refine ⟨by linarith only [hupper j, hCeq, hCtε, hUεn, hCsε],
    by nlinarith only [hlow, hCeq, hUε, hCsε], abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hlow, hlowCut, hCeq, hUε]
  · linarith only [hupCut, hCeq, hCtε, hUεn, hCsε]

end Z6

end
