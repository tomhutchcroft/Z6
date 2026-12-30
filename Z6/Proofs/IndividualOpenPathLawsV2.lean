module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.MarkedRowCrudeSquareBound

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

-- For shape tests, each tuple summand is a constant on the event that its clusters occur.
private theorem aux23_genuine_path_cutoff_split (L n : ℕ) (β : ℝ≥0)
    (a : Fin (n + 1) → ℕ) (γ : ℝ) :
    let g := ContactGraph.path n false
    let root : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let raw := fun F : LabelledTest g a => exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a F
    let small : LabelledTest g a := fun _ A _ _ =>
      if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0
    let cut := withCutoff L β g a γ (fun _ _ _ _ => 1)
    raw (fun _ _ _ _ => 1) < ⊤ →
      exposureG L β g root a (fun _ _ _ _ => 1) =
        exposureG L β g root a cut + exposureG L β g root a small := by
  classical
  intro g root raw small cut hfinite
  let summand (F : LabelledTest g a) (ω : Option (Fin g.n) → Bond → Bool)
      (A : Fin g.n → Finset (Fin 6 → ℤ)) :=
    if ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A) ∧
        (0 : Fin 6 → ℤ) ∈ A root then
      labelledWeight L g a F (fun _ => ω none) A / ((A root).card : ℝ≥0∞)
    else 0
  have hclusters (B : Set (Fin 6 → ℤ)) :
      MeasurableSet {ω : Bond → Bool | B ∈ clusters ω} := by
    change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = B}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
  have hmeas (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Measurable (fun ω => summand cut ω A) := by
    apply Measurable.ite
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact ((MeasurableSet.iInter fun i =>
        (hclusters (A i)).preimage (measurable_pi_apply none)).inter
        (MeasurableSet.const _)).inter (MeasurableSet.const _)
    · change Measurable (fun _ : Option (Fin g.n) → Bond → Bool =>
        labelledWeight L g a cut (fun _ _ => false) A / ((A root).card : ℝ≥0∞))
      exact measurable_const
    · exact measurable_const
  have hsplit (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      summand (fun _ _ _ _ => 1) ω A = summand cut ω A + summand small ω A := by
    unfold summand
    split_ifs with h
    · by_cases hbad : ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
      · let i := hbad.choose
        have hi : normalizedVolume L β (A i) < flowLambda L β ^ γ := hbad.choose_spec
        have hcut : cutoffWeight L β g γ A = 0 := by
          unfold cutoffWeight
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [not_le.mpr hi]
        simp [cut, small, withCutoff, hcut, hbad, labelledWeight]
      · have hcut : cutoffWeight L β g γ A = 1 := by
          unfold cutoffWeight
          apply Finset.prod_eq_one
          intro i _
          simp [le_of_not_gt (fun hi => hbad ⟨i, hi⟩)]
        simp [cut, small, withCutoff, hcut, hbad, labelledWeight]
    · simp
  let μ := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  have hadd :
      (∫⁻ ω, ∑' A, summand (fun _ _ _ _ => 1) ω A ∂μ) =
        (∫⁻ ω, ∑' A, summand cut ω A ∂μ) + (∫⁻ ω, ∑' A, summand small ω A ∂μ) := by
    simp_rw [hsplit, tsum_add]
    exact lintegral_add_left (Measurable.tsum hmeas) _
  have hraw (F : LabelledTest g a) : raw F = ∫⁻ ω, ∑' A, summand F ω A ∂μ := by
    dsimp only [raw]
    unfold exposureSum
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    dsimp only [summand]
    split_ifs <;> rfl
  rw [hraw] at hfinite
  have hparts := ENNReal.add_lt_top.mp (hadd ▸ hfinite)
  change (raw (fun _ _ _ _ => 1)).toReal / exposureUnit L β g a =
    (raw cut).toReal / exposureUnit L β g a + (raw small).toReal / exposureUnit L β g a
  rw [hraw _, hraw cut, hraw small, hadd, ENNReal.toReal_add hparts.1.ne hparts.2.ne, add_div]

theorem individual_open_path_laws_of_inputs_v2
    (_h_genuine_open_path_switching_counts : ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        let binom := fun (ω : Bond → Bool) =>
          ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
        let wbinom := fun (ω : Bond → Bool) =>
          ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * binom ω
        let μ := percolationMeasure L β
        (∫⁻ ω, binom ω ∂μ) < ⊤ ∧ (∫⁻ ω, wbinom ω ∂μ) < ⊤ ∧
        mass none = nχ⁻¹ ^ n * (∫⁻ ω, binom ω ∂μ).toReal / chiReal L β ∧
        (∑ j : Fin g.n, mass (some j)) =
          nχ⁻¹ ^ n * (∫⁻ ω, wbinom ω ∂μ).toReal / chiReal L β)
    (h_genuine_open_path_coefficient_bounds : ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (h_individual_genuine_marked_path_bounds : ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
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
          |cutoffMass (some j) - 1| ≤ C * lam ^ c)
    (h_alternating_open_path_all_even_loss_bound : ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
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
        let loss := fun j => exposureIe L β g root (marks j) (fun _ _ _ _ => 1) -
            exposureIall L β g root (marks j) (fun _ _ _ _ => 1)
        ∀ j : Option (Fin g.n), (∀ i, j = some i → g.odd i = true) →
          0 ≤ loss j ∧ loss j ≤ C * lam ^ c)
    (h_small_cluster_seeded_cycle_and_path : ∀ (r n : ℕ) (_inst : NeZero r) (_hr : 3 ≤ r) (_hn : 1 ≤ n) (γ : ℝ) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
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
          0 ≤ loss j ∧ loss j ≤ C * lam ^ c) := by
  classical
  let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  let c : ℝ := min (Γ / 32) (2e-5 / 4)
  have hnreal : 0 < (n : ℝ) + 1 := by positivity
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hΓ₁ : Γ ≤ 1 := by
    dsimp [Γ]
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hcCoef : c ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    apply (min_le_left _ _).trans
    dsimp [Γ]
    field_simp
    linarith
  have hcSmall : c ≤ Γ / 16 := (min_le_left _ _).trans (by linarith)
  obtain ⟨Ccoef, hCcoef, Lcoef, hcoef⟩ :=
    h_genuine_open_path_coefficient_bounds n hn heven δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Csmall, hCsmall, Lsmall, hsmall⟩ :=
    @h_small_cluster_seeded_cycle_and_path 3 n ⟨by decide⟩ (by decide)
      (by omega) Γ hΓ hΓ₁ δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨τm, hτm, hmarkτ⟩ :=
    h_individual_genuine_marked_path_bounds n hn heven Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τl, hτl, hlossτ⟩ :=
    h_alternating_open_path_all_even_loss_bound n hn heven Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τm τl, lt_min hτm hτl, ?_⟩
  intro τe hτe hτe0 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cmk, hCmk, Lmark, hmark⟩ :=
    hmarkτ τe hτe (hτe0.trans (min_le_left _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Closs, hCloss, Lloss, hloss⟩ :=
    hlossτ τe hτe (hτe0.trans (min_le_right _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨Ccoef + Cmk + Csmall + Closs, by positivity,
    max (max (max Lcoef Lmark) (max Lloss Lsmall)) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hS β hβ hs hT lam oddStart
  have H := hS.1
  simp only [max_le_iff] at hL
  rcases hL with ⟨⟨⟨hLcoef, hLmark⟩, hLloss, hLsmall⟩, hL₁, hLc⟩
  obtain ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc H hβ hs hT
  let p := flowLambda L β ^ c
  have hp : 0 ≤ p := Real.rpow_nonneg hlam.le _
  have hcoefPow : flowLambda L β ^ (1 / (2 * ((n : ℝ) + 1))) ≤ p :=
    Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hcCoef
  have hsmallPow : flowLambda L β ^ (Γ / 16) ≤ p :=
    Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hcSmall
  let root : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let a := markVector [root, Fin.last n]
  let g := ContactGraph.path n false
  let plain := exposureG L β g root a (fun _ _ _ _ => 1)
  let cutPlain := exposureG L β g root a (withCutoff L β g a Γ (fun _ _ _ _ => 1))
  let smallPlain :=
    exposureG L β g root a (fun _ A _ _ =>
      if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ Γ then 1 else 0)
  have hplain : |plain - 1| ≤ Ccoef * p :=
    (hcoef L hLcoef T H β hβ hs hT).1.trans (mul_le_mul_of_nonneg_left hcoefPow hCcoef.le)
  have hdegree : ∑ i, a i = 2 := by simp [a, sum_markVector]
  have hfirst : 0 < a 0 := by simp [a, root, markVector]
  have hlast : 0 < a (Fin.last n) := by simp [a, root, markVector]
  obtain ⟨hfinite, hsmallENN⟩ :=
    (hsmall L hLsmall T H β hβ hs hT).2 a (Or.inl hdegree) hfirst hlast
  have hsplit : plain = cutPlain + smallPlain :=
    aux23_genuine_path_cutoff_split L n β a Γ hfinite
  have hunit : 0 < exposureUnit L β g a := by
    have hG := Auxiliary282.flowG_pos_stopped hL₁ H hβ hs hT
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hζ := Auxiliary214.zetaReal_pos' hβ
    change 0 < cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  have hsmallNN : 0 ≤ smallPlain := div_nonneg ENNReal.toReal_nonneg hunit.le
  have hsmallReal : smallPlain ≤ Csmall * p := by
    have hbound : ENNReal.ofReal smallPlain ≤
        ENNReal.ofReal (Csmall * flowLambda L β ^ (Γ / 16)) := by
      change ENNReal.ofReal smallPlain ≤
        ENNReal.ofReal (Csmall * flowLambda L β ^ (Γ / (if (∑ i, a i) = 2 then 16 else 32)))
        at hsmallENN
      rwa [hdegree, ite_eq_left rfl] at hsmallENN
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal hsmallNN, ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_left hsmallPow hCsmall.le)
  have hcutPlain : |cutPlain - 1| ≤ (Ccoef + Csmall) * p := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hplain
    rw [abs_le, add_mul]
    constructor <;> linarith only [hsplit, hlo, hhi, hsmallReal, hsmallNN,
      mul_nonneg hCsmall.le hp]
  refine ⟨?_, ?_⟩
  · intro j
    let b := markVector [root, Fin.last n, j]
    obtain ⟨hhi, hlo, hcut⟩ := hmark L hLmark T hS β hβ hs hT j
    let marked := exposureG L β g root b (fun _ _ _ _ => 1)
    let cutMarked := exposureG L β g root b (withCutoff L β g b Γ (fun _ _ _ _ => 1))
    change marked ≤ 1 + Cmk * p at hhi
    change 1 - Cmk * p ≤ marked at hlo
    change |cutMarked - 1| ≤ Cmk * p at hcut
    have hmarked : |marked - 1| ≤ Cmk * p := by
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    -- The genuine law and the cutoff use the contacts and ignore the colouring.
    change
      (|plain - 1| + |marked - 1| ≤ (Ccoef + Cmk + Csmall + Closs) * p) ∧
      (|cutPlain - 1| + |cutMarked - 1| ≤ (Ccoef + Cmk + Csmall + Closs) * p)
    constructor
    · calc
        _ ≤ Ccoef * p + Cmk * p := add_le_add hplain hmarked
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [hCsmall, hCloss]) hp
    · calc
        _ ≤ (Ccoef + Csmall) * p + Cmk * p := add_le_add hcutPlain hcut
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [hCloss]) hp
  · intro j hj
    obtain ⟨hnonneg, hbound⟩ := hloss L hLloss T hS β hβ hs hT oddStart j hj
    exact ⟨hnonneg, hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

end Z6

end
