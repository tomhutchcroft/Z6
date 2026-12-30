module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec7
public import Z6.External.Russo
import Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.TripleContactPairMoments

/-! # Decorated cycle clock law for positive profile order -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6

private theorem aux30_genuine_mass_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (root : Fin (2 * k))
    (a : Fin (2 * k) → ℕ) :
    exposureSum L β (.cycle k) root Auxiliary576.genuineLaw (fun ω _ _ => ω none) a
      (fun _ _ _ _ => 1) < ⊤ := by
  refine Auxiliary164.raw_finite hβ _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨k, rfl⟩)) _ _ .univ ?_
  exact fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩

private noncomputable def aux30_exposure_contact_weight (L : ℕ) (g : ContactGraph)
    (ℓ : Fin g.m → Site × Site)
    (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
  ∏ i, if (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2 then
    ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0

private theorem aux30_exposure_unit_test_labels (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (law : Auxiliary576.Law (Fin g.n)) (hLaw : ∀ A, MeasurableSet {ω | law ω A})
    (η : Auxiliary576.Sample (Fin g.n) → (Fin g.n → Finset Site) →
      Fin g.n → Bond → Bool) (a : Fin g.n → ℕ) :
    exposureSum L β g root law η a (fun _ _ _ _ => 1) =
      ∑' ℓ, Auxiliary576.atomSum L β law (fun A => aux30_exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0)) := by
  let marks (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
    if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0
  have hContact (A : Fin g.n → Finset Site) :
      (∑' ℓ, aux30_exposure_contact_weight L g ℓ A) =
        ∏ e, mergeRate L (A (g.ends e).1)
          (A (g.ends e).2) := by
    have h := Auxiliary164.label_identity L g (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
    simp only [labelledWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
      mul_one, tsum_fintype, Fintype.sum_unique, pow_zero] at h
    exact h
  unfold exposureSum Auxiliary576.atomSum
  have h (A : Fin g.n → Finset Site) (ω : Auxiliary576.Sample (Fin g.n)) :
      (if law ω A ∧ (0 : Site) ∈ A root then
        labelledWeight L g a (fun _ _ _ _ => 1) (η ω A) A / (A root).card else 0) =
      {ω | law ω A}.indicator (fun _ => (∑' ℓ, aux30_exposure_contact_weight L g ℓ A) * marks A) ω := by
    rw [hContact]
    by_cases h' : law ω A
    · simp only [h', true_and, Set.indicator_of_mem (show ω ∈ {ω | law ω A} from h'),
        marks]
      split_ifs
      · rw [Auxiliary164.label_identity, mul_one, mul_div_assoc]
      · exact (mul_zero _).symm
    · simp [h']
  simp_rw [h]
  rw [lintegral_tsum (fun A => (measurable_const.indicator (hLaw A)).aemeasurable), tsum_comm]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hLaw A), ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  change (aux30_exposure_contact_weight L g ℓ A * marks A) * _ = _ * (aux30_exposure_contact_weight L g ℓ A * marks A)
  exact mul_comm _ _

private theorem aux30_alternating_mass_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (root : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) :
    let g := ContactGraph.cycle k
    exposureSum L β g root
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ := by
  intro g
  let I := Fin g.n
  let evenPos (i : I) : Prop := g.odd i = false
  let remove (A : I → Finset Site) (i : I) :=
    if g.odd i then g.evenNeighbourUnion A i else ∅
  let full (_ : I → Finset Site) (_ : I) := (∅ : Finset Site)
  let avoid (B : Subtype evenPos → Finset Site) (i : {j // ¬ evenPos j}) :=
    g.evenNeighbourUnion (fun j => if hj : evenPos j then B ⟨j, hj⟩ else ∅) i.val
  let a' (i : I) := a i + if i = root then 1 else 0
  have hLaw : (fun (ω : Auxiliary576.Sample I) (A : I → Finset Site) =>
      (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      ∀ i, g.odd i = true →
        (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))) =
      Auxiliary576.separateLaw remove := by
    funext ω A
    apply propext
    change _ ↔ ∀ i, (A i : Set Site) ∈ clustersOff (remove A i) (ω (some i))
    constructor
    · rintro ⟨he, ho⟩ i
      cases hi : g.odd i
      · simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using he i hi
      · simpa only [remove, hi, ite_true] using ho i hi
    · intro h
      constructor
      · intro i hi
        simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using h i
      · intro i hi
        simpa only [remove, hi, ite_true] using h i
  rw [hLaw]
  refine lt_of_le_of_lt ?_ (Auxiliary164.raw_finite hβ g root a'
    (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) (Auxiliary576.separateLaw full)
      (fun ω _ i => ω (some i)) ∅ ?_)
  · rw [aux30_exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate remove),
      aux30_exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate full)]
    refine tsum_le_tsum fun ℓ => ?_
    -- One extra root mark cancels the root divisor on the dominating law.
    let w (A : I → Finset Site) : ℝ≥0∞ :=
      aux30_exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then ∏ i, ((A i).card : ℝ≥0∞) ^ a i else 0)
    have hw : Monotone w := by
      intro A B hab
      apply mul_le_mul'
      · apply Finset.prod_le_prod
        intro i _
        split_ifs with ha hb hb
        · rfl
        · exact (hb ⟨hab _ ha.1, hab _ ha.2⟩).elim
        · exact zero_le
        · rfl
      · split_ifs with ha hb hb
        · exact Finset.prod_le_prod fun i _ => by
            gcongr
            exact hab i
        · exact (hb (hab root ha)).elim
        · exact zero_le
        · rfl
    have hroot (A : I → Finset Site) (hA : w A ≠ 0) (i : I) : (ℓ i).1 ∈ A i := by
      by_contra hi
      apply hA
      unfold w aux30_exposure_contact_weight
      let j : Fin g.m := i
      have hj : (ℓ j).1 ∉ A (g.ends j).1 := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    have hcompare : Auxiliary576.atomSum L β (Auxiliary576.separateLaw remove) w ≤
        Auxiliary576.atomSum L β (Auxiliary576.separateLaw full) w := by
      apply Auxiliary576.separate_le_full hβ evenPos (fun i => (ℓ i).1) avoid remove _ _ w hw hroot
      · intro A i
        simp [remove, evenPos, i.2]
      · intro A i
        have hi : g.odd i = true := Bool.eq_true_of_ne_false i.2
        simp only [remove, hi, ite_true, avoid, ContactGraph.evenNeighbourUnion]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hj' : evenPos j := (Finset.mem_filter.mp hj).2.1
        rw [dite_eq_left hj']
    refine le_trans ?_ (le_trans hcompare ?_)
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right ?_ _) _
      dsimp only [w]
      split_ifs with hA
      · rw [div_eq_mul_inv]
        refine mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr ?_)
        exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
      · exact le_rfl
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right (le_of_eq ?_) _) _
      dsimp only [w, a']
      split_ifs with hA
      · have hc : (0 : ℝ≥0∞) < (A root).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
        rw [show (∏ i : I, ((A i).card : ℝ≥0∞) ^ (a i + if i = root then 1 else 0)) =
            (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (A root).card by
          simp only [pow_add, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single root]
          · simp
          · intro i _ hi
            simp [hi]
          · simp]
        rw [ENNReal.mul_div_cancel_right hc.ne' (ENNReal.natCast_ne_top _)]
      · rfl
  · intro ω A h
    exact ⟨fun i hi => (Finset.notMem_empty i hi).elim,
      fun i _ => by simpa only [Finset.biUnion_empty] using h i⟩

private theorem aux30_relax_clock_error {x c e C D err : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hce : c ≤ e) (hC : 0 ≤ C) (hCD : C ≤ D)
    (h : err ≤ C * x ^ e) : err ≤ D * x ^ c := by
  calc
    err ≤ C * x ^ e := h
    _ ≤ C * x ^ c := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx₁ hce) hC
    _ ≤ D * x ^ c := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hx.le _)

set_option linter.unusedVariables false in
/-- The three input bounds are combined with a common exponent, and the raw masses are finite by
subcritical cluster estimates. -/
theorem decorated_cycle_clock_law_of_inputs_v2
    (h_decorated_cycle_geometric_clock_transfer : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              let F := readTest b (fun v => ENNReal.ofReal (clockProduct z v))
              |genuine F - alternating F| ≤ C * flowLambda L β ^ c)
    (h_decorated_cycle_genuine_geometric_clock_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
              let model (w : EuclideanSpace ℝ (Fin 6)) :=
                density w * ∏ i, clockRadialKernel (z i) (profilePsi w)
              Integrable model omegaMeasure ∧
              |genuine (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (clockProduct z v))) -
                (∫ w, model w ∂omegaMeasure)| ≤ C * flowLambda L β ^ c)
    (h_decorated_cycle_dominated_even_mark_clock_law : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            ∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity)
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
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity) := by
  obtain ⟨cTransfer, hcTransfer, τTransfer, hτTransfer, transfer⟩ :=
    h_decorated_cycle_geometric_clock_transfer
      Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cProfile, hcProfile, τProfile, hτProfile, profile⟩ :=
    h_decorated_cycle_genuine_geometric_clock_profile
      Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cCap, hcCap, τCap, hτCap, capped⟩ :=
    h_decorated_cycle_dominated_even_mark_clock_law
      Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  let c := min cTransfer (min cProfile cCap)
  let τ₀ := min τTransfer (min τProfile τCap)
  refine ⟨c, lt_min hcTransfer (lt_min hcProfile hcCap),
    τ₀, lt_min hτTransfer (lt_min hτProfile hτCap), ?_⟩
  intro τ hτ hτ₀ Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    profileOrder hOrder
  have hτT : τ ≤ τTransfer := hτ₀.trans (min_le_left _ _)
  have hτP : τ ≤ τProfile := hτ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτC : τ ≤ τCap := hτ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CT, hCT, LT, transfer⟩ :=
    transfer τ hτ hτT Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
      profileOrder hOrder
  obtain ⟨CP, hCP, LP, profile⟩ :=
    profile τ hτ hτP Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
      profileOrder hOrder
  obtain ⟨CC, hCC, LC, capped⟩ :=
    capped τ hτ hτC Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
      profileOrder hOrder
  let C := max CT (max CP CC)
  refine ⟨C, hCT.trans_le (le_max_left _ _), max (max LT LP) (max LC (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T hEntry hStopped hVariance hLoss β hβ hs ht k inst hkmin hkmax
  obtain ⟨hLambda, hLambda₁⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) hEntry.1 hβ hs ht
  dsimp only
  intro a ha hamin hamax d pos hd hpos hneigh hdist
  have hTransfer := transfer L (by omega) T hEntry hStopped hVariance hLoss β hβ hs ht
    k hkmin hkmax a ha hamin hamax d pos hd hpos hneigh hdist
  have hProfile := profile L (by omega) T hEntry hStopped hVariance hLoss β hβ hs ht
    k hkmin hkmax a ha hamin hamax d pos hd hpos hneigh hdist
  have hCap := capped L (by omega) T hEntry hStopped hVariance hLoss β hβ hs ht
    k hkmin hkmax a ha hamin hamax d pos hd hpos hneigh hdist
  have relaxTransfer {err : ℝ} (h : err ≤ CT * flowLambda L β ^ cTransfer) :
      err ≤ C * flowLambda L β ^ c :=
    aux30_relax_clock_error hLambda hLambda₁ (min_le_left _ _) hCT.le (le_max_left _ _) h
  have relaxProfile {err : ℝ} (h : err ≤ CP * flowLambda L β ^ cProfile) :
      err ≤ C * flowLambda L β ^ c :=
    aux30_relax_clock_error hLambda hLambda₁ ((min_le_right _ _).trans (min_le_left _ _)) hCP.le
      ((le_max_left _ _).trans (le_max_right _ _)) h
  have relaxCap {err : ℝ} (h : err ≤ CC * flowLambda L β ^ cCap) :
      err ≤ C * flowLambda L β ^ c :=
    aux30_relax_clock_error hLambda hLambda₁ ((min_le_right _ _).trans (min_le_right _ _)) hCC.le
      ((le_max_right _ _).trans (le_max_right _ _)) h
  refine ⟨aux30_genuine_mass_finite hβ k _ a, aux30_alternating_mass_finite hβ k _ a, ?_, ?_⟩
  · intro z hz
    obtain ⟨hintegrable, hmodel⟩ := hProfile z hz
    exact ⟨hintegrable, relaxProfile hmodel, fun b hb => relaxTransfer (hTransfer z hz b hb)⟩
  · intro l hl hal cap hbounded htranslated hmono z hz
    obtain ⟨hintegrable, hmodel, htest⟩ := hCap l hl hal cap hbounded htranslated hmono z hz
    exact ⟨hintegrable, relaxCap hmodel, fun b hb => relaxCap (htest b hb)⟩

end Z6
