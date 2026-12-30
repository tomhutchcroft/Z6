module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import all Z6.Proofs.GenuineCycleTopRankFourierProfileAlt

/-!
# Scalar cycle values at the top rank

Use the catalogue with no pivotal tests and the marked trace with empty test support. The number
of occupied positions counts the ordinary profile factors. Each extra mark at an occupied position
contributes the correction for a doubled mark.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986.ScalarCycleTopRankValues

open Auxiliary2975.GenuineCycleTopRankFourierProfile (Tuple occ meas_occ castTuple occ_iff)

variable {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}

/-- Summing labels and changing from finite tuples to cluster tuples preserves the root weight. -/
lemma genuine (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin (2*m) → ℕ) :
    exposureG L β (.cycle m) (0 : Fin (2*m)) a (fun _ _ _ _ => 1) =
      normalizedCycleSum L β (2*m) a := by
  let w (A : Tuple m) := cycleWeight L (fun i => A i) *
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A 0).card
  let S (ω : Bond → Bool) := ∑' A : Tuple m, (occ A).indicator (fun _ => w A) ω
  have hm : Measurable S := Measurable.tsum fun A => measurable_const.indicator (meas_occ A)
  unfold exposureG normalizedCycleSum
  refine congrArg (fun x : ℝ≥0∞ => x.toReal / exposureUnit L β (.cycle m) a) ?_
  trans ∫⁻ ω, S ω ∂percolationMeasure L β
  · rw [← (measurePreserving_eval (fun _ : Option (Fin (2*m)) => percolationMeasure L β)
      none).lintegral_comp hm]
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    erw [Auxiliary164.label_identity L (.cycle m) a _ A (fun _ => 1), mul_one, Set.indicator_apply]
    congr 1
  · unfold cycleSum rootBracket
    apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    have hs : S ω = ∑' A : {A : Tuple m // ω ∈ occ A}, w A.val := by
      erw [tsum_subtype {A : Tuple m | ω ∈ occ A} w]
      exact tsum_congr fun A => by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hs, ← (castTuple m ω hw).tsum_eq, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun A => ?_
    have h0 : (A.val 0 : Set (Fin 6 → ℤ)) = cluster ω 0 := ((occ_iff ω A.val).mp A.2).2.2
    change w A.val = cycleWeight L (fun i => A.val i) *
      (∏ i, ((A.val i : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ a i) * _
    simp only [w, ← h0, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]

/-- The occupied positions provide one factor each. The excess degree counts doubles. -/
lemma mark_product {r : ℕ} (l : List (Fin r)) (h : l.length ≤ l.toFinset.card + 1) :
    (∀ i, markVector l i ≤ 2) ∧
    ∀ x : ℝ, (∏ i, if markVector l i = 0 then 1 else
      if markVector l i = 1 then x else x + 2 * x ^ 2) =
        x ^ l.toFinset.card * (1 + 2 * x) ^ (l.length - l.toFinset.card) := by
  let b (i : Fin r) : ℕ := if i ∈ l.toFinset then 1 else 0
  let d (i : Fin r) := markVector l i - b i
  have hb : ∑ i, b i = l.toFinset.card := by
    simp only [b, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp
  have hd (i) : d i + b i = markVector l i := by
    apply Nat.sub_add_cancel
    by_cases hi : i ∈ l
    · simp [b, hi, markVector]
    · simp [b, hi]
  have hs : (∑ i, d i) + l.toFinset.card = l.length := by
    rw [← hb, ← Finset.sum_add_distrib]
    simp_rw [hd, sum_markVector]
  have hd' (i) : d i ≤ 1 := by
    have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have ha (i) : markVector l i ≤ 2 := by
    have hb' : b i ≤ 1 := by unfold b; split <;> decide
    have := hd' i
    rw [← hd]
    omega
  refine ⟨ha, fun x => ?_⟩
  have hsum : ∑ i, d i = l.length - l.toFinset.card := by omega
  rw [← hsum, ← hb, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ l
  · have hp : 0 < markVector l i := List.count_pos_iff.mpr hi
    have : markVector l i = 1 ∨ markVector l i = 2 := by have := ha i; omega
    rcases this with he | he <;> simp [d, b, hi, he]; ring
  · have he : markVector l i = 0 := List.count_eq_zero.mpr hi
    simp [d, b, hi, he]

/-- Integrate the power corresponding to a cycle with two single marks. -/
lemma power_integral {r : ℕ} (hr : 2 ≤ r) :
    Integrable (fun z => profilePsi z ^ (r + 2)) omegaMeasure ∧
    (∫ z, profilePsi z ^ (r + 2) ∂omegaMeasure) = cycleConst r := by
  obtain ⟨hi, he⟩ := Auxiliary861.psi_pow_integral (n := r + 2) (by omega)
  refine ⟨hi, he.trans ?_⟩
  unfold cycleConst
  push_cast
  ring

lemma double_integral {r : ℕ} (hr : 2 ≤ r) :
    (∫ z, profilePsi z ^ (r + 2) * (1 + 2 * profilePsi z) ∂omegaMeasure) =
      cycleConst r + 2 * cycleConst (r + 1) := by
  obtain ⟨h₁, v₁⟩ := power_integral hr
  obtain ⟨h₂, v₂⟩ := power_integral (r := r+1) (by omega)
  have h (x : ℝ) : x ^ (r+2) * (1 + 2*x) = x ^ (r+2) + 2*x ^ (r+1+2) := by ring
  simp_rw [h]
  rw [integral_add h₁ (h₂.const_mul 2), integral_const_mul, v₁, v₂]

omit [NeZero m] in
/-- Read the even and odd entries as adjacent pairs. -/
lemma paired (a : Fin (2*m) → ℕ) (h : ∀ i, a i ≤ 2) :
    ∃ u v : Fin m → ℕ,
    (∀ i : Fin (2*m), (if (ContactGraph.cycle m).odd i then v ⟨i.val / 2, by omega⟩
      else u ⟨i.val / 2, by omega⟩) = a i) ∧
    (∑ j, (u j + v j)) = ∑ i, a i ∧
    (∀ j, u j ≤ 2 ∧ v j ≤ 2) ∧
    ∀ f : ℕ → ℝ, (∏ j, f (u j) * f (v j)) = ∏ i, f (a i) := by
  let e : Fin m × Fin 2 ≃ Fin (2*m) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  refine ⟨fun j => a (e (j, 0)), fun j => a (e (j, 1)), ?_⟩
  refine ⟨?_, ?_, fun j => ⟨h _, h _⟩, ?_⟩
  · intro i
    change (if (i.val % 2 == 1) then _ else _) = _
    split <;> rename_i hi <;> simp only [beq_iff_eq] at hi <;> apply congrArg a <;> apply Fin.ext
    · change 1 + 2 * (i.val / 2) = i.val
      omega
    · change 0 + 2 * (i.val / 2) = i.val
      omega
  · rw [← e.sum_comp a, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  · intro f
    rw [← e.prod_comp (fun i => f (a i)), Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two]

/-- Evaluate the four profiles using the support size of the list of marks. -/
lemma values {r : ℕ} [NeZero r] (hr : 2700 ≤ r) {E : ℝ}
    (h : ∀ l : List (Fin r), 2 ≤ l.length → l.length ≤ 3 → l.length ≤ l.toFinset.card + 1 →
      |normalizedCycleSum L β r (markVector l) -
        ∫ z, profilePsi z ^ (r + l.toFinset.card) *
          (1 + 2 * profilePsi z) ^ (l.length - l.toFinset.card) ∂omegaMeasure| ≤ E) :
    (∀ i : Fin r, i ≠ 0 → |normalizedCycleSum L β r (markVector [0, i]) - cycleConst r| ≤ E) ∧
    (∀ f : Fin 3 → Fin r, 2 ≤ (Finset.univ.image f).card →
      |normalizedCycleSum L β r (markVector (List.ofFn f)) -
        (if Function.Injective f then threeMarkConstDistinct r else threeMarkConstDoubled r)| ≤ E) ∧
    |normalizedCycleSum L β r (markVector [0, 0]) -
      (cycleConst (r - 1) + 2 * cycleConst r)| ≤ E := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hc : ([0, i] : List (Fin r)).toFinset.card = 2 := by simp [Ne.symm hi]
    have ht := h [0, i] (by simp) (by simp) (by rw [hc]; simp)
    simpa only [hc, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
      pow_zero, mul_one, (power_integral (r := r) (by omega)).2] using ht
  · intro f hf
    have him : (List.ofFn f).toFinset = Finset.univ.image f := by
      ext i
      simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
    have hn : (List.ofFn f).length = 3 := List.length_ofFn
    have ht := h (List.ofFn f) (by rw [hn]; decide) hn.le (by rw [hn, him]; omega)
    rw [hn, him] at ht
    have hinj : (Finset.univ.image f).card = 3 ↔ Function.Injective f := by
      simpa using (Finset.card_image_iff (s := Finset.univ) (f := f))
    split
    · rename_i hi
      rw [hinj.mpr hi] at ht
      simpa only [Nat.sub_self, pow_zero, mul_one, threeMarkConstDistinct,
        show r + 3 = r + 1 + 2 by omega, (power_integral (r := r+1) (by omega)).2] using ht
    · rename_i hi
      have hc : (Finset.univ.image f).card = 2 := by
        have := Finset.card_image_le (s := Finset.univ) (f := f)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        have hne := mt hinj.mp hi
        omega
      rw [hc] at ht
      simpa only [show 3 - 2 = 1 by decide, pow_one, threeMarkConstDoubled,
        double_integral (r := r) (by omega)] using ht
  · have hc : ([0, 0] : List (Fin r)).toFinset.card = 1 := by simp
    have ht := h [0, 0] (by simp) (by simp) (by rw [hc]; simp)
    rw [hc, show ([0, 0] : List (Fin r)).length = 2 from rfl] at ht
    have he := double_integral (r := r - 1) (by omega)
    rw [show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega] at he
    simpa only [show 2 - 1 = 1 by decide, pow_one, he] using ht

lemma combine {x y z d C D c : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hxy : |x - y| ≤ C * d ^ c) (hyz : |y - z| ≤ D * d ^ (0.000002 : ℝ)) :
    |x - z| ≤ (C + D) * d ^ min c (0.000002 : ℝ) := by
  rw [add_mul]
  refine (abs_sub_le x y z).trans (add_le_add (hxy.trans ?_) (hyz.trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd' (min_le_left _ _)) hC.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd' (min_le_right _ _)) hD.le

end Auxiliary2986.ScalarCycleTopRankValues

open Auxiliary2986.ScalarCycleTopRankValues

set_option linter.unusedVariables false in
/-- Use the catalogue at the singleton half-rank and the marked trace with profile order at least one,
including doubled marks. -/
theorem scalar_cycle_top_rank_values_alt_of_inputs
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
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
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        |c₂ β R 0 - (cycleConst (R - 1) + 2 * cycleConst R)| ≤ C * lam ^ c := by
  obtain ⟨m, hm⟩ := hReven
  rw [← two_mul] at hm
  subst R
  have : NeZero m := ⟨by omega⟩
  obtain ⟨γ, hγ, _, hcat⟩ := h_finite_decorated_cycle_catalogue_bounds {m}
    (by simpa using hR) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, cat⟩ := hcat γ hγ le_rfl
  refine ⟨min c (0.000002 : ℝ), lt_min hc (by norm_num), ?_⟩
  intro M
  obtain ⟨t, ht, catM⟩ := cat M
  obtain ⟨s, hs, traceM⟩ := h_alternating_marked_trace_profiles m inferInstance
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min t s, lt_min ht hs, ?_⟩
  intro τ hτ hτ' Klook p rc rm rt Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cc cp ct cv cs cr csp cen hp
  obtain ⟨C, hC, N, H⟩ := catM τ hτ (le_min_iff.mp hτ').1 Klook p rc rm rt Re ae radius
    threshold cut CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr csp cen hp
  obtain ⟨D, hD, N', F⟩ := traceM τ hτ (le_min_iff.mp hτ').2 Klook p rc rm rt Re ae radius
    threshold cut CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr csp cen hp
  refine ⟨C + D, add_pos hC hD, max (max N N') (max 1 ⌈c₀⁻¹ / 1⌉₊), ?_⟩
  intro L hL T hist β hb hs₀ hT
  simp only [max_le_iff] at hL
  obtain ⟨hl, hl'⟩ := Auxiliary154.small_coupling hL.2.1 hist.1 one_pos hL.2.2 hb hs₀ hT
  simp only [Real.toNNReal_coe]
  apply values hR
  intro l hn hn' hq
  obtain ⟨ha, hprod⟩ := mark_product l hq
  have hsum := sum_markVector l
  obtain ⟨u, v, hdeg, huv, hu, hpair⟩ := paired (markVector l) ha
  have h4 : (∑ i, markVector l i) ≤ 4 := by omega
  obtain ⟨_, _, _, _, _, hlo, hup⟩ := H L hL.1.1 T hist β hb hs₀ hT m (by simp)
    (markVector l) ha (hn.trans hsum.ge) h4
  have hupp := hup 0 ⟨Fin.elim0, fun j => Fin.elim0 j⟩ (by decide)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => 1) (fun _ _ => le_rfl)
  simp only [mul_one] at hupp
  rw [← genuine hb]
  refine combine hl hl' hC hD (y := exposureIe L β (.cycle m) (0 : Fin (2*m))
    (markVector l) (fun _ _ _ _ => 1)) ?_ ?_
  · exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hupp, sub_le_comm.mp hlo⟩
  · have hn4 := huv.trans_le h4
    have hrank : 4 * (∑ j, (u j + v j)) + 1408 ≤ 2 * m := by omega
    have htrace := ((F L hL.1.2 T hist β hb hs₀ hT).1 u v ∅ (fun _ _ => 1)
      hu hn4 hrank (by simp) (by simp) (fun _ _ => le_rfl) (by simp)
      0 (fun _ _ => 1) le_rfl (by simp) (by simp)).2.2.2.1
    have model (x : ℝ) :
        let f := fun k : ℕ => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        x ^ (2*m) * (∏ j, f (u j) * f (v j)) =
          x ^ (2*m + l.toFinset.card) * (1 + 2 * x) ^ (l.length - l.toFinset.card) := by
      intro f
      rw [hpair f]
      unfold f
      rw [hprod, pow_add, mul_assoc]
    simp only [alternatingCycleMeasure, ENNReal.coe_one, ite_self, Finset.prod_const_one,
      mul_one, zero_add, model] at htrace
    erw [← funext hdeg]
    exact htrace

end Z6
