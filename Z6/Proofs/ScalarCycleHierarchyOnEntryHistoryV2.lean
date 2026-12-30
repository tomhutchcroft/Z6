module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.VolumeMarkedPathMarkedDerivative

/-!
# Scalar cycle hierarchy on the entry history

The four stopped-interval inputs are not needed: on the half-entry interval the corresponding
estimates are supplied by (H5). Use the fixed-rank approximations to bound the coefficient
perturbations uniformly, even for large crude-bound exponents.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary409

private theorem normalize_rotate {r L : ℕ} [NeZero r] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) (j : Fin r) :
    normalizedCycleSum L β r a = normalizedCycleSum L β r (a ∘ Auxiliary155.rotate j) := by
  have hs : ∑ i, (a ∘ Auxiliary155.rotate j) i = ∑ i, a i := Equiv.sum_comp _ _
  have hm := Auxiliary155.mass_rotate L β j (Auxiliary155.markedWeight L a)
    (Auxiliary155.markedWeight L (a ∘ Auxiliary155.rotate j))
    (fun z A => Auxiliary155.markedWeight_shift L a A z) (Auxiliary155.markedWeight_rotate j L a)
  rw [normalizedCycleSum, normalizedCycleSum, hs, Auxiliary890.cyc_mass hβ, Auxiliary890.cyc_mass hβ, hm]

/-- The lower source of a doubled mark is a rooted two-mark value after rotation. -/
private theorem lower_source {r L : ℕ} [NeZero r] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (hn : ¬ Function.Injective m) :
    ∃ i : Fin r, i ≠ 0 ∧
      normalizedCycleSum L β r (fun j => if 0 < markVector (List.ofFn m) j then 1 else 0) =
        normalizedCycleSum L β r (markVector [0, i]) := by
  have hc : (Finset.univ.image m).card = 2 := by
    have hle := Finset.card_image_le (s := Finset.univ) (f := m)
    have hne : (Finset.univ.image m).card ≠ (Finset.univ : Finset (Fin 3)).card := by
      intro he
      exact hn (fun _ _ h => Finset.card_image_iff.mp he (Finset.mem_univ _)
        (Finset.mem_univ _) h)
    rw [Finset.card_univ, Fintype.card_fin] at hle hne
    omega
  obtain ⟨j, k, hjk, he⟩ := Finset.card_eq_two.mp hc
  let e := Auxiliary155.rotate j
  have he0 : e 0 = j := by simp [e, Auxiliary155.rotate]
  have hi : e.symm k ≠ 0 := fun h => hjk (he0.symm.trans (e.symm_apply_eq.mp h).symm)
  refine ⟨e.symm k, hi, ?_⟩
  rw [normalize_rotate hβ _ j]
  congr 1
  funext x
  have hx : 0 < markVector (List.ofFn m) (e x) ↔ x = 0 ∨ x = e.symm k := by
    have hmem : e x ∈ Finset.univ.image m ↔ ∃ i, m i = e x := by simp
    rw [markVector, List.count_pos_iff, List.mem_ofFn, ← hmem, he]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← he0, e.injective.eq_iff,
      Equiv.eq_symm_apply]
  change (if 0 < markVector (List.ofFn m) (e x) then 1 else 0) = _
  rw [if_congr hx rfl rfl]
  by_cases hx0 : x = 0
  · subst x
    simp [markVector, hi]
  by_cases hxk : x = e.symm k
  · subst x
    simp [markVector, hi.symm]
  simp [markVector, hx0, hxk, Ne.symm hx0, Ne.symm hxk]

private theorem abs_of_approx {x y C B j c : ℝ} (h : |x - y| ≤ C * j ^ c)
    (hy : |y| ≤ B) (hC : 0 < C) (hj : 0 < j) (hj1 : j ≤ 1) (hc : 0 < c) :
    |x| ≤ C + B := by
  calc
    |x| = |x - y + y| := by rw [sub_add_cancel]
    _ ≤ |x - y| + |y| := abs_add_le _ _
    _ ≤ C + B := add_le_add (h.trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one hj.le hj1 hc.le))) hy

/-- Remove the damping perturbations and the perturbation of the lower source. -/
private theorem joint_error {d f a b x y p q z t v E B : ℝ} {P : Prop} [Decidable P]
    (ht : |t| ≤ E) (hv : |v| ≤ E) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hz : ¬P → |z| ≤ B)
    (h₂ : |d + (a + t) * x - p| ≤ E)
    (h₃ : |f + (b + t + v) * y - (q + if P then 0 else (1 + v / 3) * z)| ≤ E) :
    |d + a * x - p| + |f + b * y - (q + if P then 0 else z)| ≤ (2 + 4 * B) * E := by
  have hE := (abs_nonneg _).trans ht
  have hB := (abs_nonneg _).trans hx
  have prod {s w : ℝ} (hs : |s| ≤ E) (hw : |w| ≤ B) : |s * w| ≤ E * B := by
    rw [abs_mul]
    exact mul_le_mul hs hw (abs_nonneg _) hE
  have hlow : |(if P then 0 else (1 + v / 3) * z) - (if P then 0 else z)| ≤ E * B := by
    by_cases h : P
    · simpa only [ite_eq_left h, sub_self, abs_zero] using mul_nonneg hE hB
    rw [ite_eq_right h, ite_eq_right h, show (1 + v / 3) * z - z = v * z / 3 by ring, abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [prod hv (hz h), mul_nonneg hE hB]
  have h2 : |d + a * x - p| ≤ E + E * B := by
    rw [show d + a * x - p = d + (a + t) * x - p - t * x by ring]
    exact (abs_sub _ _).trans (add_le_add h₂ (prod ht hx))
  have h3 : |f + b * y - (q + if P then 0 else z)| ≤ E + E * B + E * B + E * B := by
    rw [show f + b * y - (q + if P then 0 else z) =
      f + (b + t + v) * y - (q + if P then 0 else (1 + v / 3) * z) - t * y - v * y +
        ((if P then 0 else (1 + v / 3) * z) - (if P then 0 else z)) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add h₃ (prod ht hy))) (prod hv hy))) hlow)
  exact (add_le_add h2 h3).trans_eq (by ring)

private theorem comparison {c₀ ce Ce B ν : ℝ} (hc₀ : 0 < c₀) (hce : 0 < ce) (hCe : 0 < Ce)
    (hB : 0 ≤ B) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ j lam : ℝ, 0 < j → j ≤ 1 → c₀ * j ≤ lam → lam ≤ c₀⁻¹ * j →
      let E := Ce * j ^ (min ce 1)
      Ce * j ≤ C * lam ∧
      Ce * j ≤ E ∧ Ce * j ^ ce ≤ E ∧ E ≤ C * lam ^ (min ce 1) ∧
      (2 + 4 * B) * E ≤ C * lam ^ (min ce 1) ∧
      Ce * j ^ (-ν) + Ce * j ^ (-ν) ≤ C * lam ^ (-ν) := by
  let c := min ce 1
  have hc : 0 < c := lt_min hce one_pos
  let C := max (Ce * c₀⁻¹) (max ((2 + 4 * B) * Ce * (c₀⁻¹) ^ c) (2 * Ce * c₀ ^ (-ν)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro j lam hj hj1 hlo hhi E
  have hlam := (mul_pos hc₀ hj).trans_le hlo
  have hjl : j ≤ c₀⁻¹ * lam := (le_inv_mul_iff₀ hc₀).mpr hlo
  have h₁ : Ce * j ≤ C * lam := calc
    Ce * j ≤ Ce * (c₀⁻¹ * lam) := mul_le_mul_of_nonneg_left hjl hCe.le
    _ ≤ C * lam := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le
  have h₂ : Ce * j ≤ E := by
    have h := Real.rpow_le_rpow_of_exponent_ge hj hj1 (min_le_right ce 1)
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left h hCe.le
  have h₃ : Ce * j ^ ce ≤ E := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hj hj1 (min_le_left ce 1)) hCe.le
  have h₄ : (2 + 4 * B) * E ≤ C * lam ^ c := by
    have h : j ^ c ≤ (c₀⁻¹) ^ c * lam ^ c := by
      rw [← Real.mul_rpow (by positivity) hlam.le]
      exact Real.rpow_le_rpow hj.le hjl hc.le
    calc
      _ = (2 + 4 * B) * Ce * j ^ c := (mul_assoc _ _ _).symm
      _ ≤ (2 + 4 * B) * Ce * ((c₀⁻¹) ^ c * lam ^ c) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ C * lam ^ c := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)
  have hE : 0 ≤ E := mul_nonneg hCe.le (Real.rpow_nonneg hj.le _)
  refine ⟨h₁, h₂, h₃, (le_mul_of_one_le_left hE (show 1 ≤ 2 + 4 * B by linarith only [hB])).trans h₄,
    h₄, ?_⟩
  have hn : j ^ (-ν) ≤ c₀ ^ (-ν) * lam ^ (-ν) := by
    rw [← Real.mul_rpow hc₀.le hlam.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hlam)
      ((le_inv_mul_iff₀ hc₀).mp hhi) (neg_nonpos.mpr hν.le)
  calc
    _ = 2 * Ce * j ^ (-ν) := by ring
    _ ≤ 2 * Ce * (c₀ ^ (-ν) * lam ^ (-ν)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ C * lam ^ (-ν) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (by positivity)

private theorem constants (R : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ≤ R, |cycleConst r| ≤ D ∧
      ∀ m : Fin 3 → Fin r,
        |if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r| ≤ D := by
  let f := fun r => |cycleConst r| + |threeMarkConstDistinct r| + |threeMarkConstDoubled r|
  have hf (r : ℕ) : 0 ≤ f r := by unfold f; positivity
  refine ⟨∑ r ∈ Finset.range (R + 1), f r, Finset.sum_nonneg (fun r _ => hf r), ?_⟩
  intro r hr
  have h := Finset.single_le_sum (f := f) (fun i _ => hf i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  unfold f at h
  have ha := abs_nonneg (cycleConst r)
  have hb := abs_nonneg (threeMarkConstDistinct r)
  have hd := abs_nonneg (threeMarkConstDoubled r)
  refine ⟨by linarith only [h, hb, hd], fun m => ?_⟩
  split <;> linarith only [h, ha, hb, hd]

end Auxiliary409

theorem scalar_cycle_hierarchy_on_entry_history_of_inputs_v2
    (h_marked_cycle_generator_with_remainder : ∀ (R : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))) ∧
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
        ∀ i : Fin r, i ≠ 0 →
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |E L β r (markVector [0, i])| / (flowG L β * chiReal L β * cycleUnitU L β r) +
            |E L β r (markVector (List.ofFn m))| /
              (flowG L β * chiReal L β * cycleUnitU L β r * zetaReal L β) ≤
            Cerror * flowLambda L β ^ (2 * c))
    (h_scalar_two_mark_cycle_normalized_hierarchy : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
            (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
        |θ r| ≤ C * lam ∧
        (∀ i : Fin r, i ≠ 0 →
          DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧ |e₂ β r i| ≤ C * lam ^ c) ∧
        ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1))
    (h_scalar_cycle_top_rank_values : ∀ (R : ℕ) (_inst : NeZero R) (_hR : 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_fixed_rank_crude_cycle_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (ν : ℝ) (_hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
          (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-ν))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (ν : ℝ) (hν : 0 < ν) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
            c₂ β r i + c₃ β r m ≤ C * lam ^ (-ν) := by
  -- On this earlier window the corresponding estimates are supplied by (H5).
  have _ := h_marked_cycle_generator_with_remainder
  have _ := h_scalar_two_mark_cycle_normalized_hierarchy
  have _ := h_scalar_cycle_top_rank_values
  have _ := h_fixed_rank_crude_cycle_bound
  have _ := hδ
  have _ := hc₀1
  refine ⟨fun ce => min ce 1, fun _ h => lt_min h one_pos, fun M => ⟨1, one_pos, ?_⟩⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst ce Ce hce hCe
  obtain ⟨D, hD, hbound⟩ := Auxiliary409.constants R
  obtain ⟨C, hC, hcomp⟩ := Auxiliary409.comparison hc₀ hce hCe (add_nonneg hCe.le hD) hν
  refine ⟨C, hC, 1, ?_⟩
  intro L hL T hstand hearly _ β hβ hstart hend lam θ c₂ c₃ target e₂ e₃
  have hj := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 := by
    unfold entryJ
    exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL)
  obtain ⟨-, hlo, hhi, -⟩ := hstand.1.2 β hβ hstart hend.le
  obtain ⟨hθC, hjE, hceE, hEC, hErr, hCrude⟩ := hcomp _ _ hj hj1 hlo hhi
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hsys := hearly β hβ (by linarith only [hs0, hstart]) hend.le
  unfold F20b.EarlyCycleSystem at hsys
  dsimp only at hsys
  obtain ⟨huv, hsys⟩ := hsys
  have hpow := hceE.trans hEC
  obtain ⟨-, htop, h₂, h₃⟩ := hsys R (by omega) le_rfl
  refine ⟨?_, ?_, (htop hR hReven).2.trans hpow, ?_⟩
  · intro i hi
    have h := (h₂ i hi).2.2.2.2.2.1
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h.trans hpow)
  · intro m hm
    exact (h₃ m hm).2.2.2.2.trans hpow
  intro r _ hr hrR
  obtain ⟨ht, -, htwo, hthree⟩ := hsys r hr hrR
  refine ⟨ht.trans hθC, ?_⟩
  intro i hi m hm
  obtain ⟨-, hd₂, -, herr₂, hc₂, _, -⟩ := htwo i hi
  obtain ⟨-, hd₃, herr₃, hc₃, hval₃⟩ := hthree m hm
  refine ⟨hd₂, hd₃, ?_, ?_⟩
  · have hx (k : Fin r) (hk : k ≠ 0) : |c₂ β r k| ≤ Ce + D := by
      have ha := (htwo k hk).2.2.2.2.2.1
      exact Auxiliary409.abs_of_approx ((le_add_of_nonneg_right (abs_nonneg _)).trans ha)
        (hbound r hrR).1 hCe hj hj1 hce
    have hy := Auxiliary409.abs_of_approx hval₃ ((hbound r hrR).2 m) hCe hj hj1 hce
    have hz : ¬ Function.Injective m →
        |normalizedCycleSum L β r
          (fun j => if 0 < markVector (List.ofFn m) j then 1 else 0)| ≤ Ce + D := by
      intro hn
      obtain ⟨k, hk, he⟩ := Auxiliary409.lower_source hβ m hm hn
      rw [he]
      simpa only [c₂, Real.toNNReal_coe] using hx k hk
    have hv : |vRate L β| ≤ Ce * entryJ L := (le_add_of_nonneg_left (abs_nonneg _)).trans huv
    have h := Auxiliary409.joint_error (ht.trans hjE) (hv.trans hjE) (hx i hi) hy hz
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (herr₂.trans hceE)) (herr₃.trans hceE)
    simpa only [e₂, e₃, c₂, c₃, Real.toNNReal_coe] using h.trans hErr
  · exact (add_le_add ((le_abs_self _).trans ((le_add_of_nonneg_right
      (abs_nonneg _)).trans hc₂)) ((le_abs_self _).trans hc₃)).trans hCrude

end Z6
