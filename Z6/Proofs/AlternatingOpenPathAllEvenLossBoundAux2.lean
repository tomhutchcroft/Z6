module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.CovarianceSign
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Evolution.FutureVolumeExteriorFormulaAux

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

namespace Auxiliary2982

namespace AlternatingOpenPathAllEvenLossBound

theorem boundary_rpow_le {n : ℕ} {d G k B : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hk : 0 < k) (hB : 0 ≤ B)
    (hG : k * d ^ (0.287 : ℝ) ≤ G) :
    let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
    let c := min (Γ / 32) (2e-5 / 4)
    B * d ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G ≤
      B / Real.sqrt k * d ^ c := by
  dsimp only
  let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  let c := min (Γ / 32) (2e-5 / 4)
  let q : ℝ := 1 - (30 * (n : ℝ) + 35) * Γ
  change B * d ^ q / Real.sqrt G ≤ B / Real.sqrt k * d ^ c
  have hΓ : (30 * (n : ℝ) + 35) * Γ ≤ 35 / 1000 := by
    dsimp [Γ]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : c ≤ q - 0.1435 := by
    have hc' : c ≤ (2e-5 / 4 : ℝ) := min_le_right _ _
    dsimp [q]
    linarith
  have hden : Real.sqrt k * d ^ (0.1435 : ℝ) ≤ Real.sqrt G := by
    have h := Real.sqrt_le_sqrt hG
    rwa [Real.sqrt_mul hk.le, Real.sqrt_eq_rpow (d ^ (0.287 : ℝ)),
      ← Real.rpow_mul hd.le, show (0.287 : ℝ) * (1 / 2) = 0.1435 by norm_num] at h
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  calc
    _ ≤ B * d ^ q / (Real.sqrt k * d ^ (0.1435 : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg hB (Real.rpow_nonneg hd.le _))
        (mul_pos hs (Real.rpow_pos_of_pos hd _)) hden
    _ = B / Real.sqrt k * d ^ (q - 0.1435) := by
      rw [Real.rpow_sub hd q 0.1435]
      generalize d ^ q = x
      generalize d ^ (0.1435 : ℝ) = y
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hc) (div_nonneg hB hs.le)

theorem path_genuine_cut_colour (L : ℕ) (β : ℝ≥0) (n : ℕ) (b : Bool)
    (root : Fin (n + 1)) (a : Fin (n + 1) → ℕ) (γ : ℝ) :
    exposureG L β (ContactGraph.path n b) root a
        (withCutoff L β (ContactGraph.path n b) a γ fun _ _ _ _ => 1) =
      exposureG L β (ContactGraph.path n false) root a
        (withCutoff L β (ContactGraph.path n false) a γ fun _ _ _ _ => 1) := rfl

theorem volume_finset (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    normalizedVolume L β (A : Set (Fin 6 → ℤ)) = (A.card : ℝ) / zetaReal L β := by
  simp [normalizedVolume]

theorem cutoff_of_nonempty {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {γ : ℝ}
    (hζ : 0 < zetaReal L β) (hγ : flowLambda L β ^ γ ≤ (zetaReal L β)⁻¹)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (hA : ∀ i, (A i).Nonempty) :
    cutoffWeight L β g γ A = 1 := by
  unfold cutoffWeight
  refine Finset.prod_eq_one fun i _ => ite_eq_left (hγ.trans ?_)
  rw [volume_finset, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_pos.2 (hA i))) hζ.le

theorem cluster_nonempty {ω : Bond → Bool} {A : Finset (Fin 6 → ℤ)}
    (hA : (A : Set (Fin 6 → ℤ)) ∈ clusters ω) : A.Nonempty := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨x, ?_⟩
  change x ∈ (A : Set (Fin 6 → ℤ))
  rw [← hx]
  exact mem_cluster_self ω x

theorem off_nonempty {U A : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (hA : (A : Set (Fin 6 → ℤ)) ∈ clustersOff U ω) : A.Nonempty := by
  obtain ⟨x, _, hx⟩ := hA
  refine ⟨x, ?_⟩
  change x ∈ (A : Set (Fin 6 → ℤ))
  rw [hx]
  exact mem_cluster_self (closeAt U ω) x

theorem uncut_sum {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    {a : Fin g.n → ℕ}
    {law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop}
    {η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool}
    (h : ∀ ω A, law ω A → ∀ i, (A i).Nonempty)
    {γ : ℝ} (hζ : 0 < zetaReal L β) (hγ : flowLambda L β ^ γ ≤ (zetaReal L β)⁻¹) :
    exposureSum L β g root law η a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      exposureSum L β g root law η a (fun _ _ _ _ => 1) := by
  unfold exposureSum
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  split_ifs with ha
  · congr 1
    simp [labelledWeight, withCutoff, cutoff_of_nonempty hζ hγ A (h ω A ha.1)]
  · rfl

theorem uncut_Iall {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    {a : Fin g.n → ℕ} {γ : ℝ} (hζ : 0 < zetaReal L β)
    (hγ : flowLambda L β ^ γ ≤ (zetaReal L β)⁻¹) :
    exposureIall L β g root a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      exposureIall L β g root a (fun _ _ _ _ => 1) := by
  unfold exposureIall
  rw [uncut_sum (fun _ _ h i => ?_) hζ hγ]
  cases hi : g.odd i
  · exact cluster_nonempty (h.1 i hi)
  · exact off_nonempty (h.2 i hi)

theorem uncut_Ie {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    {a : Fin g.n → ℕ} {γ : ℝ} (hζ : 0 < zetaReal L β)
    (hγ : flowLambda L β ^ γ ≤ (zetaReal L β)⁻¹) :
    exposureIe L β g root a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      exposureIe L β g root a (fun _ _ _ _ => 1) := by
  unfold exposureIe
  rw [uncut_sum (fun _ _ h i => ?_) hζ hγ]
  cases hi : g.odd i
  · exact cluster_nonempty (h.1 i hi)
  · exact off_nonempty (h.2 i hi)

theorem shared_boundary_nonneg (L : ℕ) (g : ContactGraph) (A : (Fin g.n → Finset (Fin 6 → ℤ))) :
    0 ≤ sharedBoundary L g A := by
  let even := g.parityClass false
  have hfin (i : Fin g.n) := (Auxiliary57.mergeRate_lt_top L (A i) (g.oddUnion A)).ne
  have hle : mergeRate L (g.evenUnion A) (g.oddUnion A) ≤
      ∑ i ∈ even, mergeRate L (A i) (g.oddUnion A) := by
    let w := fun x : (Fin 6 → ℤ) => ∑' y : (↑(g.oddUnion A) : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (interaction L ((y : (Fin 6 → ℤ)) - x))
    change (∑' x : (↑(g.evenUnion A) : Set (Fin 6 → ℤ)), w x) ≤
      ∑ i ∈ even, ∑' x : (↑(A i) : Set (Fin 6 → ℤ)), w x
    have he : (↑(g.evenUnion A) : Set (Fin 6 → ℤ)) = ⋃ i ∈ even, (↑(A i) : Set (Fin 6 → ℤ)) := by
      ext x
      simp [ContactGraph.evenUnion, even, ContactGraph.parityClass]
    rw [he]
    exact tsum_biUnion_le w even _
  have hf : (∑ i ∈ even, mergeRate L (A i) (g.oddUnion A)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hfin i
  unfold sharedBoundary
  exact sub_nonneg.mpr (ENNReal.toReal_mono hf hle)

theorem labelled_shape_weight {g : ContactGraph} {a : Fin g.n → ℕ}
    (L : ℕ) (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (t : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    labelledWeight L g a (fun _ C _ _ => t C) η A =
      labelledWeight L g a (fun _ _ _ _ => 1) (fun _ _ => false) A * t A := by
  simp only [labelledWeight, mul_one, ENNReal.tsum_mul_right]

theorem raw_shape_weights_add {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    {a : Fin g.n → ℕ}
    {law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop}
    {η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      Fin g.n → Bond → Bool}
    (hLaw : ∀ A, MeasurableSet {ω | law ω A})
    (t s : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g root law η a (fun _ A _ _ => t A + s A) =
      exposureSum L β g root law η a (fun _ A _ _ => t A) +
      exposureSum L β g root law η a (fun _ A _ _ => s A) := by
  classical
  let p (A : Fin g.n → Finset (Fin 6 → ℤ)) :=
    {ω | law ω A ∧ (0 : Fin 6 → ℤ) ∈ A root}
  have hp (A : Fin g.n → Finset (Fin 6 → ℤ)) : MeasurableSet (p A) :=
    (hLaw A).inter (MeasurableSet.const _)
  let v (r : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) A :=
    (p A).indicator fun _ =>
      labelledWeight L g a (fun _ _ _ _ => 1) (fun _ _ => false) A * r A / ((A root).card : ℝ≥0∞)
  have eqRaw (r : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
      exposureSum L β g root law η a (fun _ A _ _ => r A) =
        ∫⁻ ω, ∑' A, v r A ω ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
    unfold exposureSum
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    rw [labelled_shape_weight]
    by_cases h : ω ∈ p A
    · simp [v, Set.indicator_of_mem h, show law ω A ∧ 0 ∈ A root from h]
    · simp [v, Set.indicator_of_notMem h, show ¬(law ω A ∧ 0 ∈ A root) from h]
  rw [eqRaw, eqRaw, eqRaw, ← lintegral_add_left (Measurable.tsum
    fun A => measurable_const.indicator (hp A))]
  refine lintegral_congr fun ω => ?_
  rw [← tsum_add]
  refine tsum_congr fun A => ?_
  by_cases h : ω ∈ p A
  · simp [v, Set.indicator_of_mem h, mul_add, ENNReal.add_div]
  · simp [v, Set.indicator_of_notMem h]

theorem cluster_event_measurable (A : Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | (A : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
  change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = (A : Set (Fin 6 → ℤ))}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x A

theorem off_event_measurable (U A : Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | (A : Set (Fin 6 → ℤ)) ∈ clustersOff U ω} := by
  change MeasurableSet {ω : Bond → Bool | ∃ x, x ∉ U ∧ (A : Set (Fin 6 → ℤ)) = cluster (closeAt U ω) x}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun x => ?_
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  simp_rw [eq_comm (a := (A : Set (Fin 6 → ℤ)))]
  exact (measurableSet_cluster_eq x A).preimage (measurable_closeAt U)

theorem boundary_split {g : ContactGraph} {a : Fin g.n → ℕ}
    (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (γ : ℝ) (hunit : 0 ≤ exposureUnit L β g a) :
    let F : LabelledTest g a := withCutoff L β g a γ (fun _ _ _ _ => 1)
    exposureJo L β g root a F ≤
      exposureJo L β g root a
        (fun η A ℓ v => F η A ℓ v * ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) +
        boundaryError L β g root a γ := by
  let law := fun (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
    (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
    (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
    ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i))
  let η (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) : Bond → Bool := if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))
  let r (A : Fin g.n → Finset (Fin 6 → ℤ)) := Real.exp (-(β : ℝ) * sharedBoundary L g A)
  let t A := cutoffWeight L β g γ A * ENNReal.ofReal (r A)
  let s A := cutoffWeight L β g γ A * ENNReal.ofReal (1 - r A)
  let raw (w : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :=
    exposureSum L β g root law η a (fun _ A _ _ => w A)
  have hLaw (A : Fin g.n → Finset (Fin 6 → ℤ)) : MeasurableSet {ω | law ω A} := by
    have he (i : Fin g.n) :
        MeasurableSet {ω : Option (Fin g.n) → Bond → Bool |
          g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i))} := by
      by_cases h : g.odd i = false
      · simp only [h, true_implies]
        exact (off_event_measurable (g.oddUnion A) (A i)).preimage
          (measurable_pi_apply (some i))
      · simp [h]
    have ho (i : Fin g.n) :
        MeasurableSet {ω : Option (Fin g.n) → Bond → Bool |
          g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)} := by
      by_cases h : g.odd i = true
      · simp only [h, true_implies]
        exact (cluster_event_measurable (A i)).preimage (measurable_pi_apply none)
      · simp [h]
    simp only [law, Set.ofPred_and]
    refine MeasurableSet.inter ?_ ((MeasurableSet.const _).inter ?_)
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter ho
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter he
  have hw : (fun A => t A + s A) = cutoffWeight L β g γ := by
    funext A
    have hle : r A ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.coe_nonneg) (shared_boundary_nonneg L g A))
    dsimp [t, s]
    rw [← mul_add, ← ENNReal.ofReal_add (Real.exp_nonneg _) (sub_nonneg.mpr hle),
      add_sub_cancel, ENNReal.ofReal_one, mul_one]
  have hadd : raw (cutoffWeight L β g γ) = raw t + raw s := by
    rw [← hw]
    exact raw_shape_weights_add hLaw t s
  let unit := exposureUnit L β g a
  have hdef (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Real.exp (-((β : ℝ) * sharedBoundary L g A)) = r A := by simp [r, neg_mul]
  have hc : withCutoff L β g a γ (fun _ _ _ _ => 1) =
      fun _ A _ _ => cutoffWeight L β g γ A := by
    funext η A ℓ v
    simp [withCutoff]
  have hd : withCutoff L β g a γ
      (fun _ A _ _ => ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))) =
        fun _ A _ _ => s A := by
    funext η A ℓ v
    simp only [withCutoff, s, hdef]
  dsimp only
  rw [boundaryError, hc, hd]
  change (raw (cutoffWeight L β g γ)).toReal / unit ≤ (raw t).toReal / unit + (raw s).toReal / unit
  rw [hadd]
  by_cases htop : raw t + raw s = ⊤
  · simp only [htop, ENNReal.toReal_top, zero_div]
    exact add_nonneg (div_nonneg ENNReal.toReal_nonneg hunit) (div_nonneg ENNReal.toReal_nonneg hunit)
  · rw [ENNReal.toReal_add (ne_top_of_le_ne_top htop le_self_add)
      (ne_top_of_le_ne_top htop le_add_self), add_div]

theorem genuine_cutoff_decomposition {g : ContactGraph} (L : ℕ) (β : ℝ≥0)
    (root : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ)
    (hfinite : exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1) < ⊤) :
    exposureG L β g root a (fun _ _ _ _ => 1) =
      exposureG L β g root a (withCutoff L β g a γ (fun _ _ _ _ => 1)) +
        exposureG L β g root a (fun _ A _ _ =>
          if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0) := by
  classical
  let law (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :=
    (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A
  let η (ω : Option (Fin g.n) → Bond → Bool) (_ : Fin g.n → Finset (Fin 6 → ℤ))
      (_ : Fin g.n) := ω none
  let good := cutoffWeight L β g γ
  let bad (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
    if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0
  let raw (w : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :=
    exposureSum L β g root law η a (fun _ A _ _ => w A)
  have hlaw (A : Fin g.n → Finset (Fin 6 → ℤ)) : MeasurableSet {ω | law ω A} := by
    simp only [law, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i =>
      (cluster_event_measurable (A i)).preimage (measurable_pi_apply none)).inter (MeasurableSet.const _)
  have hpart : (fun A => good A + bad A) = fun _ => 1 := by
    funext A
    by_cases h : ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
    · obtain ⟨i, hi⟩ := h
      have hz : good A = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le_of_gt hi))
      simp [hz, bad, show ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ from ⟨i, hi⟩]
    · have hgood : ∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i) :=
        fun i => le_of_not_gt fun hi => h ⟨i, hi⟩
      simp [good, bad, cutoffWeight, hgood, h]
  have hadd : raw (fun _ => 1) = raw good + raw bad := by
    rw [← hpart]
    exact raw_shape_weights_add hlaw good bad
  have hraw : raw (fun _ => 1) < ⊤ := hfinite
  have htop : raw good + raw bad ≠ ⊤ := (hadd ▸ hraw).ne
  have hc : withCutoff L β g a γ (fun _ _ _ _ => 1) = (fun _ A _ _ => good A) := by
    funext η A ℓ v
    exact mul_one _
  rw [hc]
  change (raw (fun _ => 1)).toReal / exposureUnit L β g a =
    (raw good).toReal / exposureUnit L β g a + (raw bad).toReal / exposureUnit L β g a
  rw [hadd, ENNReal.toReal_add (ne_top_of_le_ne_top htop le_self_add)
    (ne_top_of_le_ne_top htop le_add_self), add_div]

theorem path_two_neighbours (b : Bool) (i j : Fin 3)
    (hi : (ContactGraph.path 2 b).odd i = true)
    (hj : (ContactGraph.path 2 b).odd j = false) :
    ∃ e : Fin 2, (ContactGraph.path 2 b).ends e = (i, j) ∨
      (ContactGraph.path 2 b).ends e = (j, i) := by
  cases b <;> fin_cases i <;> fin_cases j
  all_goals
    first
    | change false = true at hi
      contradiction
    | change true = false at hj
      contradiction
    | exact ⟨0, Or.inl rfl⟩
    | exact ⟨0, Or.inr rfl⟩
    | exact ⟨1, Or.inl rfl⟩
    | exact ⟨1, Or.inr rfl⟩

theorem path_two_neighbour_union (b : Bool) (A : Fin 3 → Finset (Fin 6 → ℤ))
    (i : Fin 3) (hi : (ContactGraph.path 2 b).odd i = true) :
    (ContactGraph.path 2 b).evenNeighbourUnion A i = (ContactGraph.path 2 b).evenUnion A := by
  unfold ContactGraph.evenNeighbourUnion ContactGraph.evenUnion
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.left, fun hj => ⟨hj, path_two_neighbours b i j hi hj⟩⟩

theorem path_two_all_even (L : ℕ) (β : ℝ≥0) (b : Bool)
    (a : Fin 3 → ℕ) (F : LabelledTest (ContactGraph.path 2 b) a) :
    exposureIe L β (ContactGraph.path 2 b) ⟨0, Nat.zero_lt_succ 2⟩ a F =
      exposureIall L β (ContactGraph.path 2 b) ⟨0, Nat.zero_lt_succ 2⟩ a F := by
  unfold exposureIe exposureIall
  congr 3
  · funext ω A
    apply propext
    constructor <;> intro h <;> refine ⟨h.1, fun i hi => ?_⟩
    · exact path_two_neighbour_union b A i hi ▸ h.2 i hi
    · exact (path_two_neighbour_union b A i hi).symm ▸ h.2 i hi
  · funext ω A i
    by_cases hi : (ContactGraph.path 2 b).odd i = true
    · simp [hi, path_two_neighbour_union b A i hi]
    · simp [hi]

theorem markVector_endpoints (n : ℕ) (hn : 1 ≤ n) :
    markVector [(⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)), Fin.last n] =
      fun j => if j = 0 ∨ j = Fin.last n then 1 else 0 := by
  funext j
  have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_last] at h'
    omega
  unfold markVector
  by_cases h0 : j = 0
  · subst h0
    have : (0 : Fin (n + 1)) ≠ Fin.last n := hne
    simp [this]
  · by_cases hl : j = Fin.last n
    · subst hl
      simp [Ne.symm h0]
    · simp [h0, hl, Ne.symm]

end AlternatingOpenPathAllEvenLossBound

end Auxiliary2982

end Z6

end
