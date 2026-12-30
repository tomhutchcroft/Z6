module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables

/-! # Labelled exposures for the finite catalogue -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

namespace Auxiliary457
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev Env (g : ContactGraph) := Option (Fin g.n) → Bond → Bool
abbrev Tup (g : ContactGraph) := Fin g.n → Finset X
abbrev Law (g : ContactGraph) := Env g → Tup g → Prop
abbrev Eff (g : ContactGraph) := Env g → Tup g → Fin g.n → Bond → Bool
variable {g : ContactGraph} {L : ℕ} {β : ℝ≥0} {a : Fin g.n → ℕ} {r : Fin g.n}

abbrev common (R : Tup g → Prop) : Law g :=
  fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ R A

abbrev alt (g : ContactGraph) : Law g :=
  fun ω A => (∀ i, g.odd i = false → (A i : Set X) ∈ clusters (ω (some i))) ∧
    ∀ i, g.odd i = true → (A i : Set X) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))

abbrev altEff (g : ContactGraph) : Eff g :=
  fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i)) else ω (some i)

theorem alt_eq (g : ContactGraph) : alt g = fun ω A => ∀ i, if g.odd i then
    (A i : Set X) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))
    else (A i : Set X) ∈ clusters (ω (some i)) := by
  funext ω A
  apply propext
  constructor
  · rintro ⟨he,ho⟩ i
    cases h : g.odd i
    · exact he i h
    · exact ho i h
  · intro h
    exact ⟨fun i hi => by simpa only [hi, Bool.false_eq_true, ite_false] using h i,
      fun i hi => by simpa only [hi, ite_true] using h i⟩

private theorem meas_mem (B : Set X) : MeasurableSet {ω | B ∈ clusters ω} := by
  change MeasurableSet {ω | ∃ x, cluster ω x = B}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B

theorem meas_common (R : Tup g → Prop) (A : Tup g) :
    MeasurableSet {ω | common R ω A} := by
  unfold common
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i =>
    (meas_mem _).preimage (measurable_pi_apply none)).inter (MeasurableSet.const _)

theorem meas_alt (A : Tup g) : MeasurableSet {ω | alt g ω A} := by
  rw [alt_eq, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i))
  · exact (meas_mem _).preimage (measurable_pi_apply (some i))

theorem meas_jo (A : Tup g) : MeasurableSet {ω | Auxiliary164.joLaw g ω A} := by
  unfold Auxiliary164.joLaw
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => ?_).inter
    ((MeasurableSet.const _).inter ?_)
  · by_cases h : g.odd i = true
    · simp only [h, true_implies]
      exact (meas_mem _).preimage (measurable_pi_apply none)
    · simp [h]
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : g.odd i = false
    · simp only [h, true_implies]
      exact (Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i))
    · simp [h]

variable {law : Law g} {η : Eff g}

private theorem raw_add (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (hm : ∀ A, MeasurableSet {ω | law ω A}) (η : Eff g)
    (f : Tup g → ℝ≥0∞) (H : LabelledTest g a) :
    exposureSum L β g r law η a (fun e A ℓ v => f A + H e A ℓ v) =
      exposureSum L β g r law η a (fun _ A _ _ => f A) + exposureSum L β g r law η a H := by
  unfold exposureSum
  rw [← lintegral_add_left]
  · refine lintegral_congr fun ω => ?_
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    split_ifs
    · rw [ENNReal.div_add_div_same]
      simp only [labelledWeight, mul_add, tsum_add]
    · simp
  · refine Measurable.tsum fun A => ?_
    simp only [Auxiliary164.label_identity]
    exact Measurable.ite ((hm A).inter (MeasurableSet.const _)) measurable_const measurable_const

theorem uncut (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (r : Fin g.n)
    (hm : ∀ A, MeasurableSet {ω | law ω A}) (η : Eff g)
    (hfin : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤)
    (F : LabelledTest g a) (hf : ∀ e A ℓ v, F e A ℓ v ≤ 1) :
    (exposureSum L β g r law η a F).toReal / exposureUnit L β g a ≤
      (exposureSum L β g r law η a (fun _ A _ _ =>
        if cutoffWeight L β g γ A = 0 then 1 else 0)).toReal / exposureUnit L β g a +
      (exposureSum L β g r law η a (withCutoff L β g a γ F)).toReal / exposureUnit L β g a := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Auxiliary164.exposureUnit_nonneg hb g a)
  refine le_trans ?_ ENNReal.toReal_add_le
  rw [← raw_add L β r hm]
  refine ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt ?_ hfin)) ?_
  · apply Auxiliary164.exposure_mono
    intro e A ℓ v
    split_ifs with h
    · simp [withCutoff, h]
    · simpa only [zero_add] using Auxiliary164.withCutoff_le_one L β g a γ F hf e A ℓ v
  · apply Auxiliary164.exposure_mono
    intro e A ℓ v
    split_ifs with h
    · exact (hf ..).trans le_self_add
    · have hc : cutoffWeight L β g γ A = 1 := by
        unfold cutoffWeight at *
        refine Finset.prod_eq_one fun i hi => ?_
        split_ifs with h'
        · rfl
        · exact (h (Finset.prod_eq_zero hi (ite_eq_right h'))).elim
      simp [withCutoff, hc]

theorem small_eq (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : Tup g) :
    (if cutoffWeight L β g γ A = 0 then (1 : ℝ≥0∞) else 0) =
      if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0 := by
  by_cases h : ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    exact ite_eq_left (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi)))
  · rw [ite_eq_right h]
    push Not at h
    simp [cutoffWeight, h]

-- Embed each finite genuine tuple in the rooted sum. This direction
-- suffices even without discarding configurations with infinite clusters.
private theorem common_le {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*k) → ℕ) (f : (Fin (2*k) → Set X) → ℝ≥0∞) :
    exposureSum L β (.cycle k) (0 : Fin (2*k)) (common Function.Injective) (fun ω _ _ => ω none)
      a (fun _ A _ _ => f (fun i => A i)) ≤
    rootBracket L β (fun ω K => ∑' q : cycleTuples (2*k) ω K, cycleWeight L q.val *
      (∏ i, ((q.val i).encard : ℝ≥0∞) ^ a i) * f q.val) := by
  let Q (ω : Bond → Bool) : Set ((Fin (2*k) → Finset X)) :=
    {A | ((∀ i, (A i : Set X) ∈ clusters ω) ∧ Function.Injective A) ∧ (0 : X) ∈ A 0}
  let w (A : (Fin (2*k) → Finset X)) := cycleWeight L (fun i => A i) *
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f (fun i => A i)
  let S (ω : Bond → Bool) := ∑' A, (Q ω).indicator (fun B => w B / (B 0).card) A
  have hm : Measurable S := by
    apply Measurable.tsum
    intro A
    simp only [Q, Set.indicator_apply, Set.mem_ofPred_eq]
    apply Measurable.ite _ measurable_const measurable_const
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
    exact ((MeasurableSet.iInter fun i => meas_mem _).inter
      (MeasurableSet.const _)).inter (MeasurableSet.const _)
  refine le_trans (b := ∫⁻ ω, S ω ∂percolationMeasure L β) ?_ ?_
  · rw [← (measurePreserving_eval (fun _ : Option (Fin (2*k)) => percolationMeasure L β)
      none).lintegral_comp hm]
    unfold exposureSum
    refine lintegral_mono fun ω => ?_
    simp only [S]
    apply tsum_le_tsum
    intro A
    beta_reduce
    erw [Auxiliary164.label_identity L (.cycle k) a _ A (fun B => f (fun i => B i)),
      Set.indicator_apply]
    by_cases h : A ∈ Q (ω none)
    · erw [ite_eq_left (show common Function.Injective ω A ∧ (0 : X) ∈ A (0 : Fin (2*k)) from h),
        ite_eq_left h]
      exact le_rfl
    · rw [ite_eq_right (show ¬(common Function.Injective ω A ∧ (0 : X) ∈ A (0 : Fin (2*k))) from h)]
      exact zero_le
  · refine lintegral_mono fun ω => ?_
    unfold S
    rw [← tsum_subtype, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    have hr (A : Q ω) : (A.val 0 : Set X) = cluster ω 0 := by
      obtain ⟨x,hx⟩ := A.property.1.1 0
      exact hx.symm.trans (cluster_eq_of_mem (show (0 : X) ∈ cluster ω x from
        hx.symm ▸ (show (0 : X) ∈ (A.val 0 : Set X) from A.property.2))).symm
    let e : Q ω → cycleTuples (2*k) ω (cluster ω 0) := fun A =>
      ⟨fun i => A.val i, A.property.1.1, fun _ _ h =>
        A.property.1.2 (Finset.coe_injective h), hr A⟩
    have hi : Function.Injective e := fun A B h =>
      Subtype.ext (funext fun i => Finset.coe_injective (congrFun (congrArg Subtype.val h) i))
    refine CompleteLattice.summable.tsum_le_tsum_of_inj e hi (fun _ _ => zero_le)
      (fun A => ?_) CompleteLattice.summable
    simp only [e, w, ← hr A, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      div_eq_mul_inv, le_refl]

theorem small_genuine {k : ℕ} [NeZero k] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (a : Fin (2*k) → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : rootBracket L β (fun ω K => ∑' q : cycleTuples (2*k) ω K, cycleWeight L q.val *
      (∏ i, ((q.val i).encard : ℝ≥0∞) ^ a i) *
      (if ∃ i, normalizedVolume L β (q.val i) < flowLambda L β ^ γ then 1 else 0)) /
        ENNReal.ofReal (cycleUnitU L β (2*k) * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2))
        ≤ ENNReal.ofReal B) :
    exposureG L β (.cycle k) (0 : Fin (2*k)) a (fun _ A _ _ =>
      if cutoffWeight L β (.cycle k) γ A = 0 then 1 else 0) ≤ B := by
  unfold exposureG
  simp only [small_eq]
  rw [← ENNReal.toReal_ofReal (Auxiliary164.exposureUnit_nonneg hb (.cycle k) a), ← ENNReal.toReal_div]
  refine ENNReal.toReal_le_of_le_ofReal hB (le_trans (ENNReal.div_le_div_right
    (common_le L β a (fun A => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ
      then 1 else 0)) _) h)

theorem remove_mark {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i ≤ 2) (hs : ∑ i, a i = 4) :
    ∃ (b : Fin n → ℕ) (j : Fin n), (∑ i, b i) = 3 ∧ (∀ i, b i ≤ 2) ∧ b j < 2 ∧
      ∀ i, a i = b i + if i = j then 1 else 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, a i ≠ 0 by omega)
  let b (i : Fin n) := a i - if i = j then 1 else 0
  have hb (i) : a i = b i + if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst i
      simp [b, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
    · simp [b,h]
  refine ⟨b, j, ?_, fun i => le_trans (Nat.sub_le ..) (ha i), ?_, hb⟩
  · rw [Finset.sum_congr rfl (fun i _ => hb i), Finset.sum_add_distrib] at hs
    simp at hs
    omega
  · have := ha j
    simp only [b, ite_true]
    omega

theorem seeded_or_double {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i ≤ 2)
    (hs : 2 ≤ ∑ i, a i) :
    (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) ∨ ∃ j, a = markVector [j,j] := by
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, a i ≠ 0 by omega)
  by_cases h : ∃ k, j ≠ k ∧ 0 < a k
  · obtain ⟨k,hk,h'⟩ := h
    exact .inl ⟨j,k,hk,Nat.pos_of_ne_zero hj,h'⟩
  have hz (i) (hi : i ≠ j) : a i = 0 := Nat.eq_zero_of_not_pos
    fun hp => h ⟨i, Ne.symm hi,hp⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ => hz i)] at hs
  refine .inr ⟨j,funext fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    simp [markVector, le_antisymm (ha j) hs]
  · simp [markVector, hz i hi, Ne.symm hi]

-- One extra mark counts vertices. Its factor of ζ cancels against the unit.
theorem split_mark (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (r : Fin g.n) (hm : ∀ A, MeasurableSet {ω | law ω A}) (η : Eff g)
    {b : Fin g.n → ℕ} {j : Fin g.n}
    (ha : ∑ i, a i = 4) (hs : ∑ i, b i = 3)
    (hj : ∀ i, a i = b i + if i = j then 1 else 0)
    (f u v : Tup g → ℝ≥0∞)
    (he : ∀ A, ENNReal.ofReal (normalizedVolume L β (A j)) * f A = u A + v A) :
    (exposureSum L β g r law η a (fun _ A _ _ => f A)).toReal / exposureUnit L β g a ≤
    (exposureSum L β g r law η b (fun _ A _ _ => u A)).toReal / exposureUnit L β g b +
    (exposureSum L β g r law η b (fun _ A _ _ => v A)).toReal / exposureUnit L β g b := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hu : exposureUnit L β g a = zetaReal L β * exposureUnit L β g b := by
    unfold exposureUnit
    rw [ha, hs]
    norm_num
    split <;> ring
  have hw (A : Tup g) : (∏ i, ((A i).card : ℝ≥0∞) ^ a i) =
      (∏ i, ((A i).card : ℝ≥0∞) ^ b i) * (A j).card := by
    simp_rw [hj, pow_add, Finset.prod_mul_distrib]
    simp
  let z := ENNReal.ofReal (zetaReal L β)
  have hZ (A : Tup g) : z * ENNReal.ofReal (normalizedVolume L β (A j)) = (A j).card := by
    rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.ofReal_toReal (ENNReal.natCast_ne_top _)]
    exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top
  have hsum : exposureSum L β g r law η a (fun _ A _ _ => f A) =
      z * exposureSum L β g r law η b (fun _ A _ _ => u A + v A) := by
    unfold exposureSum
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    split_ifs
    · rw [Auxiliary164.label_identity, Auxiliary164.label_identity, hw, ← he, ← hZ, div_eq_mul_inv,
        div_eq_mul_inv]
      unfold z
      ac_rfl
    · exact (mul_zero _).symm
  rw [hsum, hu, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.le, mul_div_mul_left _ _ hz.ne',
    raw_add L β r hm η u (fun _ A _ _ => v A), ← add_div]
  exact div_le_div_of_nonneg_right ENNReal.toReal_add_le (Auxiliary164.exposureUnit_nonneg hb _ _)

abbrev Shape := Finset X × Set Bond
abbrev OddPos (g : ContactGraph) := {i : Fin g.n // g.odd i = true}
abbrev Labels (g : ContactGraph) (a : Fin g.n → ℕ) :=
  (Fin g.m → X × X) × ((i : Fin g.n) → Fin (a i) → X)

abbrev state (ω : Bond → Bool) (A : Finset X) : Shape :=
  (A, {e : Bond | ω e = true ∧ ∀ x ∈ e.1, x ∈ A})

abbrev readState (S : Shape) : Bond → Bool := fun e => decide (e ∈ S.2)

private theorem read_eq (ω : Bond → Bool) (A : Finset X) (e : Bond) :
    readState (state ω A) e = true ↔ ω e = true ∧ ∀ x ∈ e.1, x ∈ A :=
  @decide_eq_true_iff (e ∈ (state ω A).2) (Classical.propDecidable _)

private theorem read_mono {S T : Shape} (h : S ≤ T) : readState S ≤ readState T :=
  fun _ => Bool.le_iff_imp.mpr fun he => decide_eq_true (h.2 (of_decide_eq_true he))

private theorem read_le (ω : Bond → Bool) (A : Finset X) : readState (state ω A) ≤ ω :=
  fun e => Bool.le_iff_imp.mpr fun he =>
    ((read_eq ω A e).mp he).1

private theorem read_path {ω : Bond → Bool} {A : Finset X} {x y : X}
    (h : cluster ω x = (A : Set X)) (hc : y ∈ cluster ω x) :
    y ∈ cluster (readState (state ω A)) x := by
  induction hc with
  | refl => exact .refl
  | @tail b c hp he ih =>
    refine ih.tail ⟨he.1, (read_eq ω A _).mpr ⟨he.2, ?_⟩⟩
    intro v hv
    change v ∈ (A : Set X)
    rw [← h]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp
    · exact hp.tail he

private theorem read_dist {ω : Bond → Bool} {A : Finset X} {x y : X}
    (h : cluster ω x = (A : Set X)) (hc : y ∈ cluster ω x) :
    pivotalDist (readState (state ω A)) x y ≤ pivotalDist ω x y := by
  apply Set.ncard_le_ncard _ (pivotalBonds_finite hc)
  rintro e ⟨he, -, hn⟩
  refine ⟨Bool.le_iff_imp.mp (read_le ω A e) he, hc, fun hp => hn ?_⟩
  have sub : Function.update ω e false ≤ ω := by
    intro i
    by_cases hi : i = e
    · simp [hi]
    · simp [Function.update_of_ne hi]
  clear he hn hc
  induction hp with
  | refl => exact .refl
  | @tail b c hp he ih =>
    let i : Bond := ⟨s(b,c), Sym2.mk_isDiag_iff.not.mpr he.1⟩
    have hi : i ≠ e := by
      intro hi
      have := he.2
      change Function.update ω e false i = true at this
      simp [hi] at this
    refine ih.tail ⟨he.1, ?_⟩
    change Function.update (readState (state ω A)) e false i = true
    rw [Function.update_of_ne hi]
    refine (read_eq ω A i).mpr ⟨Bool.le_iff_imp.mp (sub i) he.2, ?_⟩
    intro v hv
    change v ∈ (A : Set X)
    rw [← h]
    apply cluster_mono sub
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp
    · exact hp.tail he

abbrev joint (b : Labels g a → ℝ≥0∞) (h : Labels g a → (OddPos g → Shape) → ℝ≥0∞) :
    LabelledTest g a := fun η A ℓ v =>
  b (ℓ,v) * h (ℓ,v) (fun j => state (η j.val) (A j.val))

-- Use the zero extension on disconnected labels. On genuine tuples the
-- paths and all their one-edge deletions stay inside the recorded shape.
theorem extend_test (L : ℕ) (β : ℝ≥0) (γ : ℝ) (r : Fin g.n)
    {d : ℕ} (p : Fin d → OddPos g) (l t : Fin d → Fin g.m)
    (hl : ∀ j, (g.ends (l j)).2 = (p j).val) (ht : ∀ j, (g.ends (t j)).1 = (p j).val)
    (F : (Fin d → ℕ) → ℝ≥0∞) (hF : Antitone F) (hf : ∀ n, F n ≤ 1)
    (b : Labels g a → ℝ≥0∞) :
    let test : LabelledTest g a := fun η _ ℓ v =>
      b (ℓ,v) * F (fun j => pivotalDist (η (p j).val) (ℓ (l j)).2 (ℓ (t j)).1)
    ∃ H : Labels g a → (OddPos g → Shape) → ℝ≥0∞, (∀ z, Monotone (H z)) ∧
      (∀ z S, H z S ≤ 1) ∧ (∀ η A ℓ v, joint b H η A ℓ v ≤ test η A ℓ v) ∧
      exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none)
        a (withCutoff L β g a γ test) ≤
      exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none)
        a (withCutoff L β g a γ (joint b H)) := by
  intro test
  let x (z : Labels g a) (j) := (z.1 (l j)).2
  let y (z : Labels g a) (j) := (z.1 (t j)).1
  let H (z : Labels g a) (S : OddPos g → Shape) :=
    if ∀ j, y z j ∈ cluster (readState (S (p j))) (x z j)
    then F (fun j => pivotalDist (readState (S (p j))) (x z j) (y z j)) else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro z S T h
    unfold H
    split_ifs with hc hd
    · exact hF fun j => pivotalDist_antitone (read_mono (h _)) (hc j)
    · exact (hd fun j => cluster_mono (read_mono (h _)) _ (hc j)).elim
    all_goals exact zero_le
  · intro z S
    unfold H
    split
    · exact hf _
    · exact zero_le
  · intro η A ℓ v
    apply mul_le_mul_right
    unfold H
    split_ifs with hc
    · exact hF fun j => pivotalDist_antitone (read_le _ _) (hc j)
    · exact zero_le
  · apply lintegral_mono
    intro ω
    apply tsum_le_tsum
    intro A
    beta_reduce
    split_ifs with ha
    · apply ENNReal.div_le_div_right
      apply tsum_le_tsum
      intro ℓ
      apply tsum_le_tsum
      intro v
      beta_reduce
      by_cases hc : ∀ i, (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2
      · apply mul_le_mul_right
        apply mul_le_mul_right
        apply mul_le_mul_right
        have hx (j) : cluster (ω none) (x (ℓ,v) j) = (A (p j).val : Set X) := by
          obtain ⟨u, hu⟩ := ha.1.1 (p j).val
          refine (cluster_eq_of_mem (x := u) ?_).trans hu
          rw [hu, ← hl j]
          exact (hc (l j)).2
        have hy (j) : y (ℓ,v) j ∈ cluster (ω none) (x (ℓ,v) j) := by
          rw [hx, ← ht j]
          exact (hc (t j)).1
        unfold H
        rw [ite_eq_left (fun j => read_path (hx j) (hy j))]
        exact hF fun j => read_dist (hx j) (hy j)
      · push Not at hc
        obtain ⟨i,hi⟩ := hc
        have hne : ¬ ((ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2) :=
          fun h => hi h.1 h.2
        have hzero : (∏ i, if (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2
            then ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hne)
        simp only [hzero, zero_mul, le_refl]
    · exact le_rfl

abbrev small (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ) :
    LabelledTest g a := fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0

@[expose] def Three (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (γ E : ℝ) : Prop :=
  exposureG L β g r a (small L β g a γ) ≤ E ∧
  identificationError L β g r a γ ≤ E ∧ boundaryError L β g r a γ ≤ E

theorem Three.mono {γ E E' : ℝ} (h : Three L β g r a γ E) (he : E ≤ E') :
    Three L β g r a γ E' := ⟨h.1.trans he, h.2.1.trans he, h.2.2.trans he⟩

theorem compare (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (hr : g.odd r = false)
    {γ E : ℝ} (hE : 0 ≤ E)
    (hfin : exposureSum L β g r (alt g) (altEff g) a (fun _ _ _ _ => 1) < ⊤)
    (h3 : Three L β g r a γ E)
    (hi : exposureIe L β g r a (small L β g a γ) ≤ E)
    (hd : deletionError L β g r a γ ≤ E)
    (hs :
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
      let Ie := exposureIe L β g r a (cut F)
      let Iall := exposureIall L β g r a (cut F)
      let G := exposureG L β g r a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g r a γ ≤ G) ∧
      ((g.odd r = false ∨ Inv F) → G ≤ Ie + boundaryError L β g r a γ) ∧
      (exposureIe L β g r a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g r a (cut (fun _ _ _ _ => 1)) = deletionError L β g r a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd r = false ∨ Inv joint) →
        exposureG L β g r a (cut joint) ≤
          exposureIe L β g r a (cut joint) + boundaryError L β g r a γ) :
    exposureIe L β g r a (fun _ _ _ _ => 1) - 3 * E ≤
      exposureG L β g r a (fun _ _ _ _ => 1) ∧
    ∀ (d : ℕ) (p : Fin d → OddPos g) (l t : Fin d → Fin g.m),
      (∀ j, (g.ends (l j)).2 = (p j).val) → (∀ j, (g.ends (t j)).1 = (p j).val) →
      ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
      ∀ b : Labels g a → ℝ≥0∞, (∀ z, b z ≤ 1) →
      let test : LabelledTest g a := fun η _ ℓ v =>
        b (ℓ,v) * F (fun j => pivotalDist (η (p j).val) (ℓ (l j)).2 (ℓ (t j)).1)
      exposureG L β g r a test ≤ exposureIe L β g r a test + 3 * E := by
  have hG : exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none) a
      (fun _ _ _ _ => 1) < ⊤ := by
    refine Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl hg)) _ _ .univ ?_
    exact fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩
  have hu := Auxiliary164.exposureUnit_nonneg hb g a
  let one : LabelledTest g a := fun _ _ _ _ => 1
  let cut := withCutoff L β g a γ
  have cut_le (F : LabelledTest g a) (e A ℓ v) : cut F e A ℓ v ≤ F e A ℓ v :=
    mul_le_of_le_one_left' (Auxiliary164.cutoffWeight_le_one ..)
  have sand (b : Labels g a → ℝ≥0∞) (h : ∀ z, b z ≤ 1) :=
    hs b h (fun _ _ _ => 1) (fun _ _ => monotone_const) (fun _ _ _ => le_rfl)
  constructor
  · have low := (sand (fun _ => 1) (fun _ => le_rfl)).1 (fun _ _ _ _ _ => rfl)
    simp only [Finset.prod_const_one, mul_one] at low
    change exposureIe L β g r a (cut one) - deletionError L β g r a γ -
      identificationError L β g r a γ ≤ exposureG L β g r a (cut one) at low
    have hg' : exposureG L β g r a (cut one) ≤ exposureG L β g r a one :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono hG.ne
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (cut_le one))) hu
    have hi' : exposureIe L β g r a one ≤ E + exposureIe L β g r a (cut one) :=
      (uncut hb γ r meas_alt _ hfin one (fun _ _ _ _ => le_rfl)).trans
        (add_le_add_left hi _)
    change exposureIe L β g r a one - _ ≤ exposureG L β g r a one
    linarith only [hi', low.trans hg', hd, h3.2.1]
  · intro d p l t hl ht F hF hf b hB test
    obtain ⟨H,hm,h1,hj,hraw⟩ := extend_test L β γ r p l t hl ht F hF hf b
    have htest : ∀ e A ℓ v, test e A ℓ v ≤ 1 :=
      fun _ _ _ _ => mul_le_one' (hB _) (hf _)
    have up := (sand b hB).2.2.2 H hm h1 (.inl hr)
    simp only [Finset.prod_const_one, mul_one] at up
    change exposureG L β g r a (cut (joint b H)) ≤ exposureIe L β g r a (cut (joint b H))
      + boundaryError L β g r a γ at up
    have hg' : exposureG L β g r a (cut test) ≤ exposureG L β g r a (cut (joint b H)) :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (fun e A ℓ v =>
          (cut_le (joint b H) ..).trans (mul_le_one' (hB _) (h1 _ _)))) hG)) hraw) hu
    have hi' : exposureIe L β g r a (cut (joint b H)) ≤ exposureIe L β g r a test :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ htest) hfin))
          (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (fun e A ℓ v =>
            (cut_le (joint b H) ..).trans (hj e A ℓ v)))) hu
    refine (uncut hb γ r (meas_common Function.Injective) _ hG test htest).trans ?_
    change exposureG L β g r a (small L β g a γ) + exposureG L β g r a (cut test) ≤ _
    linarith only [h3.1, h3.2.2, hg'.trans up, hi', hE]

abbrev parts (g : ContactGraph) :=
  Finset.univ.filter fun π : Finpartition (g.parityClass false) ×
      Finpartition (g.parityClass true) => partitionIdentifies π.1 ∨ partitionIdentifies π.2

theorem four (hb : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    {γ c C D : ℝ} (hC : 0 < C)
    (a : Fin g.n → ℕ) (ha : (∑ i, a i) = 4) (b : Fin g.n → ℕ) (j : Fin g.n)
    (hs : (∑ i, b i) = 3) (hj : b j < 2) (hadd : ∀ i, a i = b i + if i = j then 1 else 0)
    (h3 : Three L β g r b γ (D * flowLambda L β ^ (c+c)))
    (tail : ℕ → ℝ≥0∞)
    (ht : ∀ d, 1 ≤ d → d ≤ 2 → tail d < ⊤ ∧ (flowLambda L β)⁻¹ * (tail d).toReal ≤
      C * flowLambda L β ^ c)
    (hc :
      let lam := flowLambda L β
      let Z := normalizedVolume L β
      ∀ F : LabelledTest g b, (∀ η A ℓ v, F η A ℓ v ≤ 1) →
      let capped : LabelledTest g b := fun η A ℓ v =>
        if Z (A j) ≤ lam ^ (-c) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
      let large : LabelledTest g b := fun η A ℓ v =>
        if lam ^ (-c) < Z (A j) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
      exposureG L β g r b capped ≤ lam ^ (-c) * exposureG L β g r b F ∧
      exposureJo L β g r b capped ≤ lam ^ (-c) * exposureJo L β g r b F ∧
      exposureG L β g r b large ≤ C * lam⁻¹ * (tail (b j + 1)).toReal ∧
      exposureJo L β g r b (withCutoff L β g b γ large) ≤ C * lam ^ c ∧
      ∀ (πe : Finpartition (g.parityClass false)) (πo : Finpartition (g.parityClass true)),
        partitionIdentifies πe ∨ partitionIdentifies πo →
      let tested (test : LabelledTest g b) :=
        (exposureSum L β g r
          (common (fun A => ∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p)))
          (fun ω _ _ => ω none) b (withCutoff L β g b γ test)).toReal / exposureUnit L β g b
      tested capped ≤ lam ^ (-c) * tested F ∧ tested large ≤ C * lam ^ c) :
    Three L β g r a γ ((D + C*C + C + (parts g).card * C) * flowLambda L β ^ c) := by
  let x := flowLambda L β
  let Z (A : Tup g) := normalizedVolume L β (A j)
  let cap (f : Tup g → ℝ≥0∞) (A : Tup g) :=
    if Z A ≤ x ^ (-c) then ENNReal.ofReal (Z A) * f A else 0
  let big (f : Tup g → ℝ≥0∞) (A : Tup g) :=
    if x ^ (-c) < Z A then ENNReal.ofReal (Z A) * f A else 0
  have he (f : Tup g → ℝ≥0∞) (A) :
      ENNReal.ofReal (Z A) * f A = cap f A + big f A := by
    unfold cap big
    rcases le_or_gt (Z A) (x ^ (-c)) with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  have hp : 0 < x ^ c := Real.rpow_pos_of_pos hl _
  have hm {u : ℝ} (hu : u ≤ D * x ^ (c+c)) : x ^ (-c) * u ≤ D * x ^ c := by
    refine (mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hl _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hl, neg_add_cancel_left]
  have hpos : 0 ≤ (↑(parts g).card : ℝ) * C * x ^ c := by positivity
  rw [show (D + C*C + C + (parts g).card * C) * flowLambda L β ^ c =
    D * x ^ c + C*C * x ^ c + C * x ^ c + (parts g).card * C * x ^ c by
      change _ * x ^ c = _
      ring] -- unfold the common bound
  refine ⟨?_, ?_, ?_⟩
  · let f := fun A : Tup g => if cutoffWeight L β g γ A = 0 then (1 : ℝ≥0∞) else 0
    have hsml := hc (fun _ A _ _ => f A) (fun _ A _ _ => by unfold f; split <;> simp)
    refine (split_mark hb r (meas_common Function.Injective) (fun ω _ _ => ω none)
      ha hs hadd f (cap f) (big f) (he f)).trans ?_
    have ht' := (ht (b j + 1) (by omega) (by omega)).2
    have hu := hsml.2.2.1.trans (c := C * (C * x ^ c)) (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht' hC.le)
    rw [← mul_assoc C C] at hu
    exact (add_le_add (hsml.1.trans (hm h3.1)) hu).trans
      ((le_add_of_nonneg_right (mul_nonneg hC.le hp.le)).trans (le_add_of_nonneg_right hpos))
  · have hid : identificationError L β g r a γ ≤
        x ^ (-c) * identificationError L β g r b γ + (parts g).card * (C * x ^ c) := by
      change (∑ π ∈ parts g, identifiedG L β g r a γ π.1 π.2) ≤
        x ^ (-c) * (∑ π ∈ parts g, identifiedG L β g r b γ π.1 π.2) + _
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun π hπ => ?_
      have h := (hc (fun _ _ _ _ => 1) (fun _ _ _ _ => le_rfl)).2.2.2.2 π.1 π.2
        (Finset.mem_filter.mp hπ).2
      let R : Tup g → Prop := fun A => ∀ i j, A i = A j ↔
        (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)
      let f : Tup g → ℝ≥0∞ := fun _ => 1
      let w := cutoffWeight L β g γ
      refine (split_mark hb r (meas_common R) (fun ω _ _ => ω none) ha hs hadd
        (fun A => w A * f A) (fun A => w A * cap f A) (fun A => w A * big f A)
        (fun A => ?_)).trans (add_le_add h.1 h.2)
      rw [← mul_add, ← he, mul_left_comm]
    refine hid.trans (add_le_add (hm h3.2.1 |>.trans ?_) (le_of_eq (mul_assoc ..).symm))
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · let f := fun A : Tup g => cutoffWeight L β g γ A *
      ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))
    have h := hc (fun _ A _ _ => f A) (fun _ A _ _ =>
      mul_le_one' (Auxiliary164.cutoffWeight_le_one ..) (ENNReal.ofReal_le_one.mpr
        (sub_le_self _ (Real.exp_pos _).le)))
    have hh (A) : cutoffWeight L β g γ A * big f A = big f A := by
      by_cases hz : cutoffWeight L β g γ A = 0
      · simp [big, f, hz]
      have ho : cutoffWeight L β g γ A = 1 := by
        unfold cutoffWeight at *
        refine Finset.prod_eq_one fun i hi => ?_
        split_ifs with hi'
        · rfl
        · exact (hz (Finset.prod_eq_zero hi (ite_eq_right hi'))).elim
      rw [ho, one_mul]
    refine (split_mark hb r meas_jo (Auxiliary164.joEta g) ha hs hadd f (cap f)
      (fun A => cutoffWeight L β g γ A * big f A) (fun A => by rw [hh]; exact he f A)).trans ?_
    exact (add_le_add ((h.2.1.trans (hm h3.2.2)).trans
      (le_add_of_nonneg_right (by positivity))) h.2.2.2.1).trans (le_add_of_nonneg_right hpos)

/-- Uniformize constants and thresholds without a monotonicity assumption on the input. -/
theorem collect {ι : Type} [Finite ι] {P : ι → ℝ → ℕ → Prop}
    (h : ∀ i, ∃ C > (0 : ℝ), ∃ N : ℕ, P i C N) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ i, ∃ c > (0 : ℝ), c ≤ C ∧ ∃ n ≤ N, P i c n := by
  choose c hc n hn using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  obtain ⟨N,hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), N, fun i =>
    ⟨c i, hc i, (hC (Set.mem_range_self i)).trans (le_max_right ..), n i,
      hN (Set.mem_range_self i), hn i⟩⟩

theorem weaken {x u C D p q : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hC : 0 < C) (hD : C ≤ D) (hp : q ≤ p) (h : u ≤ C * x ^ p) :
    u ≤ D * x ^ q :=
  h.trans (mul_le_mul hD (Real.rpow_le_rpow_of_exponent_ge hx hx' hp)
    (Real.rpow_pos_of_pos hx _).le (hC.le.trans hD))

theorem cutoff_range (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k)
    (star : ℝ) (hs : 0 < star) :
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ star ∧ ∀ k ∈ ranks,
      γ₀ ≤ (1/2000 : ℝ) / (60 * (2 * (k : ℝ))) ∧ γ₀ ≤ 1 / (2400 * (2 * (k : ℝ))) := by
  let n := ranks.sup id + 1
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨min star (1 / (120000 * (2 * (n : ℝ)))), by positivity, min_le_left .., ?_⟩
  intro k hk
  have hk' := hranks k hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkn : (k : ℝ) ≤ n := by
    exact_mod_cast (show k ≤ n from (Finset.le_sup (f := id) hk).trans (Nat.le_succ _))
  constructor
  · refine (min_le_right ..).trans ?_
    field_simp
    linarith
  · refine (min_le_right ..).trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith

end
end Auxiliary457
end Z6
