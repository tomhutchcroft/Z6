module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import all Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import all Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.FlowVariables
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-!
# Comparison of decorated cycles with a capped even mark

Condition on the even clusters for the deletion comparison.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace CES
open Auxiliary457

variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {r l : Fin g.n} {a : Fin g.n → ℕ}

private abbrev offAll (g : ContactGraph) : Law g := fun ω A =>
  (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
  ∀ i, g.odd i = true → (A i : Set Site) ∈ clustersOff (g.evenUnion A) (ω (some i))

private noncomputable abbrev allEff (g : ContactGraph) : Eff g := fun ω A i =>
  if g.odd i then closeAt (g.evenUnion A) (ω (some i)) else ω (some i)

private theorem even_eq {ω : Env g} {A B : Tup g}
    (h : ∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i)))
    (h' : ∀ i, g.odd i = false → (B i : Set Site) ∈ clusters (ω (some i)))
    (he : ∀ i, ∃ x ∈ A i, x ∈ B i) :
    ∀ i, g.odd i = false → A i = B i := by
  intro i hi
  obtain ⟨x,hx,hy⟩ := he i
  exact Finset.coe_injective (((Auxiliary164.realize_at (h i hi)).2 x hx).symm.trans
    ((Auxiliary164.realize_at (h' i hi)).2 x hy))

private theorem odd_eq {U A B : Finset Site} {ω : Bond → Bool}
    (h : (A : Set Site) ∈ clustersOff U ω) (h' : (B : Set Site) ∈ clustersOff U ω)
    (he : ∃ x ∈ A, x ∈ B) : A = B := by
  obtain ⟨x,hx,hy⟩ := he
  obtain ⟨y,_,hA⟩ := h
  obtain ⟨z,_,hB⟩ := h'
  exact Finset.coe_injective (((Auxiliary164.realize_at ⟨y,hA.symm⟩).2 x hx).symm.trans
    ((Auxiliary164.realize_at ⟨z,hB.symm⟩).2 x hy))

private theorem unique_all {ω : Env g} {A B : Tup g} (h : offAll g ω A) (h' : offAll g ω B)
    (he : ∀ i, ∃ x ∈ A i, x ∈ B i) : A = B := by
  have hh := even_eq h.1 h'.1 he
  have hu : g.evenUnion A = g.evenUnion B :=
    Finset.biUnion_congr rfl fun j hj => hh j (Finset.mem_filter.mp hj).2
  funext i
  cases hi : g.odd i
  · exact hh i hi
  · exact odd_eq (hu ▸ h.2 i hi) (h'.2 i hi) (he i)

private theorem unique_alt {ω : Env g} {A B : Tup g} (h : alt g ω A) (h' : alt g ω B)
    (he : ∀ i, ∃ x ∈ A i, x ∈ B i) : A = B := by
  have hh := even_eq h.1 h'.1 he
  funext i
  cases hi : g.odd i
  · exact hh i hi
  · have hu : g.evenNeighbourUnion A i = g.evenNeighbourUnion B i :=
      Finset.biUnion_congr rfl fun j hj => hh j (Finset.mem_filter.mp hj).2.1
    exact odd_eq (hu ▸ h.2 i hi) (h'.2 i hi) (he i)

private theorem alt_finite (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (root : Fin g.n) (a : Fin g.n → ℕ) :
    exposureSum L β g root (alt g) (altEff g) a (fun _ _ _ _ => 1) < ⊤ := by
  obtain ⟨d, hd⟩ := Auxiliary164.all_in_box g root L (Auxiliary164.conn_of_hg g (.inl hg))
  unfold exposureSum
  apply Auxiliary164.finite_of_small hb _ d (g.n + (g.m + ∑ i, a i))
  intro ω n hn
  let B := Auxiliary164.box (d * (n + 1))
  let f : Tup g → ℝ≥0∞ := fun A =>
    if alt g ω A ∧ (0 : X) ∈ A root then
      labelledWeight L g a (fun _ _ _ _ => 1) (altEff g ω A) A / ((A root).card : ℝ≥0∞) else 0
  have hf (A) (ha : f A ≠ 0) : alt g ω A ∧ (0 : X) ∈ A root ∧
      labelledWeight L g a (fun _ _ _ _ => 1) (altEff g ω A) A ≠ 0 := by
    unfold f at ha
    split_ifs at ha with h
    · exact ⟨h.1, h.2, fun he => ha (by rw [he, ENNReal.zero_div])⟩
    · contradiction
  rw [pow_add]
  refine le_trans (le_of_eq (tsum_congr ?_)) (Auxiliary164.tuple_bound (f := f) B _ ?_ ?_)
  · intro A
    unfold f
    split_ifs <;> rfl
  · intro A ha
    obtain ⟨h, h0, hne⟩ := hf A ha
    have hat (i) : (A i : Set X) ∈ clusters (altEff g ω A i) := by
      unfold altEff
      split_ifs with hi
      · obtain ⟨x,_,hx⟩ := h.2 i hi
        exact ⟨x,hx.symm⟩
      · exact h.1 i (Bool.eq_false_iff.mpr hi)
    have ha' (i) := Auxiliary164.realize_at (hat i)
    have hl : Auxiliary164.localized ω A := by
      intro i
      refine ⟨some i, fun x hx y hy => ?_⟩
      have hy' : y ∈ cluster (altEff g ω A i) x := by rw [(ha' i).2 x hx]; exact hy
      unfold altEff at hy'
      split_ifs at hy'
      · exact Auxiliary13.mem_cluster_of_closeAt hy'
      · exact hy'
    have hall := hd n ω hn A h0 (Auxiliary164.linked_of_weight hne) hl
    refine ⟨fun i => (ha' i).1, hall, ?_⟩
    unfold f
    split_ifs
    · refine le_trans ?_ (Auxiliary164.weight_bound g L a (altEff g ω A) A B hall)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (by
        exact_mod_cast Finset.card_pos.mpr (ha' root).1))
    · exact zero_le
  · exact fun A A' ha ha' => unique_alt (hf A ha).1 (hf A' ha').1

private theorem enlarge {ω : Env g} {A : Tup g}
    (hw : ∀ i x, (cluster (ω (some i)) x).Finite) (ha : offAll g ω A) :
    ∃ B : Tup g, alt g ω B ∧ A ≤ B ∧ ∀ i, g.odd i = false → A i = B i := by
  have h (i : Fin g.n) : ∃ B : Finset Site, A i ⊆ B ∧ (g.odd i = false → A i = B) ∧
      (g.odd i = true → (B : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))) := by
    cases hi : g.odd i
    · exact ⟨A i, le_rfl, fun _ => rfl, fun h => (Bool.false_ne_true h).elim⟩
    obtain ⟨x,hx,hA⟩ := ha.2 i hi
    have hu : g.evenNeighbourUnion A i ⊆ g.evenUnion A := by
      intro y hy
      obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩,hy⟩
    let u := g.evenNeighbourUnion A i
    have hle : closeAt (g.evenUnion A) (ω (some i)) ≤ closeAt u (ω (some i)) := by
      intro e
      simp only [closeAt]
      split_ifs with h h' h'
      · rfl
      · exact Bool.false_le _
      · exact (h (h'.imp fun _ a => ⟨hu a.1,a.2⟩)).elim
      · rfl
    have hf := (hw i x).subset (cluster_mono (Auxiliary13.closeAt_le u _) x)
    refine ⟨hf.toFinset, ?_, fun h => (Bool.false_ne_true h.symm).elim, fun _ =>
      ⟨x,fun h => hx (hu h),hf.coe_toFinset⟩⟩
    rw [← Finset.coe_subset, hf.coe_toFinset, hA]
    exact cluster_mono hle x
  choose B hb using h
  refine ⟨B,⟨fun i hi => (hb i).2.1 hi ▸ ha.1 i hi, ?_⟩,fun i => (hb i).1,
    fun i => (hb i).2.1⟩
  intro i hi
  have hu : g.evenNeighbourUnion A i = g.evenNeighbourUnion B i :=
    Finset.biUnion_congr rfl fun j hj => (hb j).2.1 (Finset.mem_filter.mp hj).2.1
  rw [← hu]
  exact (hb i).2.2 hi

private theorem cutoff_mono (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) :
    Monotone (cutoffWeight L β g γ) := by
  intro A B h
  have hv (i) : normalizedVolume L β (A i) ≤ normalizedVolume L β (B i) := by
    simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans (one_le_zetaReal (by simpa using hb)))
    exact ENNReal.toReal_mono (by simp) (by exact_mod_cast Finset.card_le_card (h i))
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  split_ifs with hA hB hB
  · rfl
  · exact (hB (hA.trans (hv i))).elim
  · exact zero_le
  · rfl

private abbrev Vols (g : ContactGraph) (a : Fin g.n → ℕ) := (i : Fin g.n) → Fin (a i) → Site

private noncomputable def point (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) (l : Fin g.n)
    (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞)
    (P : Tup g → Prop) (ℓ : Fin g.m → Site × Site) (A : Tup g) : ℝ≥0∞ :=
  if P A ∧ (0 : Site) ∈ A r then
    (∑' v : Vols g a,
      (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) *
      (cutoffWeight L β g γ A * f (A l) (v l))) / (A r).card else 0

private theorem expand (γ : ℝ) (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞)
    (law : Law g) (η : Eff g) :
    exposureSum L β g r law η a (withCutoff L β g a γ fun _ A _ v => f (A l) (v l)) =
      ∫⁻ ω, ∑' ℓ, ∑' A, point L β g r a γ l f (law ω) ℓ A
        ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
  apply lintegral_congr
  intro ω
  rw [tsum_comm (f := fun ℓ A => point L β g r a γ l f (law ω) ℓ A)]
  refine tsum_congr fun A => ?_
  simp only [point, labelledWeight, withCutoff]
  split_ifs with h
  · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  · simp

private theorem domain_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (hr : g.odd r = false) (hl : g.odd l = false)
    (γ : ℝ) (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) :
    let F := withCutoff L β g a γ fun _ A _ v => f (A l) (v l)
    exposureSum L β g r (offAll g) (allEff g) a F ≤
      exposureSum L β g r (alt g) (altEff g) a F := by
  obtain ⟨k,rfl⟩ := hg
  let g := ContactGraph.cycle k
  dsimp only
  rw [expand, expand]
  apply lintegral_mono_ae
  have hw : ∀ᵐ ω ∂Measure.pi (fun _ : Option (Fin g.n) => percolationMeasure L β),
      ∀ i x, (cluster (ω (some i)) x).Finite := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β)
      (some i)).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite hb)
  filter_upwards [hw] with ω hω
  refine tsum_le_tsum fun ℓ => ?_
  let W := point L β g r a γ l f (offAll g ω) ℓ
  have hs (A) (h : W A ≠ 0) : offAll g ω A ∧ (0 : Site) ∈ A r ∧ ∀ i : Fin g.n, (ℓ i).1 ∈ A i := by
    unfold W point at h
    split_ifs at h with hp
    · refine ⟨hp.1,hp.2,fun i => ?_⟩
      by_contra hi
      let j : Fin g.m := i
      have hj : (ℓ j).1 ∉ A (g.ends j).1 := hi
      apply h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
      simp
    · contradiction
  by_cases h : ∃ A, W A ≠ 0
  · obtain ⟨A,hA⟩ := h
    obtain ⟨ha,h0,hm⟩ := hs A hA
    obtain ⟨B,hb',hle,he⟩ := enlarge hω ha
    have hu (C) (hc : C ≠ A) : W C = 0 := by
      by_contra hC
      exact hc (unique_all (hs C hC).1 ha (fun i => ⟨_,(hs C hC).2.2 i,hm i⟩))
    rw [tsum_eq_single A hu]
    refine le_trans ?_ (le_tsum _ B)
    unfold W point
    rw [ite_eq_left ⟨ha,h0⟩,ite_eq_left ⟨hb',hle r h0⟩,he r hr,he l hl]
    apply ENNReal.div_le_div_right
    refine tsum_le_tsum fun v => mul_le_mul' (mul_le_mul' ?_ ?_)
      (mul_le_mul_left (cutoff_mono hb γ hle) _)
    · refine Finset.prod_le_prod fun i _ => ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact (h₂ ⟨hle _ h₁.1,hle _ h₁.2⟩).elim
      · exact zero_le
      · rfl
    · refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact (h₂ (hle _ h₁)).elim
      · exact zero_le
      · rfl
  · push Not at h
    exact (tsum_eq_zero_iff.mpr h).le.trans zero_le

private theorem meas_all (A : Tup g) : MeasurableSet {ω | offAll g ω A} := by
  unfold offAll
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  apply MeasurableSet.inter
  · refine MeasurableSet.iInter fun i => ?_
    by_cases hi : g.odd i = false
    · simp only [hi,true_implies]
      exact (Auxiliary457.meas_mem _).preimage (measurable_pi_apply (some i))
    · simp [hi]
  · refine MeasurableSet.iInter fun i => ?_
    by_cases hi : g.odd i = true
    · simp only [hi,true_implies]
      exact (Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i))
    · simp [hi]

private noncomputable abbrev part (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ)
    (γ : ℝ) (l : Fin g.n) (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) : LabelledTest g a :=
  withCutoff L β g a γ fun _ A _ v => f (A l) (v l)

private theorem raw_split (r : Fin g.n) (γ : ℝ) (law : Law g)
    (hm : ∀ A, MeasurableSet {ω | law ω A}) (η : Eff g)
    (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) (hf : ∀ A v, f A v ≤ 1) :
    let raw := exposureSum L β g r law η a
    let p := part L β g a γ l
    raw (withCutoff L β g a γ (fun _ _ _ _ => 1)) =
      raw (p f) + raw (p fun A v => 1 - f A v) := by
  dsimp only
  unfold exposureSum
  rw [← lintegral_add_left]
  · refine lintegral_congr fun ω => ?_
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    split_ifs
    · rw [ENNReal.div_add_div_same]
      simp only [labelledWeight, part, withCutoff, ← tsum_add, ← mul_add, add_tsub_cancel_of_le (hf _ _)]
    · simp
  · refine Measurable.tsum fun A => ?_
    simp only [labelledWeight, part, withCutoff]
    exact Measurable.ite ((hm A).inter (MeasurableSet.const _)) measurable_const measurable_const

private theorem deletion_bounds (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (hr : g.odd r = false) (hl : g.odd l = false)
    (γ : ℝ) (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) (hf : ∀ A v, f A v ≤ 1) :
    let D := exposureIe L β g r a (part L β g a γ l f) -
      exposureIall L β g r a (part L β g a γ l f)
    0 ≤ D ∧ D ≤ deletionError L β g r a γ := by
  let raw := exposureSum L β g r (alt g) (altEff g) a
  let raw' := exposureSum L β g r (offAll g) (allEff g) a
  let p := part L β g a γ l
  let d := fun A v => 1 - f A v
  let u := exposureUnit L β g a
  have hu := Auxiliary164.exposureUnit_nonneg hb g a
  have h (w : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) (hw : ∀ A v, w A v ≤ 1) :
      raw' (p w) < ⊤ ∧ raw (p w) < ⊤ ∧ (raw' (p w)).toReal / u ≤ (raw (p w)).toReal / u := by
    have hle : raw' (p w) ≤ raw (p w) := domain_le hb hg hr hl γ w
    have hfin : raw (p w) < ⊤ := lt_of_le_of_lt
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (Auxiliary164.withCutoff_le_one _ _ _ _ _
        (fun _ A _ v => w (A l) (v l)) (fun _ _ _ _ => hw _ _))) (alt_finite hb hg r a)
    exact ⟨hle.trans_lt hfin, hfin, div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hfin.ne hle) hu⟩
  obtain ⟨h₁,h₂,h₃⟩ := h f hf
  obtain ⟨h₄,h₅,h₆⟩ := h d (fun _ _ => tsub_le_self)
  refine ⟨sub_nonneg.mpr h₃, ?_⟩
  unfold deletionError exposureIe exposureIall
  rw [raw_split (l := l) r γ _ meas_alt _ f hf, raw_split (l := l) r γ _ meas_all _ f hf,
    ENNReal.toReal_add h₂.ne h₅.ne, ENNReal.toReal_add h₁.ne h₄.ne, add_div, add_div]
  change (raw (p f)).toReal / u - (raw' (p f)).toReal / u ≤
    (raw (p f)).toReal / u + (raw (p d)).toReal / u -
      ((raw' (p f)).toReal / u + (raw' (p d)).toReal / u)
  linarith only [h₆]

private noncomputable abbrev insertCap (l : Fin g.n)
    (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞) (F : LabelledTest g a) : LabelledTest g a :=
  fun η A ℓ v => f (A l) (v l) * F η A ℓ v

private noncomputable abbrev valid {n : ℕ} (f : Finset Site → (Fin n → Site) → ℝ≥0∞)
    (A : Finset Site) (v : Fin n → Site) : ℝ≥0∞ :=
  if ∀ i, v i ∈ A then f A v else 0

private theorem valid_eq (L : ℕ) (β : ℝ≥0) (r : Fin g.n) (law : Law g) (η : Eff g)
    (γ : ℝ) (l : Fin g.n) (f : Finset Site → (Fin (a l) → Site) → ℝ≥0∞)
    (F : LabelledTest g a) :
    exposureSum L β g r law η a (withCutoff L β g a γ (insertCap l (valid f) F)) =
      exposureSum L β g r law η a (withCutoff L β g a γ (insertCap l f F)) := by
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  split_ifs
  · congr 1
    refine tsum_congr fun ℓ => tsum_congr fun v => ?_
    by_cases h : ∀ i, v l i ∈ A l
    · simp only [insertCap, valid, withCutoff, ite_eq_left h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hz : (∏ j, ∏ s, if v j s ∈ A j then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l)
          (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))
      simp only [hz, mul_zero, zero_mul]
  · rfl

private theorem extend_with_cap (L : ℕ) (β : ℝ≥0) (γ : ℝ) (r : Fin g.n)
    {d : ℕ} (p : Fin d → OddPos g) (l t : Fin d → Fin g.m)
    (hl : ∀ j, (g.ends (l j)).2 = (p j).val) (ht : ∀ j, (g.ends (t j)).1 = (p j).val)
    (F : (Fin d → ℕ) → ℝ≥0∞) (hF : Antitone F) (hf : ∀ n, F n ≤ 1)
    (b : Labels g a → ℝ≥0∞) (u : Fin g.n) (cap : Finset Site → (Fin (a u) → Site) → ℝ≥0∞) :
    let test : LabelledTest g a := fun η _ ℓ v =>
      b (ℓ,v) * F (fun j => pivotalDist (η (p j).val) (ℓ (l j)).2 (ℓ (t j)).1)
    ∃ H : Labels g a → (OddPos g → Shape) → ℝ≥0∞, (∀ z, Monotone (H z)) ∧
      (∀ z S, H z S ≤ 1) ∧ (∀ η A ℓ v, joint b H η A ℓ v ≤ test η A ℓ v) ∧
      exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none)
        a (withCutoff L β g a γ (insertCap u cap test)) ≤
      exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none)
        a (withCutoff L β g a γ (insertCap u cap (joint b H))) := by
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

private theorem upper (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : ∃ k, g = ContactGraph.cycle k)
    (γ : ℝ) (r l : Fin g.n) (cap : Finset Site → (Fin (a l) → Site) → ℝ≥0∞)
    (hcap : ∀ A v, cap A v ≤ 1)
    (b : Labels g a → ℝ≥0∞) (hB : ∀ z, b z ≤ 1)
    (hs : ∀ H : Labels g a → (OddPos g → Shape) → ℝ≥0∞, (∀ z, Monotone (H z)) →
      (∀ z S, H z S ≤ 1) →
      let test := withCutoff L β g a γ (insertCap l (valid cap) (joint b H))
      exposureG L β g r a test ≤ exposureIe L β g r a test + boundaryError L β g r a γ)
    {d : ℕ} (p : Fin d → OddPos g) (s t : Fin d → Fin g.m)
    (hl : ∀ j, (g.ends (s j)).2 = (p j).val) (ht : ∀ j, (g.ends (t j)).1 = (p j).val)
    (F : (Fin d → ℕ) → ℝ≥0∞) (hF : Antitone F) (hf : ∀ n, F n ≤ 1) :
    let test : LabelledTest g a := fun η _ ℓ v =>
      b (ℓ,v) * F (fun j => pivotalDist (η (p j).val) (ℓ (s j)).2 (ℓ (t j)).1)
    exposureG L β g r a (insertCap l cap test) ≤
      exposureIe L β g r a (insertCap l cap test) + boundaryError L β g r a γ +
        exposureG L β g r a (small L β g a γ) := by
  intro test
  have hG : exposureSum L β g r (common Function.Injective) (fun ω _ _ => ω none) a
      (fun _ _ _ _ => 1) < ⊤ := by
    refine Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl hg)) _ _ .univ ?_
    exact fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩
  have hu := Auxiliary164.exposureUnit_nonneg hb g a
  let cut := withCutoff L β g a γ
  let ins := insertCap (a := a) l cap
  have htest : ∀ e A ℓ v, ins test e A ℓ v ≤ 1 :=
    fun _ _ _ _ => mul_le_one' (hcap _ _) (mul_le_one' (hB _) (hf _))
  obtain ⟨H,hm,h1,hj,hraw⟩ := extend_with_cap L β γ r p s t hl ht F hF hf b l cap
  have up := hs H hm h1
  dsimp only at up
  unfold exposureG exposureIe at up
  rw [valid_eq,valid_eq] at up
  have hg' : exposureG L β g r a (cut (ins test)) ≤
      exposureG L β g r a (cut (ins (joint b H))) :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (Auxiliary164.withCutoff_le_one _ _ _ _ _
        (ins (joint b H)) fun _ _ _ _ => mul_le_one' (hcap _ _) (mul_le_one' (hB _) (h1 _ _))))
          hG)) hraw) hu
  have hi' : exposureIe L β g r a (cut (ins (joint b H))) ≤ exposureIe L β g r a (ins test) :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ htest) (alt_finite hb hg r a)))
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (fun e A ℓ v =>
          (mul_le_of_le_one_left' (Auxiliary164.cutoffWeight_le_one ..)).trans
            (mul_le_mul_right (hj e A ℓ v) _)))) hu
  refine (uncut hb γ r (meas_common Function.Injective) _ hG (ins test) htest).trans ?_
  rw [add_comm]
  exact add_le_add_left ((hg'.trans up).trans (add_le_add_left hi' _)) _

/-- Pointwise consequences of the positive sandwich at an even root. Only the lower bound uses the
translation hypothesis. -/
theorem cycle_estimates
    (hs : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (_hγ : 0 < γ)
    (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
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
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (hγ : 0 < γ) (E : ℝ) (k : ℕ) [NeZero k] :
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
        ∀ (a : Fin g.n → ℕ),
        exposureG L β g root a (fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0) ≤ E →
        exposureIe L β g root a (fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0) ≤ E →
        identificationError L β g root a γ ≤ E →
        boundaryError L β g root a γ ≤ E →
        deletionError L β g root a γ ≤ E →
        ∀ l : Fin g.n, g.odd l = false →
        ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
          (∀ A v, cap A v ≤ 1) →
          (∀ A B v, A ⊆ B → (∀ i, v i ∈ A) → cap A v ≤ cap B v) →
        let G := exposureG L β g root a
        let I := exposureIe L β g root a
        let Iall := exposureIall L β g root a
        let capTest (F : LabelledTest g a) : LabelledTest g a :=
          fun η A ℓ v => (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
        let cut := withCutoff L β g a γ
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a := fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        let Ebd := boundaryError L β g root a γ
        let Eid := identificationError L β g root a γ
        let Edel := deletionError L β g root a γ
        (∀ e ∈ [Ebd, Eid, Edel, G small, I small], 0 ≤ e ∧ e ≤ E) ∧
        0 ≤ I (cut (capTest one)) - Iall (cut (capTest one)) ∧
        I (cut (capTest one)) - Iall (cut (capTest one)) ≤ Edel ∧
        (0 ≤ G (capTest small) ∧ G (capTest small) ≤ G small) ∧
        (0 ≤ I (capTest small) ∧ I (capTest small) ≤ I small) ∧
        ((∀ (A : Finset Site) (v : Fin (a l) → Site) (z : Site), cap (A.image (· + z)) (fun i => v i + z) = cap A v) →
          I (capTest one) - (I small + Edel + Eid) ≤ G (capTest one)) ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
          ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ N, F N ≤ 1) →
          ∀ b : (Fin g.m → Site × Site) → ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
            (∀ ℓ v, b ℓ v ≤ 1) →
          let test : LabelledTest g a := fun η _ ℓ v =>
            b ℓ v * F (fun j => pivotalDist (η (testPos j))
              (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
          G (capTest test) ≤ I (capTest test) + Ebd + G small := by
  intro g root a hGs hIs hId hBd hDel l hl cap hc hm G I Iall capTest cut one small Ebd Eid Edel
  let w := fun A v => (cap A v : ℝ≥0∞)
  have hw (A v) : w A v ≤ 1 := by unfold w; exact_mod_cast hc A v
  have hg : ∃ m, g = ContactGraph.cycle m := ⟨k,rfl⟩
  have hr : g.odd root = false := rfl
  have hu := Auxiliary164.exposureUnit_nonneg hb g a
  have hG : exposureSum L β g root (common Function.Injective) (fun ω _ _ => ω none) a one < ⊤ := by
    refine Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl hg)) _ _ .univ ?_
    exact fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩
  have hI := alt_finite hb hg root a
  have hc1 : ∀ η A ℓ v, capTest one η A ℓ v ≤ 1 :=
    fun _ _ _ _ => mul_le_one' (hw _ _) le_rfl
  have hs1 : ∀ η A ℓ v, small η A ℓ v ≤ 1 := by
    intros
    unfold small
    split <;> simp
  have hcs : ∀ η A ℓ v, capTest small η A ℓ v ≤ small η A ℓ v :=
    fun _ _ _ _ => mul_le_of_le_one_left' (hw ..)
  have hdel : 0 ≤ I (cut (capTest one)) - Iall (cut (capTest one)) ∧
      I (cut (capTest one)) - Iall (cut (capTest one)) ≤ Edel := by
    simpa only [I, Iall, cut, capTest, one, w, Edel, mul_one] using
      deletion_bounds (a := a) hb hg hr hl γ w hw
  let f (i : Fin g.n) (z : Labels g a) (S : Shape) : ℝ≥0∞ :=
    if i = l then valid w S.1 (z.2 l) else 1
  have hfm (i z) : Monotone (f i z) := by
    intro A B h
    unfold f valid
    split_ifs with hi hA hB hB
    · exact ENNReal.coe_le_coe.mpr (hm _ _ _ h.1 hA)
    · exact (hB fun j => h.1 (hA j)).elim
    all_goals first | exact zero_le | exact le_rfl
  have hf1 (i z S) : f i z S ≤ 1 := by
    unfold f valid
    split_ifs <;> first | exact hw _ _ | exact zero_le | exact le_rfl
  have sand (b : Labels g a → ℝ≥0∞) (h : ∀ z, b z ≤ 1) :=
    hs L hL β hb γ hγ g (.inl hg) root a b h f hfm hf1
  refine ⟨?_,hdel.1,hdel.2,⟨div_nonneg ENNReal.toReal_nonneg hu,?_⟩,
    ⟨div_nonneg ENNReal.toReal_nonneg hu,?_⟩,?_,?_⟩
  · have hid : 0 ≤ Eid := Finset.sum_nonneg fun _ _ => div_nonneg ENNReal.toReal_nonneg hu
    have hd : 0 ≤ Edel := hdel.1.trans hdel.2
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · exact ⟨div_nonneg ENNReal.toReal_nonneg hu,hBd⟩
    · exact ⟨hid,hId⟩
    · exact ⟨hd,hDel⟩
    · exact ⟨div_nonneg ENNReal.toReal_nonneg hu,hGs⟩
    · exact ⟨div_nonneg ENNReal.toReal_nonneg hu,hIs⟩
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hs1) hG))
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hcs)) hu
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hs1) hI))
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hcs)) hu
  · intro hinv
    have low := (sand (fun _ => 1) (fun _ => le_rfl)).1
    simp only [f, Finset.prod_ite_eq', Finset.mem_univ, ite_true, one_mul] at low
    have hinv' (z : Site) (A : Finset Site) (v : Fin (a l) → Site) :
        valid w A v = valid w (A.image (· + z)) (fun j => v j + z) := by
      have he : (∀ j, v j + z ∈ A.image (· + z)) ↔ ∀ j, v j ∈ A := by simp
      simp only [valid,w,he,hinv]
    specialize low (fun z _ A _ v => hinv' z (A l) (v l))
    have he : (fun (_ : Fin g.n → Bond → Bool) (A : Tup g) (_ : Fin g.m → Site × Site)
        (v : Vols g a) => valid w (A l) (v l)) = insertCap l (valid w) one := by
      funext
      simp only [insertCap,one,mul_one]
    rw [he] at low
    unfold exposureG exposureIe exposureIall at low
    rw [valid_eq,valid_eq,valid_eq] at low
    change I (cut (capTest one)) - (I (cut (capTest one)) - Iall (cut (capTest one))) -
      Eid ≤ G (cut (capTest one)) at low
    have hi : I (capTest one) ≤ I small + I (cut (capTest one)) :=
      uncut hb γ root meas_alt _ hI _ hc1
    have hg' : G (cut (capTest one)) ≤ G (capTest one) :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
        (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hc1) hG))
          (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ (fun _ _ _ _ =>
            mul_le_of_le_one_left' (Auxiliary164.cutoffWeight_le_one ..)))) hu
    linarith only [hi,hdel.2,low.trans hg']
  · intro d pos _ hodd _ _ F hF hf b hB
    let b' : Labels g a → ℝ≥0∞ := fun z => b z.1 z.2
    have hb' : ∀ z, b' z ≤ 1 := fun _ => hB _ _
    refine upper (a := a) hb hg γ root l w hw b' hb' ?_ (fun j => ⟨pos j,(hodd j).1⟩)
      (fun j => (finRotate (2*k)).symm (pos j)) (fun j => pos j)
      (fun j => (finRotate (2*k)).apply_symm_apply (pos j)) (fun _ => rfl) F hF hf
    intro H hH h1
    have hup := (sand b' hb').2.2.2 H hH h1 (.inl hr)
    have hl' : l ∈ g.parityClass false := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    simpa only [f,Finset.prod_ite_eq',hl',ite_true,mul_assoc,insertCap,joint,
      mul_left_comm] using hup

end CES
end Z6
