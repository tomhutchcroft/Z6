module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.PivotalShortStretchBoundAux

/-!
# Coupling alternating cycle exposures

Fixing the labels determines at most one cluster tuple in each domain. Changing the odd domains
preserves the root weight.
-/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1290

noncomputable section

abbrev X := Fin 6 → ℤ
abbrev I (k : ℕ) := Fin (2 * k)
abbrev Shapes (k : ℕ) := I k → Finset X
abbrev Contacts (k : ℕ) := I k → X × X
abbrev Marks {k : ℕ} (a : I k → ℕ) := (i : I k) → Fin (a i) → X
abbrev Sample (k : ℕ) := Option (I k) → Bond → Bool
abbrev Domain (k : ℕ) := Shapes k → I k → Finset X
abbrev Test {k : ℕ} (a : I k → ℕ) := LabelledTest (ContactGraph.cycle k) a

variable {k L : ℕ} {β : ℝ≥0} {a : I k → ℕ}

def left (j : I k) (ℓ : Contacts k) := (ℓ ((finRotate (2 * k)).symm j)).2

def labels (j : I k) (ℓ : Contacts k) (v : Marks a) : Finset X :=
  insert (left j ℓ) (insert (ℓ j).1 (Finset.univ.image (v j)))

def dom (k : ℕ) (b : Bool) : Domain k :=
  fun A j => if b then (ContactGraph.cycle k).evenUnion A
    else (ContactGraph.cycle k).evenNeighbourUnion A j

def law (D : Domain k) (ω : Sample k) (A : Shapes k) : Prop :=
  (∀ i, (ContactGraph.cycle k).odd i = false → (A i : Set X) ∈ clusters (ω (some i))) ∧
  ∀ i, (ContactGraph.cycle k).odd i = true → (A i : Set X) ∈ clustersOff (D A i) (ω (some i))

def effective (D : Domain k) (ω : Sample k) (A : Shapes k) (i : I k) :=
  if (ContactGraph.cycle k).odd i then closeAt (D A i) (ω (some i)) else ω (some i)

def Valid (D : Domain k) (r : I k) (ω : Sample k) (ℓ : Contacts k) (v : Marks a)
    (A : Shapes k) : Prop :=
  (law D ω A ∧ 0 ∈ A r) ∧ ∀ i, (labels i ℓ v : Set X) ⊆ A i

def piece (L : ℕ) (D : Domain k) (r : I k) (F : Test a)
    (ω : Sample k) (ℓ : Contacts k) (v : Marks a) (A : Shapes k) : ℝ≥0∞ :=
  if Valid D r ω ℓ v A then
    (∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
      F (effective D ω A) A ℓ v / (A r).card
  else 0

def density (L : ℕ) (D : Domain k) (r : I k) (F : Test a) (ω : Sample k) : ℝ≥0∞ :=
  ∑' ℓ, ∑' v, ∑' A, piece L D r F ω ℓ v A

def raw (L : ℕ) (β : ℝ≥0) (D : Domain k) (r : I k) (F : Test a) :=
  exposureSum L β (ContactGraph.cycle k) r (law D) (effective D) a F

theorem labels_sub {j : I k} {ℓ : Contacts k} {v : Marks a} {S : Set X} :
    (labels j ℓ v : Set X) ⊆ S ↔
      left j ℓ ∈ S ∧ (ℓ j).1 ∈ S ∧ ∀ u, v j u ∈ S := by
  simp [labels, Set.subset_def]

private theorem fits (ℓ : Contacts k) (v : Marks a) (A : Shapes k) :
    (∀ i, (labels i ℓ v : Set X) ⊆ A i) ↔
      (∀ e, (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2*k) e)) ∧
        ∀ i u, v i u ∈ A i := by
  simp only [labels_sub, Finset.mem_coe, left]
  constructor
  · intro h
    exact ⟨fun e => ⟨(h e).2.1, by simpa only [Equiv.symm_apply_apply] using (h (finRotate (2*k) e)).1⟩, fun i => (h i).2.2⟩
  · rintro ⟨h, h'⟩ i
    exact ⟨by simpa only [Equiv.apply_symm_apply] using (h ((finRotate (2*k)).symm i)).2, (h i).1, h' i⟩

theorem raw_eq (D : Domain k) (r : I k) (F : Test a) :
    raw L β D r F = ∫⁻ ω, density L D r F ω
      ∂Measure.pi (fun _ : Option (I k) => percolationMeasure L β) := by
  unfold raw exposureSum density
  apply lintegral_congr
  intro ω
  simp only [ContactGraph.cycle]
  trans ∑' A, ∑' ℓ, ∑' v, piece L D r F ω ℓ v A
  swap
  · rw [tsum_comm]
    exact tsum_congr fun _ => tsum_comm
  refine tsum_congr fun A => ?_
  simp only [piece, Valid]
  by_cases h : law D ω A ∧ 0 ∈ A r
  · simp only [h, true_and, ite_true, labelledWeight, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => tsum_congr fun v => ?_
    simp only [fits ℓ v A]
    by_cases he : ∀ e, (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2*k) e)
    · by_cases hv : ∀ i u, v i u ∈ A i
      · rw [ite_eq_left (And.intro he hv)]
        simp only [he, hv, and_self, ite_true, Finset.prod_const_one, mul_one]
      · simp only [he, hv, and_false, ite_false]
        push Not at hv
        obtain ⟨i,u,hu⟩ := hv
        have hzero : (∏ j, ∏ s, if v j s ∈ A j then (1 : ℝ≥0∞) else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          apply Finset.prod_eq_zero (Finset.mem_univ u)
          exact ite_eq_right hu
        simp [hzero]
    · simp only [he, false_and, ite_false]
      obtain ⟨e,hne⟩ := not_forall.mp he
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hne)]
      simp
  · simp [h]

def Meas (F : Test a) : Prop := ∀ A ℓ v, Measurable fun η => F η A ℓ v

private theorem meas_density {F : Test a} (hF : Meas F) (D : Domain k) (r : I k) :
    Measurable (density L D r F) := by
  unfold density
  refine Measurable.tsum fun ℓ => Measurable.tsum fun v => Measurable.tsum fun A => ?_
  have h₁ (i : I k) : Measurable fun ω : Sample k => (A i : Set X) ∈ clusters (ω (some i)) := by
    exact Measurable.exists fun x => (measurableSet_setOfPred.mp
      (measurableSet_cluster_eq x (A i))).comp (measurable_pi_apply (some i))
  have h₂ (i : I k) : Measurable fun ω : Sample k =>
      (A i : Set X) ∈ clustersOff (D A i) (ω (some i)) :=
    (measurableSet_setOfPred.mp (Auxiliary45.measurableSet_mem_clustersOff (D A i) (A i))).comp
      (measurable_pi_apply (some i))
  have hV : Measurable fun ω => Valid D r ω ℓ v A := by
    unfold Valid law
    exact (((Measurable.forall fun i => measurable_const.imp (h₁ i)).and
      (Measurable.forall fun i => measurable_const.imp (h₂ i))).and measurable_const).and
        measurable_const
  have hm : Measurable fun ω => effective D ω A := by
    refine measurable_pi_iff.mpr fun i => ?_
    unfold effective
    split_ifs
    · exact (measurable_closeAt _).comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  exact Measurable.ite (measurableSet_setOfPred.mpr hV)
    ((measurable_const.mul ((hF A ℓ v).comp hm)).div_const _) measurable_const

private theorem dom_congr {A B : Shapes k}
    (h : ∀ i, (ContactGraph.cycle k).odd i = false → A i = B i) (b : Bool) (j : I k) :
    dom k b A j = dom k b B j := by
  cases b
  · exact Finset.biUnion_congr rfl fun i hi => h i (Finset.mem_filter.mp hi).2.1
  · exact Finset.biUnion_congr rfl fun i hi => h i (Finset.mem_filter.mp hi).2

theorem dom_sub (A : Shapes k) (j : I k) : dom k false A j ⊆ dom k true A j := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩, hx⟩

variable {r : I k} {ω : Sample k} {ℓ : Contacts k} {v : Marks a} {A B : Shapes k}
  {b : Bool} {γ : ℝ}

theorem Valid.odd_eq (h : Valid (dom k b) r ω ℓ v A) (j : I k)
    (hj : (ContactGraph.cycle k).odd j = true) :
    (A j : Set X) = clusterOff (dom k b A j) (ω (some j)) (left j ℓ) := by
  obtain ⟨x,hx,he⟩ := h.1.1.2 j hj
  have hl := (labels_sub.mp (h.2 j)).1
  rw [he] at hl
  rw [he, clusterOff_of_notMem (Auxiliary227.not_mem_of_mem_cluster_closeAt' hx hl)]
  exact (cluster_eq_of_mem hl).symm

private theorem Valid.unique (h : Valid (dom k b) r ω ℓ v A)
    (h' : Valid (dom k b) r ω ℓ v B) : A = B := by
  have he : ∀ i, (ContactGraph.cycle k).odd i = false → A i = B i := by
    intro i hi
    obtain ⟨x,hx⟩ := h.1.1.1 i hi
    obtain ⟨y,hy⟩ := h'.1.1.1 i hi
    have hl := (labels_sub.mp (h.2 i)).1
    have hl' := (labels_sub.mp (h'.2 i)).1
    rw [← hx] at hl
    rw [← hy] at hl'
    apply Finset.coe_injective
    rw [← hx, ← hy, ← cluster_eq_of_mem hl, ← cluster_eq_of_mem hl']
  funext i
  cases hi : (ContactGraph.cycle k).odd i with
  | false => exact he i hi
  | true =>
    apply Finset.coe_injective
    rw [h.odd_eq i hi, h'.odd_eq i hi, dom_congr he]

def Large (m : ℝ) (S : Set X) : Prop := ENNReal.ofReal m ≤ (S.encard : ℝ≥0∞)

theorem large_iff (hz : 0 < zetaReal L β) (C : Finset X) :
    Large (flowLambda L β ^ γ * zetaReal L β) C ↔
      flowLambda L β ^ γ ≤ normalizedVolume L β C := by
  unfold Large normalizedVolume
  rw [le_div_iff₀ hz, ENNReal.ofReal_le_iff_le_toReal]
  simp [Set.encard_coe_eq_coe_finsetCard]

def cut (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (γ : ℝ) : Test a :=
  withCutoff L β (ContactGraph.cycle k) a γ fun _ _ _ _ => 1

theorem cut_eq (hz : 0 < zetaReal L β) (η) :
    cut L β a γ η A ℓ v =
      if ∀ i, Large (flowLambda L β ^ γ * zetaReal L β) (A i) then 1 else 0 := by
  simp only [cut, withCutoff, cutoffWeight, mul_one, large_iff hz]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def Retained (D : Domain k) (m : ℝ) (ω : Sample k) (ℓ : Contacts k) (v : Marks a)
    (A : Shapes k) : Prop :=
  ∀ j, (ContactGraph.cycle k).odd j = true →
    let H := clusterOff (D A j) (ω (some j)) (left j ℓ)
    (labels j ℓ v : Set X) ⊆ H ∧ Large m H

private theorem replace_odd {m : ℝ} {b' : Bool}
    (hr : (ContactGraph.cycle k).odd r = false)
    (hf : ∀ j : I k, ∀ x, (cluster (ω (some j)) x).Finite)
    (h : Valid (dom k b) r ω ℓ v A) (hA : ∀ i, Large m (A i))
    (ht : Retained (dom k b') m ω ℓ v A) :
    ∃ B, Valid (dom k b') r ω ℓ v B ∧ B r = A r ∧ ∀ i, Large m (B i) := by
  let H i := clusterOff (dom k b' A i) (ω (some i)) (left i ℓ)
  have hH (i : I k) : (H i).Finite :=
    (hf i (left i ℓ)).subset fun _ hx => Auxiliary13.mem_cluster_of_closeAt hx.2
  let B : Shapes k := fun i =>
    if (ContactGraph.cycle k).odd i then (hH i).toFinset else A i
  have he i (hi : (ContactGraph.cycle k).odd i = false) : B i = A i := by simp [B, hi]
  have ho i (hi : (ContactGraph.cycle k).odd i = true) : (B i : Set X) = H i := by simp [B, hi]
  refine ⟨B, ⟨⟨⟨?_, ?_⟩, by rw [he r hr]; exact h.1.2⟩, ?_⟩, he r hr, ?_⟩
  · intro i hi
    rw [he i hi]
    exact h.1.1.1 i hi
  · intro i hi
    erw [ho i hi, dom_congr he]
    have hx := (labels_sub.mp (ht i hi).1).1.1
    exact ⟨left i ℓ, hx, clusterOff_of_notMem hx _⟩
  · intro i
    cases hi : (ContactGraph.cycle k).odd i with
    | false => rw [he i hi]; exact h.2 i
    | true => rw [ho i hi]; exact (ht i hi).1
  · intro i
    cases hi : (ContactGraph.cycle k).odd i with
    | false => rw [he i hi]; exact hA i
    | true => rw [ho i hi]; exact (ht i hi).2

variable {ι : Type} [Fintype ι]

def Covers (b b' : Bool) (r : I k) (m : ℝ) (F : ι → Test a) : Prop :=
  ∀ ω ℓ v A, Valid (dom k b) r ω ℓ v A → (∀ i, Large m (A i)) →
    (∀ t, F t (effective (dom k b) ω A) A ℓ v < 1) →
    Retained (dom k b') m ω ℓ v A

private theorem bound_labels {b' : Bool} {F : ι → Test a}
    (hr : (ContactGraph.cycle k).odd r = false)
    (hz : 0 < zetaReal L β)
    (hc : Covers b b' r (flowLambda L β ^ γ * zetaReal L β) F)
    (hf : ∀ j : I k, ∀ x, (cluster (ω (some j)) x).Finite) (ℓ : Contacts k) (v : Marks a) :
    (∑' A, piece L (dom k b) r (cut L β a γ) ω ℓ v A) ≤
      (∑' B, piece L (dom k b') r (cut L β a γ) ω ℓ v B) +
        ∑ t, ∑' A, piece L (dom k b) r (F t) ω ℓ v A := by
  by_cases hex : ∃ A, Valid (dom k b) r ω ℓ v A
  · obtain ⟨A,hA⟩ := hex
    rw [tsum_eq_single A (fun B hB => by
      simp only [piece, ite_eq_right (fun h => hB (Valid.unique h hA))])]
    erw [piece, ite_eq_left hA, cut_eq hz]
    split_ifs with hlarge
    · by_cases ht : ∀ t, F t (effective (dom k b) ω A) A ℓ v < 1
      · obtain ⟨B,hB,he,hbig⟩ := replace_odd hr hf hA hlarge (hc ω ℓ v A hA hlarge ht)
        apply le_add_right
        refine le_trans ?_ (le_tsum _ B)
        erw [piece, ite_eq_left hB, cut_eq hz, ite_eq_left hbig, he]
      · obtain ⟨t,ht⟩ := not_forall.mp ht
        apply le_add_left
        refine le_trans ?_ (Finset.single_le_sum (f := fun t =>
          ∑' A, piece L (dom k b) r (F t) ω ℓ v A) (fun _ _ => zero_le) (Finset.mem_univ t))
        refine le_trans ?_ (le_tsum _ A)
        rw [piece, ite_eq_left hA]
        exact ENNReal.div_le_div_right (mul_le_mul_right (le_of_not_gt ht) _) _
    · simp
  · push Not at hex
    simp [piece, hex]

private theorem sum_as_tsum (f : ι → ℝ≥0∞) : ∑ i, f i = ∑' i, f i := tsum_fintype f |>.symm

private theorem sum_bound {X Y : Type} (f g : X → Y → ℝ≥0∞) (u : ι → X → Y → ℝ≥0∞)
    (h : ∀ x y, f x y ≤ g x y + ∑ i, u i x y) :
    (∑' x, ∑' y, f x y) ≤ (∑' x, ∑' y, g x y) + ∑ i, ∑' x, ∑' y, u i x y := by
  simp only [sum_as_tsum] at h ⊢
  rw [tsum_comm (f := fun i x => ∑' y, u i x y), ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [tsum_comm (f := fun i y => u i x y), ← tsum_add]
  exact tsum_le_tsum (h x)

theorem raw_bound {b' : Bool} {F : ι → Test a}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : (ContactGraph.cycle k).odd r = false)
    (hc : Covers b b' r (flowLambda L β ^ γ * zetaReal L β) F)
    (hm : ∀ t, Meas (F t)) :
    raw L β (dom k b) r (cut L β a γ) ≤ raw L β (dom k b') r (cut L β a γ) +
      ∑ t, raw L β (dom k b) r (F t) := by
  let μ := Measure.pi (fun _ : Option (I k) => percolationMeasure L β)
  have hf : ∀ᵐ ω ∂μ, ∀ j : I k, ∀ x, (cluster (ω (some j)) x).Finite :=
    ae_all_iff.mpr fun j => (measurePreserving_eval
      (fun _ : Option (I k) => percolationMeasure L β) (some j)).quasiMeasurePreserving.ae
        (Auxiliary45.ae_all_clusters_finite hβ)
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hmeas (t : ι) := meas_density (L := L) (hm t) (dom k b) r
  simp only [raw_eq]
  rw [sum_as_tsum, ← lintegral_tsum (fun t => (hmeas t).aemeasurable),
    ← lintegral_add_right _ (Measurable.tsum hmeas)]
  apply lintegral_mono_ae
  filter_upwards [hf] with ω hω
  rw [tsum_fintype]
  exact sum_bound _ _ (fun t ℓ v => ∑' A, piece L (dom k b) r (F t) ω ℓ v A)
    (bound_labels hr hz hc hω)

private theorem raw_reverse (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : (ContactGraph.cycle k).odd r = false) (a : I k → ℕ) (γ : ℝ) :
    raw L β (dom k true) r (cut L β a γ) ≤ raw L β (dom k false) r (cut L β a γ) := by
  let F : Empty → Test a := Empty.elim
  have h : Covers true false r (flowLambda L β ^ γ * zetaReal L β) F := by
    intro ω ℓ v A hA hbig _ j hj
    have hs : (A j : Set X) ⊆ clusterOff (dom k false A j) (ω (some j)) (left j ℓ) := by
      erw [hA.odd_eq j hj]
      exact Auxiliary227.clusterOff_mono (dom_sub A j) _ _
    exact ⟨(hA.2 j).trans hs, (hbig j).trans (by exact_mod_cast Set.encard_mono hs)⟩
  simpa using raw_bound hβ hr h (fun t => t.elim)

theorem raw_ie (F : Test a) :
    exposureIe L β (ContactGraph.cycle k) r a F =
    (raw L β (dom k false) r F).toReal / exposureUnit L β (ContactGraph.cycle k) a := rfl

theorem comparison {F : ι → Test a} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : (ContactGraph.cycle k).odd r = false)
    (hfin : raw L β (dom k false) r (fun _ _ _ _ => 1 : Test a) < ⊤)
    (hc : Covers false true r (flowLambda L β ^ γ * zetaReal L β) F)
    (hm : ∀ t, Meas (F t)) (h1 : ∀ t η A ℓ v, F t η A ℓ v ≤ 1) :
    0 ≤ deletionError L β (ContactGraph.cycle k) r a γ ∧
    deletionError L β (ContactGraph.cycle k) r a γ ≤
      ∑ t, exposureIe L β (ContactGraph.cycle k) r a (F t) := by
  have hu := Auxiliary164.exposureUnit_nonneg hβ (ContactGraph.cycle k) a
  have hf (G : Test a) (hg : ∀ η A ℓ v, G η A ℓ v ≤ 1) :
      raw L β (dom k false) r G ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hg)
  have hcut := hf (cut L β a γ) (by
    intro η A ℓ v
    simp only [cut, withCutoff, cutoffWeight, mul_one]
    exact Finset.prod_le_one fun i _ => by split <;> simp)
  have hrev := raw_reverse hβ hr a γ
  have hall := ne_top_of_le_ne_top hcut hrev
  have ht (t : ι) (_ : t ∈ Finset.univ) := hf (F t) (h1 t)
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hall, ENNReal.sum_ne_top.mpr ht⟩) (raw_bound hβ hr hc hm)
  rw [ENNReal.toReal_add hall (ENNReal.sum_ne_top.mpr ht), ENNReal.toReal_sum ht] at hl
  change 0 ≤ (raw L β (dom k false) r (cut L β a γ)).toReal / _ -
    (raw L β (dom k true) r (cut L β a γ)).toReal / exposureUnit L β (ContactGraph.cycle k) a ∧ _
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (ENNReal.toReal_mono hcut hrev) hu)
  · simp only [raw_ie, ← Finset.sum_div]
    exact sub_le_iff_le_add'.mpr (by
      have h := div_le_div_of_nonneg_right hl hu
      rw [add_div] at h
      exact h)

theorem finite_of_input (r : I k) (a : I k → ℕ)
    (h : exposureSum L β (ContactGraph.cycle k) r
      (fun ω A => ∀ i, if (ContactGraph.cycle k).odd i then (A i : Set X) ∈
        clustersOff ((ContactGraph.cycle k).evenNeighbourUnion A i) (ω (some i))
        else (A i : Set X) ∈ clusters (ω (some i)))
      (effective (dom k false)) a (fun _ _ _ _ => 1) < ⊤) :
    raw L β (dom k false) r (fun _ _ _ _ => 1 : Test a) < ⊤ := by
  have he : law (dom k false) = fun ω A => ∀ i,
      if (ContactGraph.cycle k).odd i then (A i : Set X) ∈
        clustersOff ((ContactGraph.cycle k).evenNeighbourUnion A i) (ω (some i))
        else (A i : Set X) ∈ clusters (ω (some i)) := by
    funext ω A
    apply propext
    constructor
    · intro h i
      cases hi : (ContactGraph.cycle k).odd i with
      | false => exact h.1 i hi
      | true => exact h.2 i hi
    · intro h
      constructor <;> intro i hi <;> simpa only [hi, Bool.false_eq_true, ite_false, ite_true,
        dom] using h i
  unfold raw
  rw [he]
  exact h

def near (A : Shapes k) (j : I k) : Finset X :=
  let arc := fun (i j : I k) => ((j.val + 2 * k) - i.val) % (2 * k)
  (Finset.univ.filter fun i => (ContactGraph.cycle k).odd i = false ∧
    min (arc i j) (arc j i) ≤ 897).biUnion A

def smallTest (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (α : ℝ) : Test a :=
  fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ α then 1 else 0

def nearTest (a : I k → ℕ) (m : ℝ) (j : I k) : Test a := fun η A ℓ v =>
  let B := clusterOff (near A j) (η j) (left j ℓ)
  if 4 * m ≤ ((A j).card : ℝ) ∧
    ((ℓ j).1 ∉ B ∨ (B.encard : ℝ≥0∞) < ENNReal.ofReal (2 * m) ∨ ∃ u, v j u ∉ B)
    then 1 else 0

def farTest (a : I k → ℕ) (m : ℝ) (j : I k) : Test a := fun η A ℓ v =>
  let B := clusterOff (near A j) (η j) (left j ℓ)
  let H := clusterOff ((ContactGraph.cycle k).evenUnion A) (η j) (left j ℓ)
  if (labels j ℓ v : Set X) ⊆ B ∧
    ENNReal.ofReal (2 * m) ≤ (B.encard : ℝ≥0∞) ∧
    (¬ (labels j ℓ v : Set X) ⊆ H ∨ (H.encard : ℝ≥0∞) < ENNReal.ofReal m)
    then 1 else 0

def losses (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (α m : ℝ) : Option (I k × Bool) → Test a
  | none => smallTest L β a α
  | some (j,b) => if (ContactGraph.cycle k).odd j then
      if b then farTest a m j else nearTest a m j
    else fun _ _ _ _ => 0

private theorem meas_sub {Ω : Type} [MeasurableSpace Ω] {f : Ω → Set X} (hf : Measurable f)
    (V : Finset X) : Measurable fun η => (V : Set X) ⊆ f η := by
  simp only [Set.subset_def]
  exact Measurable.forall fun x => measurable_const.imp hf.mem

theorem meas_losses (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (α m : ℝ) (t) :
    Meas (losses L β a α m t) := by
  intro A ℓ v
  cases t with
  | none => exact measurable_const
  | some p =>
    obtain ⟨j,b⟩ := p
    have hm (U : Finset X) : Measurable fun η : I k → Bond → Bool =>
        clusterOff U (η j) (left j ℓ) :=
      (Auxiliary108.measurable_clusterOff' U _).comp (measurable_pi_apply j)
    have hn := hm (near A j)
    have hh := hm ((ContactGraph.cycle k).evenUnion A)
    have hn' := Bridge.measurable_coe_encard.comp hn
    have hh' := Bridge.measurable_coe_encard.comp hh
    simp only [losses]
    split_ifs
    · apply Measurable.ite _ measurable_const measurable_const
      exact measurableSet_setOfPred.mpr ((meas_sub hn _).and
        ((measurableSet_setOfPred.mp (measurableSet_le measurable_const hn')).and
        ((meas_sub hh _).not.or (measurableSet_setOfPred.mp (measurableSet_lt hh' measurable_const)))))
    · apply Measurable.ite _ measurable_const measurable_const
      exact measurableSet_setOfPred.mpr (measurable_const.and (hn.mem.not.or
        ((measurableSet_setOfPred.mp (measurableSet_lt hn' measurable_const)).or
          (Measurable.exists fun _ => hn.mem.not))))
    · exact measurable_const

theorem losses_le_one (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (α m : ℝ) (t η A ℓ v) :
    losses L β a α m t η A ℓ v ≤ 1 := by
  rcases t with _ | ⟨j,b⟩
  · simp only [losses, smallTest]; split <;> simp
  · simp only [losses]
    split_ifs <;> simp [farTest, nearTest] <;> split <;> simp

private theorem pass {m : ℝ} (hm : 0 < m) (j : I k) (η : I k → Bond → Bool)
    (hA : 4 * m ≤ ((A j).card : ℝ))
    (hn : nearTest a m j η A ℓ v < 1) (hf : farTest a m j η A ℓ v < 1) :
    let H := clusterOff ((ContactGraph.cycle k).evenUnion A) (η j) (left j ℓ)
    (labels j ℓ v : Set X) ⊆ H ∧ Large m H := by
  let B := clusterOff (near A j) (η j) (left j ℓ)
  have hgood : ¬ ((ℓ j).1 ∉ B ∨ (B.encard : ℝ≥0∞) < ENNReal.ofReal (2 * m) ∨
      ∃ u, v j u ∉ B) := by
    intro hbad
    unfold nearTest at hn
    dsimp only at hn
    rw [ite_eq_left ⟨hA, hbad⟩] at hn
    exact lt_irrefl _ hn
  push Not at hgood
  have hl : left j ℓ ∈ B := by
    by_cases hx : left j ℓ ∈ near A j
    · have hem : B = ∅ := clusterOff_of_mem hx _
      have h := hgood.2.1
      rw [hem, Set.encard_empty] at h
      exact absurd h (not_le.mpr (by simpa using ENNReal.ofReal_pos.mpr (show 0 < 2*m by positivity)))
    · exact ⟨hx, mem_cluster_self _ _⟩
  have hs : (labels j ℓ v : Set X) ⊆ B := labels_sub.mpr ⟨hl,hgood.1,hgood.2.2⟩
  dsimp only [Large]
  by_contra! h
  unfold farTest at hf
  dsimp only at hf
  rw [ite_eq_left ⟨hs,hgood.2.1,or_iff_not_imp_left.mpr (fun hh => h (not_not.mp hh))⟩] at hf
  exact lt_irrefl _ hf

theorem covers (r : I k) (a : I k → ℕ) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) {α : ℝ} (hα : 4 * flowLambda L β ^ γ ≤ flowLambda L β ^ α) :
    Covers false true r (flowLambda L β ^ γ * zetaReal L β)
      (losses L β a α (flowLambda L β ^ γ * zetaReal L β)) := by
  intro ω ℓ v A _ _ h j hj
  let m := flowLambda L β ^ γ * zetaReal L β
  let η := effective (dom k false) ω A
  have hs : flowLambda L β ^ α ≤ normalizedVolume L β (A j) := by
    by_contra! hlt
    have h0 := h none
    simp only [losses, smallTest] at h0
    rw [ite_eq_left ⟨j,hlt⟩] at h0
    exact lt_irrefl _ h0
  have hA : 4 * m ≤ ((A j).card : ℝ) := by
    have h₀ := (le_div_iff₀ hz).mp (hα.trans hs)
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      mul_assoc] at h₀
    exact h₀
  have hn : nearTest a m j η A ℓ v < 1 := by
    simpa only [losses, hj, ite_true, Bool.false_eq_true, ite_false] using h (some (j,false))
  have hf : farTest a m j η A ℓ v < 1 := by
    simpa only [losses, hj, ite_true] using h (some (j,true))
  have hp := pass (by unfold m; positivity) j η hA hn hf
  have he : clusterOff ((ContactGraph.cycle k).evenUnion A) (η j) (left j ℓ) =
      clusterOff (dom k true A j) (ω (some j)) (left j ℓ) := by
    simp only [η, effective, hj, ite_true]
    exact Auxiliary108.clusterOff_absorb (dom_sub A j) _ _
  dsimp only at hp
  rw [he] at hp
  exact hp

theorem estimate {α E : ℝ} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : (ContactGraph.cycle k).odd r = false)
    (hl : 0 < flowLambda L β) (hα : 4 * flowLambda L β ^ γ ≤ flowLambda L β ^ α)
    (hfin : raw L β (dom k false) r (fun _ _ _ _ => 1 : Test a) < ⊤)
    (hE : 0 ≤ E)
    (hs : exposureIe L β (ContactGraph.cycle k) r a (smallTest L β a α) ≤ E)
    (hn : ∀ j, (ContactGraph.cycle k).odd j = true →
      exposureIe L β (ContactGraph.cycle k) r a
        (nearTest a (flowLambda L β ^ γ * zetaReal L β) j) ≤ E)
    (hf : ∀ j, (ContactGraph.cycle k).odd j = true →
      exposureIe L β (ContactGraph.cycle k) r a
        (farTest a (flowLambda L β ^ γ * zetaReal L β) j) ≤ E) :
    0 ≤ deletionError L β (ContactGraph.cycle k) r a γ ∧
      deletionError L β (ContactGraph.cycle k) r a γ ≤
        Fintype.card (Option (I k × Bool)) * E := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have h := comparison hβ hr hfin (covers r a hz hl hα)
    (meas_losses _ _ _ _ _) (losses_le_one _ _ _ _ _)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  rintro (_ | ⟨j,b⟩) _
  · exact hs
  · cases hj : (ContactGraph.cycle k).odd j with
    | true =>
      cases b
      · simp only [losses, hj, ite_true, Bool.false_eq_true, ite_false]
        exact hn j hj
      · simp only [losses, hj, ite_true]
        exact hf j hj
    | false =>
      simp only [losses, hj, Bool.false_eq_true, ite_false, raw_ie, raw_eq]
      simpa [density, piece] using hE

end
end Auxiliary1290
end Z6
