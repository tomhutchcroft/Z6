module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.ConditionalAlternatingExposureChainAux
public import Z6.Proofs.ConditionalAlternatingExposureChainAux4
public import Z6.Proofs.ConditionalAlternatingExposureChainAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4

/-!
# Sequential exposure of the odd clusters: `I ≤ I^all`

Both exposure sums are expanded over recorded cells. For fixed even cells the odd cells of `I` are
distinct cells of one configuration in the complement of the even union, those of `I^all`
independent cells there; the comparison at fixed labels is the sequential comparison, with the
root cell held fixed when the root is odd.
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

@[expose] public section

namespace Z6
namespace Auxiliary2410.Chain

open Auxiliary164.Ex

abbrev Site := Fin 6 → ℤ
abbrev FS := Finset Site × Finset Bond

variable {g : ContactGraph}

/-- The domain of position `i` in `I^all`. -/
def domI (g : ContactGraph) (A : Fin g.n → Finset Site) (i : Fin g.n) : Set Site :=
  if g.odd i then Set.univ \ (g.evenUnion A : Set Site) else Set.univ

/-- The cell event of `I^all`. -/
def atomP (g : ContactGraph) (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) :
    Set (Option (Fin g.n) → Bond → Bool) :=
  Set.univ.pi fun o => Option.elim o Set.univ fun i => cell (domI g A i) (A i) (B i)

theorem meas_atomP (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) :
    MeasurableSet (atomP g A B) := by
  apply MeasurableSet.univ_pi
  rintro (_ | i)
  · exact MeasurableSet.univ
  · exact meas_cell _ _ _

theorem lawD_iff (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset Site) :
    lawD g (DIall g) ω A ↔ ∀ i, hit (domI g A i) (A i) (ω (some i)) := by
  unfold lawD domI DIall
  constructor
  · rintro ⟨he, ho⟩ i
    by_cases h : g.odd i = true
    · rw [ite_eq_left h, hit_off]; exact ho i h
    · rw [ite_eq_right h, hit_all]; exact he i (by simpa using h)
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i
      rw [ite_eq_right (by simp [hi]), hit_all] at this
      exact this
    · have := h i
      rw [ite_eq_left hi, hit_off] at this
      exact this

theorem etaD_eq (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset Site) :
    etaD g (DIall g) ω A = fun i => cut (domI g A i) (ω (some i)) := by
  funext i
  unfold etaD domI DIall
  by_cases h : g.odd i = true
  · rw [ite_eq_left h, ite_eq_left h, cut_off]
  · rw [ite_eq_right h, ite_eq_right h, cut_all]

theorem mem_atomP (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond)
    (ω : Option (Fin g.n) → Bond → Bool) :
    ω ∈ atomP g A B ↔ lawD g (DIall g) ω A ∧
      ∀ i, records (A i) (B i) (etaD g (DIall g) ω A i) := by
  rw [lawD_iff, etaD_eq]
  simp only [atomP, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    exact ⟨fun i => ((mem_cell _ _ _ _).mp (h (some i))).1,
      fun i => ((mem_cell _ _ _ _).mp (h (some i))).2⟩
  · rintro ⟨h1, h2⟩ (_ | i)
    · exact Set.mem_univ _
    · exact (mem_cell _ _ _ _).mpr ⟨h1 i, h2 i⟩

/-- Expansion of the `I^all` sum over recorded cells. -/
theorem iall_expand (L : ℕ) (β : ℝ≥0) (root : Fin g.n) {a : Fin g.n → ℕ}
    (F : LabelledTest g a) (hF : Internal F) :
    exposureSum L β g root (lawD g (DIall g)) (etaD g (DIall g)) a F =
      ∑' A : Fin g.n → Finset Site, ∑' B : Fin g.n → Finset Bond, coeff L root F A B *
        ∏ i, percolationMeasure L β (cell (domI g A i) (A i) (B i)) := by
  let f := fun (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) =>
    (atomP g A B).indicator (fun _ => coeff L root F A B)
  have hm (A B) : Measurable (f A B) := measurable_const.indicator (meas_atomP _ _)
  calc
    _ = ∫⁻ ω, ∑' A, ∑' B, f A B ω
          ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
      unfold exposureSum
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      choose B hB using fun i => exists_records (A i) (etaD g (DIall g) ω A i)
      rw [tsum_eq_single B]
      · simp only [f]
        rw [Set.indicator_apply, mem_atomP, weight_eq L F hF _ A B hB]
        simp [coeff, hB, ite_and]
      · intro C hC
        apply Set.indicator_of_notMem
        intro h
        have hc := ((mem_atomP _ _ _).mp h).2
        apply hC
        funext i
        exact Finset.ext fun e => (hc i e).trans (hB i e).symm
    _ = _ := by
      rw [lintegral_tsum fun A => (Measurable.tsum (hm A)).aemeasurable]
      refine tsum_congr fun A => ?_
      rw [lintegral_tsum fun B => (hm A B).aemeasurable]
      refine tsum_congr fun B => ?_
      rw [lintegral_indicator_const (meas_atomP _ _), atomP, Measure.pi_pi,
        Fintype.prod_option]
      simp

/-- The law of `I`. -/
abbrev lawI (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
    (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
    ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j

/-- The effective configurations of `I`. -/
noncomputable abbrev etaI (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool :=
  fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)

/-- Expansion of the `I` sum over recorded cells. -/
theorem i_expand (L : ℕ) (β : ℝ≥0) (root : Fin g.n) {a : Fin g.n → ℕ}
    (F : LabelledTest g a) (hF : Internal F) :
    exposureSum L β g root (lawI g) (etaI g) a F =
      ∑' A : Fin g.n → Finset Site, ∑' B : Fin g.n → Finset Bond, coeff L root F A B *
        (percolationMeasure L β (joint g (Set.univ \ (g.evenUnion A : Set Site)) A B) *
          ∏ i, if g.odd i = false then percolationMeasure L β (cell Set.univ (A i) (B i))
            else 1) := by
  rw [expand L β root F hF (fun _ => Set.univ) (fun A => Set.univ \ (g.evenUnion A : Set Site))
    (lawI g) (etaI g) ?_ ?_]
  · refine tsum_congr fun A => tsum_congr fun B => ?_
    congr 1
    unfold lawMeasure atom
    rw [Measure.pi_pi, Fintype.prod_option]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sides]
    split_ifs
    · rfl
    · exact measure_univ
  · intro ω A
    simp only [valid, hit_all, hit_off, lawI, ContactGraph.parityClass, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h1 i hi, fun i hi => h2 i hi, (inj A).mpr h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h1 i hi, fun i hi => h2 i hi, (inj A).mp h3⟩
  · intro ω A
    funext i
    simp only [etaI, effective, cut_all, cut_off]

/-- The label-resolved coefficient. -/
noncomputable def tl (L : ℕ) (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (S : Fin g.n → FS) :
    ℝ≥0∞ :=
  if (0 : Site) ∈ (S root).1 then
    wJ L g ℓ (fun i => (S i).1) * wV g a v (fun i => (S i).1) *
      F (readMarks fun i => (S i).2) (fun i => (S i).1) ℓ v * (((S root).1).card : ℝ≥0∞)⁻¹
  else 0

theorem coeff_eq (L : ℕ) (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a)
    (S : Fin g.n → FS) :
    coeff L root F (fun i => (S i).1) (fun i => (S i).2) = ∑' ℓ, ∑' v, tl L root F ℓ v S := by
  unfold coeff tl
  split_ifs with h
  · rw [div_eq_mul_inv, labelledWeight, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    rw [← ENNReal.tsum_mul_right]
    rfl
  · simp

theorem tl_mono (L : ℕ) (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a)
    (hmono : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → F η A ℓ v ≤ F η' A' ℓ v)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (S S' : Fin g.n → FS)
    (h : ∀ i, S i ≤ S' i) (he : ∀ i, g.odd i = false → S i = S' i) (hr : S root = S' root) :
    tl L root F ℓ v S ≤ tl L root F ℓ v S' := by
  unfold tl
  rw [hr]
  split_ifs with h0
  · have hsub : ∀ i, (S i).1 ⊆ (S' i).1 := fun i => (h i).1
    have h1 := wJ_mono L g ℓ hsub
    have h2 := wV_mono g a v hsub
    have h3 : F (readMarks fun i => (S i).2) (fun i => (S i).1) ℓ v ≤
        F (readMarks fun i => (S' i).2) (fun i => (S' i).1) ℓ v := by
      refine hmono _ _ _ _ ℓ v (fun i hi => ?_) (fun i _ => ⟨hsub i, fun e => ?_⟩)
      · refine ⟨show (S' i).1 = (S i).1 by rw [he i hi], ?_⟩
        funext e
        show decide (e ∈ (S' i).2) = decide (e ∈ (S i).2)
        rw [he i hi]
      · simp only [readMarks]
        by_cases hb : e ∈ (S i).2
        · simp [hb, (h i).2 hb]
        · simp [hb]
    gcongr
  · exact le_rfl

theorem tl_pin (L : ℕ) (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (S : Fin g.n → FS)
    (h : tl L root F ℓ v S ≠ 0) (i : Fin g.n) (hi : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) :
    pt ℓ i hi ∈ (S i).1 := by
  unfold tl at h
  split_ifs at h
  · exact pt_mem L ℓ (fun i => (S i).1) i hi
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  · exact absurd rfl h

/-- A cell tuple from its even and odd parts. -/
def comb (g : ContactGraph) (Se : {i // ¬ g.odd i = true} → FS)
    (So : {i // g.odd i = true} → FS) : Fin g.n → FS :=
  (Equiv.piEquivPiSubtypeProd (fun i => g.odd i = true) (fun _ => FS)).symm (So, Se)

theorem comb_odd (Se : {i // ¬ g.odd i = true} → FS) (So : {i // g.odd i = true} → FS)
    (i : Fin g.n) (h : g.odd i = true) : comb g Se So i = So ⟨i, h⟩ := by
  simp [comb, Equiv.piEquivPiSubtypeProd, h]

theorem comb_even (Se : {i // ¬ g.odd i = true} → FS) (So : {i // g.odd i = true} → FS)
    (i : Fin g.n) (h : ¬ g.odd i = true) : comb g Se So i = Se ⟨i, h⟩ := by
  simp [comb, Equiv.piEquivPiSubtypeProd, h]

theorem sum_split (Φ Ψ : (Fin g.n → FS) → ℝ≥0∞)
    (h : ∀ Se, ∑' So, Φ (comb g Se So) ≤ ∑' So, Ψ (comb g Se So)) :
    ∑' S, Φ S ≤ ∑' S, Ψ S := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => g.odd i = true) (fun _ => FS)
  have key : ∀ F : ({i // g.odd i = true} → FS) × ({i // ¬ g.odd i = true} → FS) → ℝ≥0∞,
      ∑' c, F c = ∑' Se, ∑' So, F (So, Se) := fun F =>
    (tsum_prod (f := fun So Se => F (So, Se))).trans tsum_comm
  rw [← e.symm.tsum_eq, ← e.symm.tsum_eq, key, key]
  exact tsum_le_tsum h

theorem sum_AB (f : (Fin g.n → Finset Site) → (Fin g.n → Finset Bond) → ℝ≥0∞) :
    ∑' A, ∑' B, f A B = ∑' S : Fin g.n → FS, f (fun i => (S i).1) (fun i => (S i).2) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin g.n) (fun _ => Finset Site) (fun _ => Finset Bond)
  exact (tsum_prod (f := f)).symm.trans (e.tsum_eq (fun p => f p.1 p.2)).symm

theorem evenUnion_comb (Se : {i // ¬ g.odd i = true} → FS) (So So' : {i // g.odd i = true} → FS) :
    g.evenUnion (fun i => (comb g Se So i).1) = g.evenUnion (fun i => (comb g Se So' i).1) := by
  unfold ContactGraph.evenUnion
  refine Finset.biUnion_congr rfl fun j hj => ?_
  have hj' : ¬ g.odd j = true := by simpa using hj
  rw [comb_even Se So j hj', comb_even Se So' j hj']

theorem joint_comb (Se : {i // ¬ g.odd i = true} → FS) (So : {i // g.odd i = true} → FS)
    (D : Set Site) :
    joint g D (fun i => (comb g Se So i).1) (fun i => (comb g Se So i).2) =
      Seq.distinctCellsI D So := by
  ext ω
  simp only [joint, Seq.distinctCellsI, Set.mem_ofPred_eq]
  rw [inj]
  simp only [ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => Subtype.ext (h1 i j i.2 j.2 ?_), fun i => ?_⟩
    · rw [comb_odd Se So i i.2, comb_odd Se So j j.2]; exact hij
    · have := h2 i i.2
      rwa [comb_odd Se So i i.2] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · rw [comb_odd Se So i hi, comb_odd Se So j hj] at hij
      exact congrArg Subtype.val (h1 hij)
    · rw [comb_odd Se So i hi]; exact h2 ⟨i, hi⟩

theorem prod_dom (L : ℕ) (β : ℝ≥0) (Se : {i // ¬ g.odd i = true} → FS)
    (So : {i // g.odd i = true} → FS) :
    ∏ i, percolationMeasure L β (cell (domI g (fun i => (comb g Se So i).1) i)
        (comb g Se So i).1 (comb g Se So i).2) =
      (∏ i, if g.odd i = false then percolationMeasure L β
          (cell Set.univ (comb g Se So i).1 (comb g Se So i).2) else 1) *
        ∏ i : {i // g.odd i = true}, percolationMeasure L β (cell
          (Set.univ \ (g.evenUnion (fun i => (comb g Se So i).1) : Set Site)) (So i).1 (So i).2) := by
  have h2 : ∏ i : {i // g.odd i = true}, percolationMeasure L β (cell
      (Set.univ \ (g.evenUnion (fun i => (comb g Se So i).1) : Set Site)) (So i).1 (So i).2) =
      ∏ i, if g.odd i = true then percolationMeasure L β (cell
        (Set.univ \ (g.evenUnion (fun i => (comb g Se So i).1) : Set Site))
          (comb g Se So i).1 (comb g Se So i).2) else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype (Finset.univ.filter fun i => g.odd i = true)
      (p := fun i => g.odd i = true) (fun i => by simp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [comb_odd Se So i i.2]
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold domI
  by_cases h : g.odd i = true
  · simp [h]
  · simp [h]

theorem E_comb (L : ℕ) (β : ℝ≥0) (Se : {i // ¬ g.odd i = true} → FS)
    (So So' : {i // g.odd i = true} → FS) :
    (∏ i, if g.odd i = false then percolationMeasure L β
          (cell Set.univ (comb g Se So i).1 (comb g Se So i).2) else 1) =
      ∏ i, if g.odd i = false then percolationMeasure L β
          (cell Set.univ (comb g Se So' i).1 (comb g Se So' i).2) else 1 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : g.odd i = false
  · have h' : ¬ g.odd i = true := by simp [h]
    rw [comb_even Se So i h', comb_even Se So' i h']
  · simp [h]

theorem two_le_of_ne {i j : Fin g.n} (h : i ≠ j) : 2 ≤ g.n := by
  have h1 := i.isLt
  have h2 := j.isLt
  have : i.val ≠ j.val := fun h' => h (Fin.ext h')
  omega

/-- The comparison at fixed even cells and fixed labels. -/
theorem per_label {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a)
    (hmono : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → F η A ℓ v ≤ F η' A' ℓ v)
    (D : Set Site) (Se : {i // ¬ g.odd i = true} → FS)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) :
    (∑' So, percolationMeasure L β (Seq.distinctCellsI D So) * tl L root F ℓ v (comb g Se So)) ≤
      ∑' So, (∏ i, percolationMeasure L β (cell D (So i).1 (So i).2)) *
        tl L root F ℓ v (comb g Se So) := by
  let r : {i // g.odd i = true} → Site := fun i =>
    if h : 2 ≤ g.n then pt ℓ i.1 (hinc_all g hg h i.1) else 0
  have hpin : ∀ So, tl L root F ℓ v (comb g Se So) ≠ 0 → ∀ i : {i // g.odd i = true},
      i.1 ≠ root → r i ∈ (So i).1 := by
    intro So hS i hi
    have h2 := two_le_of_ne hi
    simp only [r, dite_eq_left h2]
    have := tl_pin L root F ℓ v (comb g Se So) hS i.1 (hinc_all g hg h2 i.1)
    rwa [comb_odd Se So i.1 i.2] at this
  have hle : ∀ So So' : {i // g.odd i = true} → FS, So ≤ So' →
      ∀ i, comb g Se So i ≤ comb g Se So' i := by
    intro So So' h i
    by_cases hi : g.odd i = true
    · rw [comb_odd Se So i hi, comb_odd Se So' i hi]; exact h ⟨i, hi⟩
    · rw [comb_even Se So i hi, comb_even Se So' i hi]
  have heq : ∀ So So' : {i // g.odd i = true} → FS, ∀ i, g.odd i = false →
      comb g Se So i = comb g Se So' i := by
    intro So So' i hi
    have hi' : ¬ g.odd i = true := by simp [hi]
    rw [comb_even Se So i hi', comb_even Se So' i hi']
  by_cases hr : g.odd root = true
  · refine Root.compare_rooted hβ D ⟨root, hr⟩ r (fun So => tl L root F ℓ v (comb g Se So))
      (fun So So' h0 h => tl_mono L root F hmono ℓ v _ _ (hle So So' h) (heq So So') ?_)
      (fun So hS i hi => hpin So hS i fun h => hi (Subtype.ext h))
    rw [comb_odd Se So root hr, comb_odd Se So' root hr]
    exact h0
  · refine Seq.compare_marked hβ D (fun _ => D) (fun _ => subset_rfl) r
      (fun So => tl L root F ℓ v (comb g Se So))
      (fun So So' h => tl_mono L root F hmono ℓ v _ _ (hle So So' h) (heq So So') ?_)
      (fun So hS i => hpin So hS i fun h => hr (h ▸ i.2))
    rw [comb_even Se So root hr, comb_even Se So' root hr]

/-- Sequential exposure: `I ≤ I^all` as exposure sums. -/
theorem i_le_iall_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) {a : Fin g.n → ℕ} (F : LabelledTest g a) (hF : Internal F)
    (hmono : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → F η A ℓ v ≤ F η' A' ℓ v) :
    exposureSum L β g root (lawI g) (etaI g) a F ≤
      exposureSum L β g root (lawD g (DIall g)) (etaD g (DIall g)) a F := by
  rw [i_expand L β root F hF, iall_expand L β root F hF, sum_AB, sum_AB]
  refine sum_split _ _ fun Se => ?_
  let So0 : {i // g.odd i = true} → FS := fun _ => (∅, ∅)
  let O : Set Site := Set.univ \ (g.evenUnion (fun i => (comb g Se So0 i).1) : Set Site)
  let E0 := ∏ i, if g.odd i = false then percolationMeasure L β
    (cell Set.univ (comb g Se So0 i).1 (comb g Se So0 i).2) else 1
  have s1 : ∀ So, coeff L root F (fun i => (comb g Se So i).1) (fun i => (comb g Se So i).2) *
      (percolationMeasure L β (joint g (Set.univ \
        (g.evenUnion (fun i => (comb g Se So i).1) : Set Site))
        (fun i => (comb g Se So i).1) (fun i => (comb g Se So i).2)) *
      ∏ i, if g.odd i = false then percolationMeasure L β
        (cell Set.univ (comb g Se So i).1 (comb g Se So i).2) else 1) =
      (∑' ℓ, ∑' v, percolationMeasure L β (Seq.distinctCellsI O So) *
        tl L root F ℓ v (comb g Se So)) * E0 := by
    intro So
    rw [evenUnion_comb Se So So0, joint_comb, E_comb L β Se So So0, coeff_eq]
    simp_rw [ENNReal.tsum_mul_left]
    ring
  have s2 : ∀ So, coeff L root F (fun i => (comb g Se So i).1) (fun i => (comb g Se So i).2) *
      ∏ i, percolationMeasure L β (cell (domI g (fun i => (comb g Se So i).1) i)
        (comb g Se So i).1 (comb g Se So i).2) =
      (∑' ℓ, ∑' v, (∏ i, percolationMeasure L β (cell O (So i).1 (So i).2)) *
        tl L root F ℓ v (comb g Se So)) * E0 := by
    intro So
    rw [prod_dom, evenUnion_comb Se So So0, E_comb L β Se So So0, coeff_eq]
    simp_rw [ENNReal.tsum_mul_left]
    ring
  simp_rw [s1, s2, ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  rw [tsum_comm, tsum_comm (f := fun So ℓ => ∑' v, (∏ i, percolationMeasure L β
    (cell O (So i).1 (So i).2)) * tl L root F ℓ v (comb g Se So))]
  refine tsum_le_tsum fun ℓ => ?_
  rw [tsum_comm, tsum_comm (f := fun So v => (∏ i, percolationMeasure L β
    (cell O (So i).1 (So i).2)) * tl L root F ℓ v (comb g Se So))]
  exact tsum_le_tsum fun v => per_label hβ hg root F hmono O Se ℓ v

theorem DIall_eq_Dnil_of_no_even (h : ∀ j, g.odd j = true) : DIall g = Dnil g := by
  funext A i
  have hf : (Finset.univ.filter fun j => g.odd j = false) = ∅ :=
    Finset.filter_false_of_mem fun j _ => by simp [h j]
  unfold DIall Dnil ContactGraph.evenUnion
  rw [hf]
  rfl

/-- Finiteness of the untested `I^all` sum. -/
theorem iall_one_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    exposureSum L β g root (lawD g (DIall g)) (etaD g (DIall g)) a (fun _ _ _ _ => 1) < ⊤ := by
  have hnil : ∀ r : Fin g.n,
      exposureSum L β g r (lawD g (Dnil g)) (etaD g (Dnil g)) a (fun _ _ _ _ => 1) < ⊤ := by
    intro r
    refine Auxiliary164.raw_finite hβ g r a (Auxiliary164.conn_of_hg g hg) _ _ ∅ fun ω A hA => ⟨by simp, ?_⟩
    intro i _
    rw [Finset.biUnion_empty]
    by_cases h : g.odd i = true
    · exact hA.2 i h
    · rw [Auxiliary2976.AlternatingCycleLocalPathTestBound.clustersOff_empty']
      exact hA.1 i (by simpa using h)
  have hmono : ∀ (η η' : Fin g.n → Bond → Bool) (A A' : Fin g.n → Finset (Fin 6 → ℤ))
      (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) →
      (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) η A ℓ v ≤
        (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) η' A' ℓ v :=
    fun _ _ _ _ _ _ _ _ => le_rfl
  by_cases hev : ∃ j, g.odd j = false
  · obtain ⟨j, hj⟩ := hev
    have hinc : ∀ i, g.odd i = true → ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i :=
      fun i hi => hinc_all g hg (two_le_of_parities g hi hj) i
    have hdom : ∀ r : Fin g.n, g.odd r = false →
        exposureSum L β g r (lawD g (DIall g)) (etaD g (DIall g)) a (fun _ _ _ _ => 1) < ⊤ :=
      fun r hr => lt_of_le_of_lt (exposureSum_dom L β hβ g r a (DIall g) (Dnil g) hinc
        (fun _ _ => Finset.empty_subset _) (DIall_even g) (fun _ _ _ => rfl) _ (Or.inl hr) hmono)
        (hnil r)
    by_cases hr : g.odd root = true
    · rw [exposureSum_lawD_reroot L β g (hinc_all g hg (two_le_of_parities g hr hj)) root j a
        (DIall g) (DIall_shA g) _ (fun _ _ _ _ _ => rfl) (fun _ _ _ => measurable_const)]
      exact hdom j hj
    · exact hdom root (by simpa using hr)
  · push Not at hev
    rw [DIall_eq_Dnil_of_no_even (fun j => by simpa using hev j)]
    exact hnil root

/-- Sequential exposure: `I ≤ I^all`, unguarded. -/
theorem i_le_iall {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a) (hF : Internal F)
    (hF1 : ∀ η A ℓ v, F η A ℓ v ≤ 1)
    (hmono : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → F η A ℓ v ≤ F η' A' ℓ v) :
    exposureI L β g root a F ≤ exposureIall L β g root a F := by
  have hfin : exposureSum L β g root (lawD g (DIall g)) (etaD g (DIall g)) a F < ⊤ :=
    lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ a F (fun _ _ _ _ => 1) hF1)
      (iall_one_finite hβ hg root a)
  unfold exposureI exposureIall
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin.ne (i_le_iall_sum hβ hg root F hF hmono))
    (Auxiliary164.exposureUnit_nonneg hβ g a)

theorem cutProd_internal {L : ℕ} {β : ℝ≥0} {a : Fin g.n → ℕ} {γ : ℝ}
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞) :
    Internal (cutProd L β g a γ b f) := by
  intro η η' A ℓ v he
  unfold cutProd withCutoff
  have hs : ∀ i, stt η A i = stt η' A i := fun i => by
    refine Prod.ext rfl (Set.ext fun e => and_congr_left fun h => ?_)
    rw [he i e h]
  simp only [hs]

theorem cutJoint_internal {L : ℕ} {β : ℝ≥0} {a : Fin g.n → ℕ} {γ : ℝ}
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (h : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) →
      ({j : Fin g.n // g.odd j = true} → Finset (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞) :
    Internal (cutJoint L β g a γ b f h) := by
  intro η η' A ℓ v he
  unfold cutJoint withCutoff
  have hs : ∀ i, stt η A i = stt η' A i := fun i => by
    refine Prod.ext rfl (Set.ext fun e => and_congr_left fun h => ?_)
    rw [he i e h]
  simp only [hs]

end Auxiliary2410.Chain
end Z6
