module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.StoppedGrowthLowerBound

/-!
# Fixed rank crude cycle bound

cyc:crude-bound
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary372

abbrev Site := Fin 6 → ℤ
abbrev Conf := Bond → Bool
abbrev Shape := Set Site
variable {L r : ℕ} {β : ℝ≥0}

noncomputable def size (A : Shape) : ℝ≥0∞ := A.encard

noncomputable def root (A : Shape) (x : Site) : ℝ≥0∞ := if x ∈ A then (size A)⁻¹ else 0

def good (ω : Conf) (q : Fin r → Shape) :=
  (∀ j, q j ∈ clusters ω) ∧ Function.Injective q ∧ ∀ j, (q j).Finite

noncomputable def atom (L : ℕ) (a : Fin r → ℕ) (q : Fin r → Shape) :=
  cycleWeight L q * ∏ j, size (q j) ^ a j

noncomputable def row (F : (Fin r → Shape) → ℝ≥0∞) (i : Fin r) (ω : Conf) :=
  ∑' q : Fin r → Shape, if good ω q then F q * root (q i) 0 else 0

theorem size_sum {A : Shape} (h : A.Finite) (hne : A.Nonempty) :
    ∑' x, root A x = 1 := by
  have h0 : size A ≠ 0 := by simp [size, hne.ne_empty]
  have ht : size A ≠ ⊤ := by simp [size, h.encard_eq_coe_toFinset_card]
  change (∑' x, A.indicator (fun _ => (size A)⁻¹) x) = 1
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  exact ENNReal.mul_inv_cancel h0 ht

theorem good_meas (q : Fin r → Shape) : MeasurableSet {ω | good ω q} := by
  have h (j : Fin r) : MeasurableSet {ω | q j ∈ clusters ω} := by
    simp only [clusters, Set.mem_range, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  simp only [good, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter h).inter ((MeasurableSet.const _).inter (MeasurableSet.iInter fun _ => MeasurableSet.const _))

theorem root_mem {ω : Conf} {A : Shape} (h : A ∈ clusters ω) (x : Site) :
    x ∈ A ↔ A = cluster ω x := by
  rcases h with ⟨z, rfl⟩
  exact ⟨fun hx => (cluster_eq_of_mem hx).symm, fun hx => hx.symm ▸ mem_cluster_self ω x⟩

theorem cycle_row [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) :
    cycleSum L β r a = ∫⁻ ω, row (atom L a) 0 ω ∂percolationMeasure L β := by
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω => ?_)
  change (∑' q : cycleTuples r ω (cluster ω 0), atom L a q.val) /
    size (cluster ω 0) = _
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_subtype _ (fun q =>
    atom L a q * (size (cluster ω 0))⁻¹)]
  refine tsum_congr fun q => ?_
  by_cases hq : ∀ j, q j ∈ clusters ω
  · have hf (j) : (q j).Finite := by obtain ⟨x,hx⟩ := hq j; rw [← hx]; exact hω _
    simp only [Set.indicator, cycleTuples, Set.mem_ofPred_eq, good, hq, hf,
      root, root_mem (hq 0)]
    split_ifs <;> first | rfl | simp_all
  · simp [Set.indicator, cycleTuples, good, hq]

def tr (z : Site) : Equiv.Perm Shape where
  toFun A := (· + z) '' A
  invFun A := (· - z) '' A
  left_inv A := by beta_reduce; rw [Set.image_image]; simp
  right_inv A := by beta_reduce; rw [Set.image_image]; simp

theorem good_tr (z : Site) (ω : Conf) (q : Fin r → Shape) :
    good (shiftConfig z ω) (tr z ∘ q) ↔ good ω q := by
  have he (A : Shape) : tr z A ∈ clusters (shiftConfig z ω) ↔ A ∈ clusters ω := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x-z, (tr z).injective ?_⟩
      change (· + z) '' _ = _
      rwa [← cluster_shiftConfig, sub_add_cancel]
    · rintro ⟨x,rfl⟩
      exact ⟨x+z, cluster_shiftConfig z ω x⟩
  have hf (A : Shape) : (tr z A).Finite ↔ A.Finite :=
    Set.finite_image_iff (add_left_injective z).injOn
  have hi : Function.Injective (tr z ∘ q) ↔ Function.Injective q :=
    ⟨Function.Injective.of_comp, fun h => (tr z).injective.comp h⟩
  simp only [good, hi, Function.comp_apply, he, hf]

noncomputable def trans (F : (Fin r → Shape) → ℝ≥0∞) (i j : Fin r) (ω : Conf) (x y : Site) :=
  ∑' q : Fin r → Shape, if good ω q then F q * root (q i) x * root (q j) y else 0

theorem trans_meas (F : (Fin r → Shape) → ℝ≥0∞) (i j : Fin r) (x y : Site) :
    Measurable fun ω => trans F i j ω x y := by
  let s := {q : Fin r → Shape | ∀ k, (q k).Finite}
  have hs : s.Countable := Set.countable_pi (s := fun _ : Fin r => {A : Shape | A.Finite})
    (fun _ => Set.Countable.ofPred_finite)
  have := hs.to_subtype
  unfold trans
  have h (ω : Conf) : Function.support (fun q => if good ω q then
      F q * root (q i) x * root (q j) y else 0) ⊆ s := by
    intro q hq
    by_cases hg : good ω q
    · exact hg.2.2
    · exact (hq (ite_eq_right hg)).elim
  simp_rw [← tsum_subtype_eq_of_support_subset (h _)]
  exact Measurable.tsum fun q => Measurable.ite (good_meas _) measurable_const measurable_const

theorem trans_shift (F : (Fin r → Shape) → ℝ≥0∞)
    (hF : ∀ z q, F (tr z ∘ q) = F q) (i j : Fin r) (ω : Conf) (z x y : Site) :
    trans F i j (shiftConfig z ω) (z+x) (z+y) = trans F i j ω x y := by
  have he (A : Shape) : size (tr z A) = size A :=
    congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_left_injective z).encard_image A)
  have ht (A : Shape) (u : Site) : root (tr z A) (z+u) = root A u := by
    simp only [root, he, add_comm z u]
    simp [tr]
  unfold trans
  rw [← (Equiv.piCongrRight fun _ : Fin r => tr z).tsum_eq]
  refine tsum_congr fun q => ?_
  change (if good _ (tr z ∘ q) then F (tr z ∘ q) * root (tr z (q i)) _ *
    root (tr z (q j)) _ else 0) = _
  rw [good_tr, hF, ht, ht]

theorem trans_row (F : (Fin r → Shape) → ℝ≥0∞) (i j : Fin r) (ω : Conf) :
    (∑' y, trans F i j ω 0 y) = row F i ω := by
  unfold trans
  rw [tsum_comm]
  refine tsum_congr fun q => ?_
  by_cases h : good ω q
  · have hn : (q j).Nonempty := by
      obtain ⟨x,hx⟩ := h.1 j
      exact ⟨x, (root_mem (h.1 j) x).mpr hx.symm⟩
    simp only [ite_eq_left h, ENNReal.tsum_mul_left, size_sum (h.2.2 j) hn, mul_one]
  · simp [h]

theorem reroot (L : ℕ) (β : ℝ≥0) (F : (Fin r → Shape) → ℝ≥0∞)
    (hF : ∀ z q, F (tr z ∘ q) = F q) (i j : Fin r) :
    (∫⁻ ω, row F i ω ∂percolationMeasure L β) =
      ∫⁻ ω, row F j ω ∂percolationMeasure L β := by
  have h : (∫⁻ ω, ∑' y, trans F i j ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, trans F i j ω x 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum fun y => (trans_meas F i j 0 y).aemeasurable,
      lintegral_tsum fun x => (trans_meas F i j x 0).aemeasurable]
    calc
      _ = ∑' x, ∫⁻ ω, trans F i j ω 0 (-x) ∂percolationMeasure L β :=
        ((Equiv.neg Site).tsum_eq _).symm
      _ = _ := by
        refine tsum_congr fun x => ?_
        rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp (trans_meas F i j 0 (-x))]
        refine lintegral_congr fun ω => ?_
        simpa using trans_shift F hF i j ω (-x) x 0
  simp_rw [trans_row] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  rw [← trans_row F j i]
  refine tsum_congr fun x => tsum_congr fun q => ?_
  rw [mul_right_comm]

theorem atom_tr (L : ℕ) (a : Fin r → ℕ) (z : Site) (q : Fin r → Shape) :
    atom L a (tr z ∘ q) = atom L a q := by
  have he (A : Shape) : size (tr z A) = size A :=
    congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_left_injective z).encard_image A)
  have hw (A B) : mergeRate L (tr z A) (tr z B) = mergeRate L A B := Auxiliary45.mergeRate_shift _ _ _ _
  simp only [atom, cycleWeight, Function.comp_apply, he, hw]

theorem row_meas (F : (Fin r → Shape) → ℝ≥0∞) (i : Fin r) : Measurable (row F i) := by
  simp_rw [show row F i = fun ω => ∑' y, trans F i i ω 0 y from
    funext fun ω => (trans_row F i i ω).symm]
  exact Measurable.tsum fun _ => trans_meas _ _ _ _ _

theorem cycle_rotate [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ)
    (i : Fin r) : cycleSum L β r a = cycleSum L β r (fun j => a (j + i)) := by
  rw [cycle_row hβ, cycle_row hβ, reroot L β (atom L a) (atom_tr L a) 0 i]
  refine lintegral_congr fun ω => ?_
  let e := Equiv.addRight i
  unfold row
  rw [← ((e.symm).arrowCongr (Equiv.refl Shape)).tsum_eq (fun q : Fin r → Shape =>
    if good ω q then atom L (fun j => a (j+i)) q * root (q 0) 0 else 0)]
  refine tsum_congr fun q => ?_
  have hg : good ω (q ∘ e) ↔ good ω q := by
    have hi : Function.Injective (q ∘ e) ↔ Function.Injective q := by
      refine ⟨fun h => ?_, fun h => h.comp e.injective⟩
      simpa [Function.comp_def] using h.comp e.symm.injective
    unfold good
    rw [hi]
    exact and_congr (e.surjective.forall (p := fun j => q j ∈ clusters ω)).symm (and_congr_right fun _ => (e.surjective.forall (p := fun j => (q j).Finite)).symm)
  have ha : atom L (fun j => a (j+i)) (q ∘ e) = atom L a q := by
    have hrot (j : Fin r) : e (finRotate r j) = finRotate r (e j) := by
      simp [e, finRotate_apply, add_right_comm]
    unfold atom cycleWeight
    simp only [Function.comp_apply, hrot]
    exact congrArg₂ (· * ·) (Equiv.prod_comp e (fun j => mergeRate L (q j) (q (finRotate r j))))
      (Equiv.prod_comp e (fun j => size (q j) ^ a j))
  change _ = if good ω (q ∘ e) then atom L _ (q ∘ e) * root (q (0+i)) 0 else 0
  rw [hg, ha, zero_add]

theorem prod_weights {X : Fin r → Type} (w : (i : Fin r) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin r) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

theorem sum_edges (L : ℕ) (q : Fin r → Shape) :
    (∑' (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
      ∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) = cycleWeight L q := by
  have h (u : (j : Fin r) → q j) := prod_weights
    (fun j (z : q (finRotate r j)) => ENNReal.ofReal (interaction L (z.val - (u j).val)))
  simp_rw [h]
  exact prod_weights (fun j (x : q j) =>
    ∑' z : q (finRotate r j), ENNReal.ofReal (interaction L (z.val - x.val)))

theorem volume_le [NeZero r] (a : Fin r → ℕ) {i : Fin r} (hi : i ≠ 0)
    (ha : 0 < a 0) (hb : 0 < a i) (s : Fin r → ℝ≥0∞) {D : ℝ≥0∞} (hs : ∀ j, s j ≤ D) :
    ∏ j, s j ^ a j ≤ s 0 * s i * D ^ ((∑ j, a j) - 2) := by
  let m (j : Fin r) : ℕ := (if j = 0 then 1 else 0) + (if j = i then 1 else 0)
  let b (j : Fin r) := a j - m j
  have hm (j) : m j ≤ a j := by
    by_cases h : j = 0
    · subst j; simpa [m, hi.symm] using (show 1 ≤ a 0 from ha)
    by_cases h' : j = i
    · subst j; simpa [m, hi] using (show 1 ≤ a i from hb)
    simp [m, h, h']
  have he : a = fun j => m j + b j := funext fun j => (Nat.add_sub_of_le (hm j)).symm
  have hn : (∑ j, a j) - 2 = ∑ j, b j := by
    rw [he, Finset.sum_add_distrib]
    simp [m, Finset.sum_add_distrib]
  rw [hn, he]
  simp only [pow_add, Finset.prod_mul_distrib]
  have eq : ∏ j, s j ^ m j = s 0 * s i := by
    simp only [m, pow_add, Finset.prod_mul_distrib]
    simp
  rw [eq, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  exact hs j

noncomputable def Z (z : ℝ≥0∞) (A : Shape) := size A / z
noncomputable def test (z : ℝ≥0∞) (A B : Shape) := max 1 (max (Z z A) (Z z B))

abbrev Tuples (r : ℕ) (ω : Conf) :=
  {q : Fin r → Shape // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}

def first [NeZero r] (q : Fin r → Shape) := ⋃ j : {j : Fin r // j ≤ 0}, q j.val
def rest [NeZero r] (q : Fin r → Shape) := ⋃ j : {j : Fin r // 0 < j}, q j.val

theorem first_eq [NeZero r] (q : Fin r → Shape) : first q = q 0 := by
  ext x
  simp [first]

noncomputable def raw [NeZero r] (L : ℕ) (β : ℝ≥0) (i : Fin r) (z : ℝ≥0∞) :=
  ∫⁻ ω, ∑' q : Tuples r ω,
    if 0 ∈ first q.val then
      (∑' (_v : q.val 0) (_w : q.val i)
        (u : (j : Fin r) → q.val j) (y : (j : Fin r) → q.val (finRotate r j)),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (u j).val))) *
          test z (first q.val) (rest q.val)) / size (first q.val)
    else 0 ∂percolationMeasure L β

theorem le_raw [NeZero r] {a : Fin r → ℕ} {i : Fin r} (hi : i ≠ 0)
    (ha : 0 < a 0) (hb : 0 < a i) {e : ℕ} (hn : (∑ j, a j) - 2 = e) (he : e ≤ 1)
    {z : ℝ≥0∞} (hz : z ≠ 0) (hzt : z ≠ ⊤) :
    cycleSum L β r a ≤ raw L β i z * z ^ e := by
  unfold cycleSum rootBracket raw
  rw [← lintegral_mul_const' _ _ (ENNReal.pow_ne_top hzt)]
  refine lintegral_mono fun ω => ?_
  let inc : cycleTuples r ω (cluster ω 0) → Tuples r ω :=
    fun q => ⟨q.val, q.property.1, q.property.2.1⟩
  have hin : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun q : Tuples r ω => q.val) h)
  refine le_trans ?_ (mul_le_mul_left (tsum_comp_le_tsum_of_injective hin _) _)
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun q => ?_
  let t := test z (q.val 0) (rest q.val)
  have hs (j : Fin r) : size (q.val j) ≤ t * z := by
    rw [← ENNReal.div_mul_cancel (b := size (q.val j)) hz hzt]
    apply mul_le_mul_left
    apply le_max_of_le_right
    by_cases hj : j = 0
    · subst j; exact le_max_left _ _
    apply le_max_of_le_right
    exact ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard
      (Set.subset_iUnion (fun k : {j : Fin r // 0 < j} => q.val k.val)
        (⟨j, Fin.pos_iff_ne_zero.mpr hj⟩ : {j : Fin r // 0 < j})))) _
  have hv := volume_le a hi ha hb (fun j => size (q.val j)) hs
  rw [hn, mul_pow] at hv
  have ht : t ^ e ≤ t := by
    rcases (by omega : e = 0 ∨ e = 1) with h|h
    · rw [h, pow_zero]; exact le_max_left _ _
    · rw [h, pow_one]
  have hm : (0 : Site) ∈ q.val 0 := by rw [q.property.2.2]; exact mem_cluster_self _ _
  simp only [inc, first_eq, ite_eq_left hm, ENNReal.tsum_mul_right, sum_edges,
    ENNReal.tsum_set_const]
  refine le_trans (mul_le_mul_left (mul_le_mul_right (hv.trans
    (mul_le_mul_right (mul_le_mul_left ht _) _)) _) _) ?_
  rw [div_eq_mul_inv, ← congrArg (fun A : Shape => (A.encard : ℝ≥0∞)) q.property.2.2]
  unfold t size
  exact le_of_eq (by ac_rfl)

noncomputable def J (L : ℕ) (x y : Site) := ENNReal.ofReal (interaction L (y-x))

noncomputable def oneRow (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) :=
  size A * ∑' x : A, ∑' y : B, J L x y * ∑' w : B, f y w

noncomputable def twoRow (L : ℕ) (A B : Shape) (f : (Fin 2 → Site) → Site → ℝ≥0∞) :=
  ∑' (_v : A) (w : B) (x : Fin 2 → A) (y : Fin 2 → B),
    (∏ j, J L (x j) (y j)) * f (fun j => y j) w

theorem one_const (L : ℕ) (A B : Shape) (b : ℝ≥0∞) :
    oneRow L A B (fun _ _ => b) = size A * size B * mergeRate L A B * b := by
  simp only [oneRow, ENNReal.tsum_set_const, ENNReal.tsum_mul_right, mergeRate, size, J]
  ac_rfl

theorem one_add (L : ℕ) (A B : Shape) (f g : Site → Site → ℝ≥0∞) :
    oneRow L A B (fun x y => f x y + g x y) = oneRow L A B f + oneRow L A B g := by
  simp only [oneRow, tsum_add, mul_add]

theorem one_scale (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) (c : ℝ≥0∞) :
    oneRow L A B (fun x y => f x y * c) = oneRow L A B f * c := by
  simp only [oneRow, ENNReal.tsum_mul_right, ← mul_assoc]

theorem two_add (L : ℕ) (A B : Shape) (f g : (Fin 2 → Site) → Site → ℝ≥0∞) :
    twoRow L A B (fun y w => f y w + g y w) = twoRow L A B f + twoRow L A B g := by
  simp only [twoRow, tsum_add, mul_add]

theorem two_one (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) (k : Fin 2) :
    twoRow L A B (fun y w => f (y k) w) = oneRow L A B f * mergeRate L A B := by
  let D (j : Fin 2) (w : B) (x : A) (y : B) := J L x y * if j = k then f y w else 1
  have h (w : B) (x : Fin 2 → A) (y : Fin 2 → B) :
      (∏ j, J L (x j) (y j)) * f (y k) w = ∏ j, D j w (x j) (y j) := by
    simp only [D, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 (w : B) (x : Fin 2 → A) := prod_weights (fun j (y : B) => D j w (x j) y)
  have h2 (w : B) := prod_weights (fun j (x : A) => ∑' y : B, D j w x y)
  have hw (w : B) : (∏ j, ∑' x : A, ∑' y : B, D j w x y) =
      (∑' x : A, ∑' y : B, J L x y * f y w) * mergeRate L A B := by
    rw [Fin.prod_univ_two]
    fin_cases k <;> simp only [D, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one]
    · rfl
    · rw [mul_comm]; rfl
  unfold twoRow oneRow
  simp only [h, h1, h2, hw, ENNReal.tsum_set_const, ENNReal.tsum_mul_right, size, mul_assoc]
  rw [tsum_comm (ι := B) (ι' := A)]
  have hs (x : A) : (∑' w : B, ∑' y : B, J L x y * f y w) =
      ∑' y : B, J L x y * ∑' w : B, f y w := by
    rw [tsum_comm]; simp only [ENNReal.tsum_mul_left]
  simp_rw [hs]

theorem one_mono (L : ℕ) (A B : Shape) {f g : Site → Site → ℝ≥0∞} (h : ∀ y w, f y w ≤ g y w) :
    oneRow L A B f ≤ oneRow L A B g :=
  by
    refine mul_le_mul_right (tsum_le_tsum fun x => tsum_le_tsum fun y => ?_) _
    exact mul_le_mul_right (tsum_le_tsum fun w : B => h y w) _

theorem two_mono (L : ℕ) (A B : Shape) {f g : (Fin 2 → Site) → Site → ℝ≥0∞}
    (h : ∀ y w, f y w ≤ g y w) :
    twoRow L A B f ≤ twoRow L A B g :=
  tsum_le_tsum fun _ => tsum_le_tsum fun w => tsum_le_tsum fun _ => tsum_le_tsum fun y =>
    mul_le_mul_right (h (fun j => (y j).val) w) _

theorem young (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rw [sq, sq]
  rcases le_total x y with h|h
  · exact (mul_le_mul_left h _).trans le_add_self
  · exact (mul_le_mul_right h _).trans le_self_add

noncomputable def Y (L : ℕ) (s : ℝ≥0∞) (A B : Shape) := mergeRate L A B / s

theorem row_bound (L : ℕ) (A B : Shape) (b t u v s : ℝ≥0∞) (hs : s ≠ 0) (hst : s ≠ ⊤)
    (p : Site → Site → ℝ≥0∞) :
    twoRow L A B (fun y w => b + (u*t + v*t + p (y 0) w*t + p (y 1) w*t)) ≤
      (oneRow L A B (fun _ _ => Y L s A B * b + ((u^2 + v^2) +
        (Y L s A B ^ 2) * 4) * t) + oneRow L A B (fun y w => p y w ^ 2) * (2*t)) * s := by
  let q := Y L s A B
  have hW : mergeRate L A B = q * s := (ENNReal.div_mul_cancel hs hst).symm
  have hc (a) : twoRow L A B (fun _ _ => a) =
      oneRow L A B (fun _ _ => a) * mergeRate L A B := two_one L A B (fun _ _ => a) 0
  have hp (i : Fin 2) : twoRow L A B (fun y w => p (y i) w*t) =
      oneRow L A B (fun y w => p y w*t) * mergeRate L A B := two_one L A B (fun y w => p y w*t) i
  rw [two_add, two_add, two_add, two_add, hc, hc, hc, hp, hp, hW]
  simp only [← add_mul, ← one_add, ← one_scale, ← mul_assoc]
  apply one_mono
  intro y w
  apply mul_le_mul_left
  calc
    _ = q*b + (u*q + v*q + p y w*q + p y w*q)*t := by ring
    _ ≤ q*b + ((u^2+q^2) + (v^2+q^2) + (p y w^2+q^2) + (p y w^2+q^2))*t :=
      add_le_add le_rfl (mul_le_mul_left (add_le_add (add_le_add (add_le_add
        (young _ _) (young _ _)) (young _ _)) (young _ _)) _)
    _ = _ := by unfold q; ring

noncomputable def rows (L : ℕ) (β : ℝ≥0) (F : Conf → Shape → Shape → ℝ≥0∞) :=
  rootBracket L β fun ω A => ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, F ω A B

theorem rows_add (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → Shape → ℝ≥0∞) (G : Conf → Shape → Shape → ℝ≥0∞) :
    rows L β (fun ω A B => F A B + G ω A B) =
      rows L β (fun _ => F) + rows L β G := by
  unfold rows rootBracket
  simp only [tsum_add, ENNReal.add_div]
  exact lintegral_add_left' ((Auxiliary45.aemeasurable_pair_row hβ F).div
    measurable_encard_cluster.aemeasurable) _

theorem rows_mul (F : Conf → Shape → Shape → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rows L β (fun ω A B => F ω A B * c) = rows L β F * c := by
  unfold rows rootBracket
  simp only [ENNReal.tsum_mul_right, div_eq_mul_inv, mul_right_comm _ c]
  exact lintegral_mul_const' _ _ hc

abbrev Label := Conf → Shape → Shape → Site → Site → ℝ≥0∞

noncomputable def E (L : ℕ) (β : ℝ≥0) (F : Label) :=
  rows L β (fun ω A B => oneRow L A B (F ω A B)) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

noncomputable def M2 (L : ℕ) (β : ℝ≥0) (F : Conf → Shape → Shape → (Fin 2 → Site) → Site → ℝ≥0∞) :=
  rows L β (fun ω A B => twoRow L A B (F ω A B)) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

noncomputable def pair (L : ℕ) (β : ℝ≥0) (F : Shape → Shape → ℝ≥0∞) :=
  E L β (fun _ A B _ _ => F A B)

theorem E_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape → Shape → ℝ≥0∞)
    (G : Label) : E L β (fun ω A B y w => F A B + G ω A B y w) = pair L β F + E L β G := by
  unfold pair E
  simp only [one_add]
  rw [rows_add hβ (fun A B => oneRow L A B (fun _ _ => F A B)), ENNReal.add_div]

theorem E_mul (F : Label) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    E L β (fun ω A B y w => F ω A B y w * c) = E L β F * c := by
  unfold E
  simp only [one_scale]
  rw [rows_mul _ hc, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

theorem pair_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F G : Shape → Shape → ℝ≥0∞) :
    pair L β (fun A B => F A B + G A B) = pair L β F + pair L β G :=
  E_add hβ F (fun _ A B _ _ => G A B)

theorem pair_mul (F : Shape → Shape → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    pair L β (fun A B => F A B * c) = pair L β F * c := E_mul (fun _ A B _ _ => F A B) hc

theorem collapse (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {F : Conf → Shape → Shape → (Fin 2 → Site) → Site → ℝ≥0∞} {u : Shape → Shape → ℝ≥0∞}
    {H : Label} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ω A B, twoRow L A B (F ω A B) ≤
      (oneRow L A B (fun _ _ => u A B) + oneRow L A B (H ω A B) * c) *
        ENNReal.ofReal (flowG L β * chiReal L β)) :
    M2 L β F ≤ pair L β u + E L β H * c := by
  let s := ENNReal.ofReal (flowG L β * chiReal L β)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hs : s ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have ht : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * s := by
    unfold s
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  unfold M2
  rw [he]
  let U := fun A B => oneRow L A B (fun _ _ => u A B)
  let V := fun ω A B => oneRow L A B (H ω A B)
  refine (ENNReal.div_le_div_right (b := rows L β
    (fun ω A B => (U A B + V ω A B * c) * s)) ?_ _).trans ?_
  · refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
    exact h ω _ B
  rw [rows_mul _ ht, ENNReal.mul_div_mul_right _ _ hs ht, rows_add hβ U, rows_mul V hc,
    ENNReal.add_div, ENNReal.mul_div_right_comm (b := c)]
  exact le_rfl

noncomputable def dist (n : ℝ) (ω : Conf) (x w : Site) :=
  ENNReal.ofReal ((pivotalDist ω x w : ℝ) / n)

noncomputable def branch (ω : Conf) (x y w : Site) :=
  (pivotalBonds ω x y ∩ pivotalBonds ω x w).ncard

noncomputable def cost (i : Fin r) (n : ℝ) (z : ℝ≥0∞) (ω : Conf) (A B : Shape)
    (y : Fin 2 → Site) (w : Site) :=
  (ENNReal.ofReal (n ^ (r - 2)))⁻¹ *
    ((branch ω (y 0) (y 1) w).choose (i.val - 0 - 1) : ℝ≥0∞) *
    ((branch ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
    test z A B

theorem choose_le (ω : Conf) (x y w : Site) (j : ℕ) :
    ((branch ω x y w).choose j : ℝ≥0∞) ≤ (pivotalDist ω x w : ℝ≥0∞)^j := by
  have hf : (pivotalBonds ω x w).Finite := by
    by_cases h : w ∈ cluster ω x
    · exact pivotalBonds_finite h
    · simp [pivotalBonds, h]
  have hle : branch ω x y w ≤ pivotalDist ω x w :=
    Set.ncard_le_ncard Set.inter_subset_right hf
  exact_mod_cast (Nat.choose_le_pow (branch ω x y w) j).trans (Nat.pow_le_pow_left hle j)

theorem cost_le [NeZero r] {i : Fin r} (hi : i ≠ 0) {n : ℝ} (hn : 0 < n) (z : ℝ≥0∞)
    (ω : Conf) (A B : Shape) (y : Fin 2 → Site) (w : Site) :
    cost i n z ω A B y w ≤
      max (test z A B) (max (dist n ω (y 0) w) (dist n ω (y 1) w)) ^ r := by
  let D := max (test z A B) (max (dist n ω (y 0) w) (dist n ω (y 1) w))
  have hD : 1 ≤ D := le_max_of_le_left (le_max_left _ _)
  have hv := Fin.pos_iff_ne_zero.mpr hi
  have hsum : i.val - 0 - 1 + (r - i.val - 1) = r - 2 := by omega
  unfold cost
  refine (mul_le_mul_left (mul_le_mul (mul_le_mul_right (choose_le _ _ _ _ _) _)
    (choose_le _ _ _ _ _) zero_le zero_le) _).trans ?_
  have he (x) : dist n ω x w =
      (ENNReal.ofReal n)⁻¹ * (pivotalDist ω x w : ℝ≥0∞) := by
    rw [dist, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [ENNReal.ofReal_pow hn.le, ← hsum, ENNReal.inv_pow, pow_add]
  calc
    _ = dist n ω (y 0) w ^ (i.val - 0 - 1) * dist n ω (y 1) w ^ (r - i.val - 1) *
        test z A B := by rw [he, he, mul_pow, mul_pow]; ac_rfl
    _ ≤ D ^ (i.val - 0 - 1) * D ^ (r - i.val - 1) * D := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ zero_le (le_max_of_le_right
        (le_max_left _ _)) _) (pow_le_pow_left₀ zero_le (le_max_of_le_right
        (le_max_right _ _)) _) zero_le zero_le) (le_max_left _ _) zero_le zero_le
    _ ≤ D ^ r := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ hD (by omega)

theorem cutoff (R t : ℝ≥0∞) (hR : 1 ≤ R) (m : ℕ) (ht : 1 ≤ R^m * t)
    (u v x y : ℝ≥0∞) :
    max (max 1 (max u v)) (max x y) ^ r ≤
      R^r + (u^(r+m) * t + v^(r+m) * t + x^(r+m) * t + y^(r+m) * t) := by
  have h (a b : ℝ≥0∞) (hab : a^(r+m) * t ≤ b) : a^r ≤ R^r + b := by
    rcases le_total a R with h|h
    · exact (pow_le_pow_left₀ zero_le h r).trans le_self_add
    refine le_trans ?_ (hab.trans le_add_self)
    rw [pow_add, mul_assoc]
    exact le_mul_of_one_le_right zero_le (ht.trans (mul_le_mul_left
      (pow_le_pow_left₀ zero_le h _) _))
  have eq (a b : ℝ≥0∞) : max a b ^ r = max (a^r) (b^r) :=
    (show Monotone (fun a : ℝ≥0∞ => a^r) from fun _ _ h => pow_le_pow_left₀ zero_le h r).map_max
  simp only [eq, max_le_iff]
  exact ⟨⟨(pow_le_pow_left₀ zero_le hR _).trans le_self_add,
    h u _ ((le_self_add.trans le_self_add).trans le_self_add),
    h v _ ((le_add_self.trans le_self_add).trans le_self_add)⟩,
    h x _ (le_add_self.trans le_self_add), h y _ le_add_self⟩

theorem contact_bound [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {i : Fin r} (hi : i ≠ 0) {n : ℝ} (hn : 0 < n) (z R t : ℝ≥0∞) (hR : 1 ≤ R)
    (m : ℕ) (ht : 1 ≤ R^m * t) (hRf : R ≠ ⊤) (htf : t ≠ ⊤) :
    let Y' := Y L (ENNReal.ofReal (flowG L β * chiReal L β))
    let q := (r+m)*2
    M2 L β (cost i n z) ≤ pair L β Y' * R^r +
      (pair L β (fun A B => Z z A ^ q + Z z B ^ q) +
        pair L β (fun A B => Y' A B ^ 2) * 4) * t +
      E L β (fun ω _ _ x w => dist n ω x w ^ q) * (2*t) := by
  intro Y' q
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hs := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  rw [← pair_mul _ (ENNReal.pow_ne_top hRf), ← pair_mul _ (by finiteness : (4 : ℝ≥0∞) ≠ ⊤),
    ← pair_add hβ, ← pair_mul _ htf, ← pair_add hβ]
  apply collapse hβ hG (by finiteness)
  intro ω A B
  let p (x w : Site) := dist n ω x w ^ (r+m)
  refine (two_mono _ _ _ (fun y w => (cost_le hi hn z ω A B y w).trans
    (cutoff R t hR m ht _ _ _ _))).trans ?_
  simp only [q, pow_mul]
  exact row_bound L A B (R^r) t _ _ _ hs ENNReal.ofReal_ne_top p

theorem pair_eq (F : Shape → Shape → ℝ≥0∞) :
    pair L β F = rootBracket L β (fun ω A =>
        ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  unfold pair E rows
  simp only [one_const, size]

theorem cutoff_real [NeZero r] {ν d : ℝ} (hν : 0 < ν) (hd : 0 < d) (hd1 : d ≤ 1)
    {m : ℕ} (hm : 2 ≤ ν / r * m) :
    ∃ R : ℝ≥0∞, 1 ≤ R ∧ R ≠ ⊤ ∧ 1 ≤ R ^ m * ENNReal.ofReal (d ^ 2) ∧
      R ^ r = ENNReal.ofReal (d ^ (-ν)) := by
  let a : ℝ := -(ν / r)
  have ha : a ≤ 0 := neg_nonpos.mpr (by positivity)
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have h1 : 1 ≤ d ^ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 ha
  refine ⟨ENNReal.ofReal (d ^ a), ENNReal.one_le_ofReal.mpr h1, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_two,
      ← Real.rpow_add hd]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by unfold a; linarith)
  · rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hd.le,
      show a * r = -ν by unfold a; rw [neg_mul, div_mul_cancel₀ _ hr]]

theorem scalar_bound {C D c d G a : ℝ} (hC : 0 < C) (hD : 0 < D) (hc : 0 < c)
    (hd : 0 < d) (hd1 : d ≤ 1) (hG : c*d ≤ G) (ha : 1 ≤ a) :
    (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal (6*d) * ENNReal.ofReal a +
        (ENNReal.ofReal C + ENNReal.ofReal D * 4) * ENNReal.ofReal (d^2) +
        ENNReal.ofReal (C/G) * (2 * ENNReal.ofReal (d^2))) ≤
      ENNReal.ofReal ((6+C+4*D+2*C/c) * a) := by
  have hGp := (mul_pos hc hd).trans_le hG
  have hdiv : C/G * (2*d^2) ≤ 2*C/c * d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hGp hc]
    nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2*C*d)]
  have hreal : d⁻¹ * (6*d*a + (C+D*4)*d^2 + C/G*(2*d^2)) ≤ (6+C+4*D+2*C/c)*a := by
    rw [inv_mul_le_iff₀ hd]
    have hu : (C+D*4)*d^2 ≤ (C+D*4)*(d*a) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C/c*d)]
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 6*d by positivity),
    ENNReal.ofReal_mul (show 0 ≤ C+D*4 by positivity),
    ENNReal.ofReal_add hC.le (by positivity), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul (show 0 ≤ C/G by positivity),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num)] at h
  norm_num only [ENNReal.ofReal_ofNat] at h
  exact h

theorem rooted_bound [NeZero r] {a : Fin r → ℕ} {i : Fin r} (hi : i ≠ 0)
    (ha : 0 < a 0) (hb : 0 < a i) (hn : 2 ≤ ∑ j, a j) (he : (∑ j, a j) ≤ 3)
    (hz : 0 < zetaReal L β) (hu : 0 < cycleUnitU L β r) {C : ℝ} (hc : 0 ≤ C)
    (h : raw L β i (ENNReal.ofReal (zetaReal L β)) /
      ENNReal.ofReal (cycleUnitU L β r) ≤ ENNReal.ofReal C) :
    cycleSum L β r a < ⊤ ∧ normalizedCycleSum L β r a ≤ C := by
  have hz0 := (ENNReal.ofReal_pos.mpr hz).ne'
  have hu0 := (ENNReal.ofReal_pos.mpr hu).ne'
  have hraw := (ENNReal.div_le_iff hu0 ENNReal.ofReal_ne_top).mp h
  have hle := (le_raw hi ha hb rfl (by omega) hz0 ENNReal.ofReal_ne_top).trans
    (mul_le_mul_left hraw _)
  have hf : ENNReal.ofReal C * ENNReal.ofReal (cycleUnitU L β r) *
      ENNReal.ofReal (zetaReal L β) ^ ((∑ j, a j) - 2) < ⊤ := by finiteness
  refine ⟨hle.trans_lt hf, ?_⟩
  have hreal := ENNReal.toReal_mono hf.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal hu.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.le,
    mul_assoc] at hreal
  rw [normalizedCycleSum, show ((∑ j, a j : ℕ) : ℤ) - 2 =
    (((∑ j, a j) - 2 : ℕ) : ℤ) by omega, zpow_natCast, div_le_iff₀ (by positivity)]
  exact hreal

theorem result [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hu : 0 < cycleUnitU L β r) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i : Fin r, i ≠ 0 → raw L β i (ENNReal.ofReal (zetaReal L β)) /
      ENNReal.ofReal (cycleUnitU L β r) ≤ ENNReal.ofReal C)
    (i : Fin r) (a : Fin r → ℕ) (hi : i ≠ 0) (ha : (∑ j, a j) = 3)
    (hm : ∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
      normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤ C+C := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  obtain ⟨h1,h2⟩ := rooted_bound (a := markVector [0,i]) hi
    (by simp [markVector, hi]) (by simp [markVector, hi.symm])
    (by simp [sum_markVector]) (by simp [sum_markVector]) hz hu hc (h i hi)
  obtain ⟨j,k,hjk,hj,hk⟩ := hm
  have hne : k-j ≠ 0 := sub_ne_zero.mpr hjk.symm
  let b := fun x => a (x+j)
  have hsum : (∑ x, b x) = 3 := (Equiv.sum_comp (Equiv.addRight j) a).trans ha
  obtain ⟨h3,h4⟩ := rooted_bound (a := b) hne (by simpa [b] using hj)
    (by simpa [b] using hk) (by omega) hsum.le hz hu hc (h _ hne)
  have hrot : cycleSum L β r a = cycleSum L β r b := cycle_rotate hβ a j
  have heq : normalizedCycleSum L β r a = normalizedCycleSum L β r b := by
    rw [normalizedCycleSum, normalizedCycleSum, hrot, ha, hsum]
  rw [hrot, heq]
  exact ⟨h1, h3, add_le_add h2 h4⟩

theorem raw_bound [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ν c C D n : ℝ} (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) (hG : c * flowLambda L β ≤ flowG L β)
    (hn : 0 < n) {m : ℕ} (hm : 2 ≤ ν / r * m) {i : Fin r} (hi : i ≠ 0)
    (z : ℝ≥0∞)
    (hswitch : raw L β i z / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * M2 L β (cost i n z))
    (hvol : pair L β (fun A B => Z z A ^ ((r+m)*2) + Z z B ^ ((r+m)*2)) ≤ ENNReal.ofReal C)
    (hpiv : E L β (fun ω _ _ x w => dist n ω x w ^ ((r+m)*2)) ≤ ENNReal.ofReal (C / flowG L β))
    (hmass : pair L β (Y L (ENNReal.ofReal (flowG L β * chiReal L β))) ≤
      ENNReal.ofReal (6 * flowLambda L β))
    (hrate : pair L β (fun A B => Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal D) :
    raw L β i z / ENNReal.ofReal (cycleUnitU L β r) ≤
      ENNReal.ofReal ((6+C+4*D+2*C/c) * flowLambda L β ^ (-ν)) := by
  obtain ⟨R,hR,hRf,ht,he⟩ := cutoff_real hν hd hd1 hm
  have ha := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hν.le)
  rw [hswitch]
  refine le_trans (mul_le_mul_right ?_ _) (scalar_bound hC hD hc hd hd1 hG ha)
  have h := contact_bound hβ ((mul_pos hc hd).trans_le hG) hi hn z R _ hR m ht hRf
    ENNReal.ofReal_ne_top
  dsimp only at h
  rw [he] at h
  exact h.trans (add_le_add (add_le_add (mul_le_mul_left hmass _)
    (mul_le_mul_left (add_le_add hvol (mul_le_mul_left hrate _)) _)) (mul_le_mul_left hpiv _))

theorem stopped (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → 1 ≤ L ∧ 0 < β ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧
          c * flowLambda L β ≤ flowG L β := by
  obtain ⟨c,hc,N,hN⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  refine ⟨c,hc,max N (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs ht
  have h1 : 1 ≤ L := by omega
  obtain ⟨hd,hd'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hβ hs ht
  obtain ⟨x,hx,hx',he⟩ := Auxiliary269.exists_entry_time h1 hβ hs
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx0 : 0 ≤ x := by linarith
  have hxc : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hx0]
    exact (ENNReal.ofReal_le_ofReal hx').trans_lt hβ'
  have he' : flowTime L x.toNNReal = entryS0 L := by rwa [Real.coe_toNNReal _ hx0]
  have hg := (hN L (by omega) T H x.toNNReal hxc he' β hβ hs ht).2.2
  refine ⟨h1, NNReal.coe_pos.mp (by linarith), hd, hd', ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hg
  simpa using Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num : (0.287 : ℝ) ≤ 1)

end Auxiliary372
end Z6
