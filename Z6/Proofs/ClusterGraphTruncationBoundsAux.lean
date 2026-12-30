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
import Z6.Foundations.TreeGraphBounds
import Z6.Bridge.Sharpness
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-!
# Cluster graph truncation, finiteness and deletion

For finiteness before any cutoffs, control all positions by subcritical spatial tails in the
underlying full configurations.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975
namespace ClusterGraphTruncationBounds

open Foundations

abbrev X := Fin 6 → ℤ
abbrev Env (v : ℕ) := Option (Fin v) → Bond → Bool
abbrev Tuple (v : ℕ) := Fin v → Finset X
variable {v s L : ℕ} {β : ℝ≥0}

private def box (n : ℕ) : Finset X :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 6 := by
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private theorem mem_box {n : ℕ} {x : X} (h : ‖x‖ ≤ n) : x ∈ box n := by
  have hh := abs_le_of_norm_lt (m := n) (lt_of_le_of_lt h (lt_add_one _))
  exact Finset.mem_Icc.mpr ⟨fun i => neg_le_of_abs_le (hh i), fun i => le_of_abs_le (hh i)⟩

private noncomputable def large (v d n : ℕ) : Set (Env v) :=
  ⋃ i : Option (Fin v), ⋃ x ∈ box (d * (n + 1)),
    (fun ω : Env v => shiftConfig (-x) (ω i)) ⁻¹' reachEvent n

private theorem large_meas (v d n : ℕ) : MeasurableSet (large v d n) :=
  MeasurableSet.iUnion fun i => MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ =>
    (Bridge.measurableSet_reach n).preimage
      ((shiftConfig (-x)).measurable.comp (measurable_pi_apply i))

private noncomputable def law (v L : ℕ) (β : ℝ≥0) : Measure (Env v) :=
  Measure.pi fun _ : Option (Fin v) => percolationMeasure L β

private theorem large_le (v d n L : ℕ) (β : ℝ≥0) :
    law v L β (large v d n) ≤
      (v + 1 : ℕ) * ((box (d * (n + 1))).card : ℝ≥0∞) * percolationMeasure L β (reachEvent n) := by
  have he (i : Option (Fin v)) (x : X) :
      law v L β ((fun ω : Env v => shiftConfig (-x) (ω i)) ⁻¹' reachEvent n) =
        percolationMeasure L β (reachEvent n) :=
    ((measurePreserving_shiftConfig L β (-x)).comp
      (measurePreserving_eval (fun _ : Option (Fin v) => percolationMeasure L β) i)).measure_preimage
        (Bridge.measurableSet_reach n).nullMeasurableSet
  unfold large
  refine (measure_iUnion_le _).trans ?_
  refine le_trans (tsum_le_tsum (fun i => measure_biUnion_finset_le _ _)) ?_
  simp [he, tsum_fintype, mul_assoc]

private theorem near_of_small {d n : ℕ} {ω : Env v} (h : ω ∉ large v d n)
    (i : Option (Fin v)) {x y : X} (hx : ‖x‖ ≤ ↑(d * (n + 1) : ℕ))
    (hy : y ∈ cluster (ω i) x) : ‖y - x‖ < n := by
  by_contra! hd
  apply h
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨x, mem_box hx, y - x, ?_, hd⟩⟩
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    (add_mem_cluster_shiftConfig_iff (-x) (ω i) x y).2 hy

private theorem card_bound (d n : ℕ) :
    (box (d * (n + 2))).card ≤ ((4 * d + 1) * (2 * n + 1)) ^ 6 := by
  rw [card_box]
  gcongr
  nlinarith

private theorem finite_series (hβ : (β : ℝ≥0∞) < criticalIntensity L) (v d p : ℕ) :
    (∑' n : ℕ, ((box (d * (n + 2))).card : ℝ≥0∞) ^ p * law v L β (large v d n)) < ⊤ := by
  have hb : (β : ℝ≥0∞) < ⨅ (b : ℝ≥0) (_ : 0 < percolationMeasure L b
      {ω | (cluster ω 0).encard = ⊤}), (b : ℝ≥0∞) := by
    rwa [Bridge.iInf_percolation_eq_rootCriticalIntensity,
      ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  obtain ⟨c, hc, ht⟩ := (Bridge.sharpness_dct2016 L β hb).1
  let r := 6 * (p + 1)
  let C : ℝ := (v + 1 : ℝ) * (4 * d + 1 : ℝ) ^ r
  have hs := summable_pow_mul_exp (C := C) hc r
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' n : ℕ,
    C * (2 * n + 1 : ℝ) ^ r * Real.exp (-(c * n))))
  have hC : 0 ≤ C := by unfold C; positivity
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  refine tsum_le_tsum fun n => ?_
  have h1 := card_bound d n
  have h2 : (box (d * (n + 1))).card ≤ ((4 * d + 1) * (2 * n + 1)) ^ 6 := by
    refine le_trans ?_ h1
    rw [card_box, card_box]
    gcongr
    omega
  apply le_trans (mul_le_mul_right (large_le v d n L β) _)
  rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_left_comm _ (↑(v + 1 : ℕ) : ℝ≥0∞)]
  have he : C * (2 * n + 1 : ℝ) ^ r =
      (v + 1 : ℝ) * ((((4 * d + 1 : ℝ) * (2 * n + 1)) ^ 6) ^ p *
        (((4 * d + 1 : ℝ) * (2 * n + 1)) ^ 6)) := by
    unfold C r
    rw [mul_assoc, ← mul_pow, pow_mul, pow_succ]
  rw [he, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp only [← Nat.cast_add_one, ENNReal.ofReal_natCast]
  gcongr
  all_goals first | exact ht n | exact_mod_cast Nat.pow_le_pow_left h1 p | exact_mod_cast h2

private theorem finite_of_small (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Env v → ℝ≥0∞) (d p : ℕ)
    (hF : ∀ ω n, ω ∉ large v d n → F ω ≤ ((box (d * (n + 1))).card : ℝ≥0∞) ^ p) :
    ∫⁻ ω, F ω ∂law v L β < ⊤ := by
  let f := fun n : ℕ => (large v d n).indicator
    (fun _ => ((box (d * (n + 2))).card : ℝ≥0∞) ^ p)
  refine lt_of_le_of_lt (lintegral_mono (g := fun ω => ∑' n, f n ω) ?_) ?_
  · intro ω
    by_cases hb : ∃ n, ω ∉ large v d n
    · have h0 : ω ∈ large v d 0 := by
        refine Set.mem_iUnion.mpr ⟨none, Set.mem_iUnion₂.mpr ⟨0, mem_box ?_, ?_⟩⟩
        · simp
        · exact mem_reachEvent_zero _
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hb = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ Nat.find_spec hb) h0
      have hh := Nat.find_spec hb
      rw [hm] at hh
      have hm' : ω ∈ large v d m := by
        by_contra hn
        exact Nat.find_min hb (by omega : m < Nat.find hb) hn
      refine (hF ω (m+1) hh).trans (le_trans ?_ (le_tsum (fun n => f n ω) m))
      simp only [f, Set.indicator_of_mem hm', le_refl]
    · simp only [not_exists, not_not] at hb
      refine le_trans (le_top : F ω ≤ ⊤) ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
      refine tsum_le_tsum fun n => ?_
      simp only [f, Set.indicator_of_mem (hb n), card_box]
      exact one_le_pow₀ (by exact_mod_cast one_le_pow₀ (by omega : 1 ≤ 2 * (d * (n + 2)) + 1))
  · rw [lintegral_tsum (fun n =>
        (measurable_const.indicator (large_meas v d n)).aemeasurable)]
    simp only [lintegral_indicator_const (large_meas _ _ _)]
    exact finite_series hβ v d p

private def linked (g : ContactGraph) (L : ℕ) (A : Tuple g.n) : Prop :=
  ∀ e, ∃ x ∈ A (g.ends e).1, ∃ y ∈ A (g.ends e).2, ‖y - x‖ ≤ L

private theorem near_interaction {z : X} (h : ENNReal.ofReal (interaction L z) ≠ 0) :
    ‖z‖ ≤ L := by
  unfold interaction at h
  split_ifs at h with hz
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Int.norm_eq_abs]
    exact_mod_cast hz.2 i
  · simp at h

private theorem linked_of_weight {g : ContactGraph} {a : Fin g.n → ℕ}
    {η : Fin g.n → Bond → Bool} {A : Tuple g.n}
    (h : labelledWeight L g a (fun _ _ _ _ => 1) η A ≠ 0) : linked g L A := by
  intro e
  by_contra hn
  apply h
  unfold labelledWeight
  refine tsum_eq_zero_iff.mpr fun ℓ => tsum_eq_zero_iff.mpr fun t => ?_
  suffices (if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) = 0 by
    rw [Finset.prod_eq_zero (Finset.mem_univ e) this, zero_mul, zero_mul]
  split_ifs with ht
  · by_contra hne
    exact hn ⟨_, ht.1, _, ht.2, near_interaction hne⟩
  · rfl

private theorem tsum_prod {ι : Type} [Fintype ι] {κ : ι → Type}
    (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → ℝ≥0∞) :
    (∑' x : ∀ i, κ i, ∏ i, if x i ∈ t i then f i (x i) else 0) =
      ∏ i, ∑ j ∈ t i, f i j := by
  rw [Finset.prod_univ_sum, tsum_eq_sum (s := Fintype.piFinset t)]
  · exact Finset.sum_congr rfl fun x hx => Finset.prod_congr rfl fun i _ =>
      ite_eq_left (Fintype.mem_piFinset.mp hx i)
  · intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hx)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem count_labels (a : Fin v → ℕ) (A : Tuple v) :
    (∑' t : (i : Fin v) → Fin (a i) → X, ∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) =
    ∏ i, (↑(A i).card : ℝ≥0∞) ^ a i := by
  let V := Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (a i) => A i
  rw [tsum_eq_sum (s := V)]
  · have he (t) (ht : t ∈ V) :
        (∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) = 1 := by
      simp only [V, Fintype.mem_piFinset] at ht
      simp [ht]
    rw [Finset.sum_congr rfl he]
    simp [V]
  · intro t ht
    simp only [V, Fintype.mem_piFinset, not_forall] at ht
    obtain ⟨i, j, hj⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))

theorem label_identity (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (η : Fin g.n → Bond → Bool) (A : Tuple g.n) (f : Tuple g.n → ℝ≥0∞) :
    labelledWeight L g a (fun _ B _ _ => f B) η A =
      (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A := by
  unfold labelledWeight
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, count_labels]
  rw [ENNReal.tsum_mul_right]
  congr 2
  let t := fun e => A (g.ends e).1 ×ˢ A (g.ends e).2
  have he := tsum_prod t (fun _ z => ENNReal.ofReal (interaction L (z.2 - z.1)))
  simp only [t, Finset.mem_product] at he
  rw [he]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.sum_product, mergeRate]
  rw [Finset.tsum_subtype' (A (g.ends e).1) (fun x => ∑' y : (A (g.ends e).2 : Set X),
    ENNReal.ofReal (interaction L (y - x)))]
  exact Finset.sum_congr rfl fun x _ =>
    (Finset.tsum_subtype' _ (fun y => ENNReal.ofReal (interaction L (y - x)))).symm

private theorem weight_bound (g : ContactGraph) (L : ℕ) (a : Fin g.n → ℕ)
    (η : Fin g.n → Bond → Bool) (A : Tuple g.n) (B : Finset X) (h : ∀ i, A i ⊆ B) :
    labelledWeight L g a (fun _ _ _ _ => 1) η A ≤
      (B.card : ℝ≥0∞) ^ (g.m + ∑ i, a i) := by
  rw [label_identity L g a η A (fun _ => 1), mul_one, pow_add,
    ← Finset.prod_pow_eq_pow_sum, show (B.card : ℝ≥0∞) ^ g.m = ∏ _ : Fin g.m, (B.card : ℝ≥0∞) by simp]
  apply mul_le_mul'
  · refine Finset.prod_le_prod fun e _ => ?_
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [mergeRate, interaction_eq_ite, entryJ, rangeCount]
    exact (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast Finset.card_le_card (h _))
  · exact Finset.prod_le_prod fun i _ => pow_le_pow_left' (by exact_mod_cast Finset.card_le_card (h i)) _

private def adj (g : ContactGraph) (i j : Fin g.n) : Prop :=
  ∃ e, ((g.ends e).1 = i ∧ (g.ends e).2 = j) ∨ ((g.ends e).1 = j ∧ (g.ends e).2 = i)

private theorem link_step {g : ContactGraph} {i j : Fin g.n} (hij : adj g i j)
    {A : Tuple g.n} (h : linked g L A) :
    ∃ x ∈ A i, ∃ y ∈ A j, ‖y - x‖ ≤ L := by
  obtain ⟨e, he⟩ := hij
  obtain ⟨x, hx, y, hy, hxy⟩ := h e
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, hx, y, hy, hxy⟩
  · exact ⟨y, hy, x, hx, (norm_sub_rev _ _).le.trans hxy⟩

private def localized (ω : Env v) (A : Tuple v) : Prop :=
  ∀ i, ∃ t, ∀ x ∈ A i, ∀ y ∈ A i, y ∈ cluster (ω t) x

private theorem ball_along_path {g : ContactGraph} (L : ℕ) {i j : Fin g.n}
    (h : Relation.ReflTransGen (adj g) i j) :
    ∃ k : ℕ, ∀ d ≥ k, ∀ (n : ℕ) (ω : Env g.n), ω ∉ large g.n d n →
      ∀ A : Tuple g.n, 0 ∈ A i → linked g L A → localized ω A →
        ∀ y ∈ A j, ‖y‖ ≤ ↑(k * (n + 1) : ℕ) := by
  induction h with
  | refl =>
    refine ⟨1, fun d _ n ω hn A h0 _ hA y hy => ?_⟩
    obtain ⟨t, ht⟩ := hA i
    have hh := near_of_small hn t (by rw [norm_zero]; positivity) (ht 0 h0 y hy)
    simp only [sub_zero] at hh
    push_cast
    linarith
  | @tail a b _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + L + 1, fun d hd n ω hn A h0 hL hA y hy => ?_⟩
    obtain ⟨x, hx, z, hz, hzx⟩ := link_step hab hL
    have hx' := hk d (by omega) n ω hn A h0 hL hA x hx
    have hz' := norm_le_norm_sub_add z x
    have hzd : ‖z‖ ≤ ↑(d * (n + 1) : ℕ) := by
      have he : k * (n + 1) + L ≤ d * (n + 1) := by nlinarith
      exact (hz'.trans (add_le_add hzx hx')).trans (by rw [add_comm]; exact_mod_cast he)
    obtain ⟨t, ht⟩ := hA b
    have hh := near_of_small hn t hzd (ht z hz y hy)
    have he : n + (L + k * (n + 1)) ≤ (k + L + 1) * (n + 1) := by nlinarith
    exact (norm_le_norm_sub_add y z).trans ((add_le_add hh.le
      (hz'.trans (add_le_add hzx hx'))).trans (by exact_mod_cast he))

private theorem all_in_box (g : ContactGraph) (root : Fin g.n) (L : ℕ)
    (h : ∀ i j, Relation.ReflTransGen (adj g) i j) :
    ∃ d : ℕ, ∀ (n : ℕ) (ω : Env g.n), ω ∉ large g.n d n →
      ∀ A : Tuple g.n, 0 ∈ A root → linked g L A → localized ω A →
        ∀ i, A i ⊆ box (d * (n + 1)) := by
  choose k hk using fun j => ball_along_path L (h root j)
  let d := Finset.univ.sup k
  have hd (i) : k i ≤ d := Finset.le_sup (f := k) (Finset.mem_univ i)
  refine ⟨d, fun n ω hn A h0 hl ha i y hy => mem_box ?_⟩
  exact (hk i d (hd i) n ω hn A h0 hl ha y hy).trans
    (by exact_mod_cast Nat.mul_le_mul_right (n+1) (hd i))

private theorem tuple_bound {f : Tuple v → ℝ≥0∞} (B : Finset X) (C : ℝ≥0∞)
    (h : ∀ A, f A ≠ 0 → (∀ i, (A i).Nonempty) ∧ (∀ i, A i ⊆ B) ∧ f A ≤ C)
    (hu : ∀ A A', f A ≠ 0 → f A' ≠ 0 → (∀ i, ∃ x ∈ A i, x ∈ A' i) → A = A') :
    ∑' A, f A ≤ (B.card : ℝ≥0∞) ^ v * C := by
  let pick := fun S : Finset X => if h : S.Nonempty then h.choose else (0 : X)
  have hp (A : Tuple v) (ha : f A ≠ 0) (i) : pick (A i) ∈ A i := by
    simp only [pick, dite_eq_left ((h A ha).1 i)]
    exact ((h A ha).1 i).choose_spec
  let V := Fintype.piFinset fun _ : Fin v => B
  have hv : V.card = B.card ^ v := by simp [V]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := S.filter fun A => f A ≠ 0
  have ht {A} (ha : A ∈ T) : f A ≠ 0 := (Finset.mem_filter.mp ha).2
  have hcard : T.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun A i => pick (A i))
    · exact fun A ha => Fintype.mem_piFinset.mpr fun i =>
        (h A (ht ha)).2.1 i (hp A (ht ha) i)
    · intro A ha A' ha' he
      refine hu A A' (ht ha) (ht ha') fun i => ⟨_, hp A (ht ha) i, ?_⟩
      rw [show pick (A i) = pick (A' i) from congrFun he i]
      exact hp A' (ht ha') i
  rw [← Finset.sum_subset (show T ⊆ S from Finset.filter_subset _ _)
    (fun A ha hn => by_contra fun hne => hn (Finset.mem_filter.mpr ⟨ha, hne⟩))]
  refine (Finset.sum_le_card_nsmul T f C fun A ha => (h A (ht ha)).2.2).trans ?_
  rw [nsmul_eq_mul, ← Nat.cast_pow, ← hv]
  gcongr

private def realized (O : Finset (Fin v)) (ω : Env v) (A : Tuple v) : Prop :=
  (∀ i ∈ O, (A i : Set X) ∈ clusters (ω none)) ∧
    ∀ i ∉ O, (A i : Set X) ∈ clustersOff (O.biUnion A) (ω (some i))

private theorem realize_at {ω : Bond → Bool} {A : Finset X}
    (h : (A : Set X) ∈ clusters ω) :
    A.Nonempty ∧ ∀ x ∈ A, cluster ω x = (A : Set X) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨⟨z, show z ∈ (A : Set X) from hz ▸ mem_cluster_self ω z⟩,
    fun x hx => (cluster_eq_of_mem (show x ∈ cluster ω z by rw [hz]; exact hx)).trans hz⟩

private theorem realized_at {O : Finset (Fin v)} {ω : Env v} {A : Tuple v}
    (h : realized O ω A) (i) :
    (A i).Nonempty ∧ ∀ x ∈ A i,
      cluster (if i ∈ O then ω none else closeAt (O.biUnion A) (ω (some i))) x = (A i : Set X) := by
  split_ifs with hi
  · exact realize_at (h.1 i hi)
  · obtain ⟨x, _, hx⟩ := h.2 i hi
    exact realize_at ⟨x, hx.symm⟩

private theorem realized_localized {O : Finset (Fin v)} {ω : Env v} {A : Tuple v}
    (h : realized O ω A) : localized ω A := by
  intro i
  have hh := (realized_at h i).2
  split_ifs at hh
  · exact ⟨none, fun x hx y hy => by rw [hh x hx]; exact hy⟩
  · exact ⟨some i, fun x hx y hy =>
      Auxiliary13.mem_cluster_of_closeAt (by rw [hh x hx]; exact hy)⟩

private theorem unique_realized {O : Finset (Fin v)} {ω : Env v} {A A' : Tuple v}
    (h : realized O ω A) (h' : realized O ω A') (he : ∀ i, ∃ x ∈ A i, x ∈ A' i) : A = A' := by
  have hu : O.biUnion A = O.biUnion A' := by
    refine Finset.biUnion_congr rfl fun i hi => ?_
    obtain ⟨x, hx, hx'⟩ := he i
    exact Finset.coe_injective (((realize_at (h.1 i hi)).2 x hx).symm.trans
      ((realize_at (h'.1 i hi)).2 x hx'))
  funext i
  obtain ⟨x, hx, hx'⟩ := he i
  have hh := (realized_at h i).2 x hx
  rw [hu] at hh
  exact Finset.coe_injective (hh.symm.trans ((realized_at h' i).2 x hx'))

/-- Finiteness without cutoffs, for either exposure law and any volume labels. -/
theorem raw_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (conn : ∀ i j, Relation.ReflTransGen (fun a b =>
      ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) i j)
    (R : Env g.n → Tuple g.n → Prop) (η : Env g.n → Tuple g.n → Fin g.n → Bond → Bool)
    (O : Finset (Fin g.n)) (ho : ∀ ω A, R ω A →
      (∀ i ∈ O, (A i : Set X) ∈ clusters (ω none)) ∧
      ∀ i ∉ O, (A i : Set X) ∈ clustersOff (O.biUnion A) (ω (some i))) :
    exposureSum L β g root R η a (fun _ _ _ _ => 1) < ⊤ := by
  obtain ⟨d, hd⟩ := all_in_box g root L conn
  unfold exposureSum
  apply finite_of_small hβ _ d (g.n + (g.m + ∑ i, a i))
  intro ω n hn
  let B := box (d * (n + 1))
  let f : Tuple g.n → ℝ≥0∞ := fun A =>
    if R ω A ∧ (0 : X) ∈ A root then
      labelledWeight L g a (fun _ _ _ _ => 1) (η ω A) A / ((A root).card : ℝ≥0∞) else 0
  have hf (A) (ha : f A ≠ 0) : realized O ω A ∧ (0 : X) ∈ A root ∧
      labelledWeight L g a (fun _ _ _ _ => 1) (η ω A) A ≠ 0 := by
    unfold f at ha
    split_ifs at ha with h
    · exact ⟨ho ω A h.1, h.2, fun he => ha (by rw [he, ENNReal.zero_div])⟩
    · contradiction
  rw [pow_add]
  apply tuple_bound (f := f)
  · intro A ha
    obtain ⟨h, h0, hne⟩ := hf A ha
    have hall := hd n ω hn A h0 (linked_of_weight hne) (realized_localized h)
    refine ⟨fun i => (realized_at h i).1, hall, ?_⟩
    unfold f
    split_ifs
    · refine le_trans ?_ (weight_bound g L a (η ω A) A B hall)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (by
        exact_mod_cast Finset.card_pos.mpr (realized_at h root).1))
    · exact zero_le
  · exact fun A A' ha ha' => unique_realized (hf A ha).1 (hf A' ha').1

open Auxiliary150

@[expose] def occurs (S : Finset (Fin v)) (A : Tuple v) : Set (Bond → Bool) :=
  {ω | ∀ i ∈ S, (A i : Set X) ∈ clusters ω}

theorem occurs_meas (S : Finset (Fin v)) (A : Tuple v) : MeasurableSet (occurs S A) := by
  simp only [occurs, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have he : {ω | (A i : Set X) ∈ clusters ω} = ⋃ x : X, {ω | cluster ω x = (A i : Set X)} :=
    by ext ω; simp [clusters]
  rw [he]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

theorem genuine_formula (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (f : Tuple g.n → ℝ≥0∞) :
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => f A) =
    ∑' A : Tuple g.n, if Function.Injective A ∧ 0 ∈ A r then
      percolationMeasure L β (occurs Finset.univ A) *
       ((∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A / (A r).card) else 0 := by
  let w (A : Tuple g.n) := (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A / (A r).card
  let E := fun A : Tuple g.n => (fun ω : Env g.n => ω none) ⁻¹' occurs Finset.univ A
  have hm (A) : MeasurableSet (E A) := (occurs_meas _ _).preimage (measurable_pi_apply none)
  let u := fun A => if Function.Injective A ∧ (0 : X) ∈ A r then w A else 0
  have he (ω : Env g.n) (A : Tuple g.n) :
      (if ((∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A) ∧ (0 : X) ∈ A r
      then labelledWeight L g a (fun _ B _ _ => f B) (fun _ => ω none) A / (A r).card else 0) =
      (E A).indicator (fun _ => u A) ω := by
    simp only [label_identity, Set.indicator_apply, E, occurs, Set.mem_preimage,
      Set.mem_ofPred_eq, Finset.mem_univ, forall_const, u, w, and_assoc, ite_and]
  unfold exposureSum
  simp_rw [he]
  rw [lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hm A)]
  unfold E
  rw [(measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β) none).measure_preimage
      (occurs_meas _ _).nullMeasurableSet]
  unfold u
  split_ifs <;> simp [w, mul_comm]

private theorem occurs_det {S : Finset (Fin v)} {A : Tuple v} (ha : ∀ i, (A i).Nonempty) :
    determined (touching (S.biUnion A)) (occurs S A) := by
  intro ω η hag
  have hh (i) (hi : i ∈ S) :
      (A i : Set X) ∈ clusters ω ↔ (A i : Set X) ∈ clusters η := by
    obtain ⟨x, hx⟩ := ha i
    have he (σ : Config) : (A i : Set X) ∈ clusters σ ↔ cluster σ x = (A i : Set X) :=
      ⟨fun h => (realize_at h).2 x hx, fun h => ⟨x, h⟩⟩
    rw [he, he]
    apply Auxiliary59.cluster_eq_of_agree_touching (A i) x hx
    exact fun e he => hag e (touch_mono (Finset.subset_biUnion_of_mem A hi) he)
  exact ⟨fun h i hi => (hh i hi).mp (h i hi), fun h i hi => (hh i hi).mpr (h i hi)⟩

theorem occurs_insert (L : ℕ) (β : ℝ≥0) (S : Finset (Fin v)) (A : Tuple v)
    (ha : ∀ i, (A i).Nonempty) (hinj : Function.Injective A) (j : Fin v) (hj : j ∉ S) :
    percolationMeasure L β (occurs (insert j S) A) ≤
      percolationMeasure L β (occurs S A) *
        percolationMeasure L β {ω | (A j : Set X) ∈ clustersOff (S.biUnion A) ω} := by
  let B : Shape := ⟨A j, ha j⟩
  let U := S.biUnion A
  have hsub : occurs (insert j S) A ⊆ occurs S A ∩ atom U B := by
    intro ω h
    have hh := h j (Finset.mem_insert_self _ _)
    refine ⟨fun i hi => h i (Finset.mem_insert_of_mem hi), ?_⟩
    have hd : Disjoint B.1 (∅ ∪ U) := by
      rw [Finset.empty_union]
      refine Finset.disjoint_left.mpr fun x hx hu => ?_
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hu
      have he := (realize_at (h i (Finset.mem_insert_of_mem hi))).2 x hxi
      have he' := (realize_at hh).2 x hx
      exact hj (hinj (Finset.coe_injective (he.symm.trans he')) ▸ hi)
    have hB : ω ∈ atom ∅ B := by
      obtain ⟨x, hx⟩ := ha j
      exact atom_empty_iff.mpr ⟨x, hx, (realize_at hh).2 x hx⟩
    simpa only [Finset.empty_union] using
      ((atom_delete hd (Finset.disjoint_empty_right _)).mp hB).1
  refine (measure_mono hsub).trans_eq ?_
  simp only [percolationMeasure_eq_bernoulliPi]
  have hd : Disjoint (touching U) (touching B.1 \ touching U) :=
    Set.disjoint_left.mpr fun _ he he' => he'.2 he
  exact bernoulli_inter _ hd (occurs_meas _ _)
    (atom_measurable _ _) (occurs_det ha) (atom_determined U B)

theorem leaf_sum (L : ℕ) (β : ℝ≥0) {A U : Finset X} (h : A ⊆ U) (t : ℝ≥0∞) :
    (∑' B : Finset X, percolationMeasure L β {ω | (B : Set X) ∈ clustersOff U ω} *
      (if t ≤ (B.card : ℝ≥0∞) then mergeRate L A B else 0)) ≤
    ∑' y, ENNReal.ofReal (attachWeight L A y) * percolationMeasure L β
      {ω | y ∉ A ∧ t ≤ ((clusterOff A ω y).encard : ℝ≥0∞)} := by
  let E (y : X) := {ω | y ∉ A ∧ t ≤ ((clusterOff A ω y).encard : ℝ≥0∞)}
  have hm (y) : MeasurableSet (E y) := by
    by_cases hy : y ∈ A
    · simp [E, hy]
    simp only [E, hy, not_false_eq_true, true_and, clusterOff_of_notMem hy]
    exact measurableSet_le measurable_const (Bridge.measurable_coe_encard.comp (measurable_clusterOff A y))
  refine le_trans (Auxiliary93.shape_lintegral L β U (fun B =>
    if t ≤ (B.card : ℝ≥0∞) then mergeRate L A B else 0)).symm.le ?_
  let F (y : X) := (E y).indicator (fun _ => ENNReal.ofReal (attachWeight L A y))
  refine le_trans (b := ∫⁻ ω, ∑' y, F y ω ∂percolationMeasure L β) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    let D (B : Finset X) := fun y => if (B : Set X) ∈ clustersOff U ω ∧
      t ≤ (B.card : ℝ≥0∞) ∧ y ∈ B then ENNReal.ofReal (attachWeight L A y) else 0
    refine le_trans (b := ∑' B, ∑' y, D B y) (tsum_le_tsum fun B => ?_) ?_
    · by_cases hb : (B : Set X) ∈ clustersOff U ω
      · by_cases ht : t ≤ (B.card : ℝ≥0∞)
        · simp only [hb, ht, D, ite_true, true_and, Auxiliary49.mergeRate_finite_left]
          simpa only [Set.indicator_apply, Finset.mem_coe] using
            (tsum_subtype (B : Set X) (fun y => ENNReal.ofReal (attachWeight L A y))).le
        · simp [ht, hb]
      · simp [hb]
    · rw [tsum_comm]
      refine tsum_le_tsum fun y => ?_
      by_cases he : ∃ B, D B y ≠ 0
      · obtain ⟨B, hb⟩ := he
        have aux (C) (hc : D C y ≠ 0) : clusterOff U ω y = (C : Set X) ∧
            t ≤ (C.card : ℝ≥0∞) ∧ y ∈ C := by
          unfold D at hc
          split_ifs at hc with hC
          · exact ⟨(Auxiliary93.mem_shape_event hC.2.2).mp hC.1, hC.2⟩
          · contradiction
        obtain ⟨hB, ht, hy⟩ := aux B hb
        rw [tsum_eq_single B (fun C hc => by_contra fun hne =>
          hc (Finset.coe_injective ((aux C hne).1.symm.trans hB)))]
        have hs := Auxiliary227.clusterOff_mono h ω y
        rw [hB] at hs
        have hey : ω ∈ E y := by
          refine ⟨(hs hy).1, ?_⟩
          refine le_trans ?_ (ENat.toENNReal_le.mpr (Set.encard_le_encard hs))
          simpa using ht
        rw [show F y ω = _ from Set.indicator_of_mem hey _]
        unfold D
        split <;> simp
      · simp only [not_exists, not_not] at he
        simp [he]
  · rw [lintegral_tsum fun y => (measurable_const.indicator (hm y)).aemeasurable]
    exact le_of_eq (tsum_congr fun y => lintegral_indicator_const (hm y) _)

private theorem group_sum {ι κ : Type} [Nonempty ι] [DecidableEq κ] (D : Finset ι) (p : ι → κ)
    (f F : ι → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ x ∈ D, (∑ y ∈ D with p y = p x, f y) ≤ F x)
    (h' : ∀ E ⊆ D, Set.InjOn p E → (∑ x ∈ E, F x) ≤ C) :
    (∑ x ∈ D, f x) ≤ C := by
  let g (k : κ) := if h : ∃ x ∈ D, p x = k then h.choose else Classical.arbitrary ι
  have hg (k) (hk : k ∈ D.image p) : g k ∈ D ∧ p (g k) = k := by
    have he := Finset.mem_image.mp hk
    simp only [g, dite_eq_left he]
    exact he.choose_spec
  have hi : Set.InjOn g ↑(D.image p) :=
    fun k hk l hl he => (hg k hk).2.symm.trans ((congrArg p he).trans (hg l hl).2)
  let E := (D.image p).image g
  have he (x) (hx : x ∈ E) : x ∈ D ∧ g (p x) = x := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hg k hk).1, congrArg g (hg k hk).2⟩
  refine le_trans ?_ (h' E (fun x hx => (he x hx).1) (fun x hx y hy heq =>
    (he x hx).2.symm.trans ((congrArg g heq).trans (he y hy).2)))
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem p hx) f,
    Finset.sum_image hi]
  exact Finset.sum_le_sum fun k hk => by simpa only [(hg k hk).2] using h _ (hg k hk).1

@[expose] def edges (g : ContactGraph) (S : Finset (Fin g.n)) : Finset (Fin g.m) :=
  Finset.univ.filter fun e => (g.ends e).1 ∈ S ∧ (g.ends e).2 ∈ S

/-- Probability with a root volume factor and one normalized rate per retained contact. -/
@[expose] noncomputable def mass (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (b : ℝ≥0∞) (S : Finset (Fin g.n)) (A : Tuple g.n) : ℝ≥0∞ :=
  percolationMeasure L β (occurs S A) * (A r).card *
    ∏ e ∈ edges g S, mergeRate L (A (g.ends e).1) (A (g.ends e).2) / b

/-- A bound on all finite subsums, counting tuples only once on the retained positions. -/
@[expose] def Bound (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (b C : ℝ≥0∞) (ok : Tuple g.n → Prop) (S : Finset (Fin g.n)) : Prop :=
  ∀ D : Finset (Tuple g.n), (∀ A ∈ D, ok A) → Set.InjOn (fun A : Tuple g.n => S.restrict A) D →
    (∑ A ∈ D, mass g L β r b S A) ≤ C

private theorem step_mass {g : ContactGraph} {r i j : Fin g.n} {S : Finset (Fin g.n)}
    (hr : r ∈ S) (hi : i ∈ S) (hj : j ∉ S) (he : adj g i j)
    {b : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ⊤) {A B : Tuple g.n}
    (ha : ∀ i, (A i).Nonempty) (hinj : Function.Injective A)
    (hw : ∀ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2) ≤ b)
    (heq : ∀ i ∈ S, A i = B i) :
    mass g L β r b (insert j S) A ≤ mass g L β r b S B *
      (percolationMeasure L β {ω | (A j : Set X) ∈ clustersOff (S.biUnion B) ω} *
        (mergeRate L (B i) (A j) / b)) := by
  obtain ⟨e, he⟩ := he
  have h1 : e ∉ edges g S := by
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha, hb, hj]
  have h2 : insert e (edges g S) ⊆ edges g (insert j S) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [edges, ha, hb, hi]
    · obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem h,
        Finset.mem_insert_of_mem h'⟩
  have hrate : mergeRate L (A (g.ends e).1) (A (g.ends e).2) = mergeRate L (B i) (A j) := by
    rw [← heq i hi]
    rcases he with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
    exact Auxiliary45.mergeRate_symm _ _ _
  have hu : S.biUnion A = S.biUnion B := Finset.biUnion_congr rfl heq
  have ho : occurs S A = occurs S B := by
    ext ω
    exact forall_congr' fun k => forall_congr' fun hk => by rw [heq k hk]
  have hp := occurs_insert L β S A ha hinj j hj
  rw [hu, ho] at hp
  unfold mass
  refine le_trans (mul_le_mul' (mul_le_mul_left hp _)
    (Finset.prod_le_prod_of_subset_of_le_one h2 (fun k _ _ =>
      (ENNReal.div_le_iff hb hb').mpr (by rw [one_mul]; exact hw k)))) ?_
  rw [Finset.prod_insert h1, hrate, heq r hr]
  have hprod : (∏ e ∈ edges g S, mergeRate L (A (g.ends e).1) (A (g.ends e).2) / b) =
      ∏ e ∈ edges g S, mergeRate L (B (g.ends e).1) (B (g.ends e).2) / b := by
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hk
    rw [heq _ h, heq _ h']
  rw [hprod]
  exact le_of_eq (by ac_rfl)

/-- Grow the retained set along a spanning tree. Conditioning on all previously
exposed positions costs at most the one-parent sum. Every extra edge is capped. -/
theorem grow_bound (g : ContactGraph) {r : Fin g.n}
    {b C t : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ⊤) {ok : Tuple g.n → Prop}
    (ho : ∀ A, ok A → (∀ i, (A i).Nonempty) ∧ Function.Injective A ∧
      (∀ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2) ≤ b) ∧
      (∀ i, t ≤ ((A i).card : ℝ≥0∞)) ∧
      ∀ i, (∑' y, ENNReal.ofReal (attachWeight L (A i) y) *
        percolationMeasure L β {ω | y ∉ A i ∧ t ≤ ((clusterOff (A i) ω y).encard : ℝ≥0∞)}) ≤ b)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b =>
      ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) i j)
    {S : Finset (Fin g.n)} (hr : r ∈ S) (h : Bound g L β r b C ok S) :
    Bound g L β r b C ok Finset.univ := by
  suffices step : ∀ T : Finset (Fin g.n), r ∈ T → Bound g L β r b C ok T →
      ∀ i ∈ T, ∀ j ∉ T, adj g i j → Bound g L β r b C ok (insert j T) by
    let V := Finset.univ.filter fun T => r ∈ T ∧ Bound g L β r b C ok T
    obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image V Finset.card
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, h⟩⟩
    obtain ⟨_, hr', ht'⟩ := Finset.mem_filter.mp ht
    suffices T = Finset.univ by rwa [← this]
    refine Finset.eq_univ_of_forall fun j => ?_
    induction hc r j with
    | refl => exact hr'
    | @tail i j _ he hi =>
      by_contra hj
      have hh := hmax (insert j T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_of_mem hr', step T hr' ht' i hi j hj he⟩)
      rw [Finset.card_insert_of_notMem hj] at hh
      omega
  intro T hr' ht i hi j hj he D hd hin
  refine group_sum D (fun A : Tuple g.n => T.restrict A) _ (mass g L β r b T) C ?_
    (fun E hE => ht E (fun A ha => hd A (hE ha)))
  intro B hB
  let R := D.filter fun A => T.restrict A = T.restrict B
  have eq {A} (ha : A ∈ R) (k) (hk : k ∈ T) : A k = B k :=
    congrFun (Finset.mem_filter.mp ha).2 ⟨k,hk⟩
  have hij : Set.InjOn (fun A : Tuple g.n => A j) R := by
    intro A ha A' ha' heq
    apply hin (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1
    funext ⟨k,hk⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact heq
    · exact (eq ha k hk).trans (eq ha' k hk).symm
  have hleaf := (leaf_sum L β (Finset.subset_biUnion_of_mem B hi) t).trans
    ((ho B (hd B hB)).2.2.2.2 i)
  have hsum := (sum_le_tsum (R.image fun A => A j)).trans hleaf
  rw [Finset.sum_image hij] at hsum
  have hmul := mul_le_mul_right ((ENNReal.div_le_iff hb hb').mpr
    (hsum.trans_eq (one_mul b).symm)) (mass g L β r b T B)
  rw [mul_one, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum] at hmul
  refine le_trans ?_ hmul
  apply Finset.sum_le_sum
  intro A ha
  obtain ⟨hne, ha', hw, hv, _⟩ := ho A (hd A (Finset.mem_filter.mp ha).1)
  rw [ite_eq_left (hv j), mul_assoc _ (mergeRate _ _ _) b⁻¹]
  exact step_mass hr' hi hj he hb hb' hne ha' hw (eq ha)

theorem pair_le_bracket (L : ℕ) (β : ℝ≥0) (D : Finset (Finset X × Finset X))
    (hD : ∀ p ∈ D, 0 ∈ p.1 ∧ p.1 ≠ p.2) (F : Set X → Set X → ℝ≥0∞) :
    (∑ p ∈ D, percolationMeasure L β {ω | (p.1 : Set X) ∈ clusters ω ∧ (p.2 : Set X) ∈ clusters ω} *
      p.2.card * F p.1 p.2) ≤ rootBracket L β (fun ω A =>
        ∑' B : {B : Set X // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set X).encard : ℝ≥0∞) * F A B) := by
  let E (p : Finset X × Finset X) := {ω | (p.1 : Set X) ∈ clusters ω ∧ (p.2 : Set X) ∈ clusters ω}
  have hm (p) : MeasurableSet (E p) := by
    have he (A : Finset X) : {ω | (A : Set X) ∈ clusters ω} =
        ⋃ x, {ω | cluster ω x = (A : Set X)} := by ext; simp [clusters]
    have h (A) := (he A).symm ▸ MeasurableSet.iUnion (fun x => measurableSet_cluster_eq x (A : Set X))
    exact (h p.1).inter (h p.2)
  let f (p : Finset X × Finset X) := (E p).indicator (fun _ => (p.2.card : ℝ≥0∞) * F p.1 p.2)
  refine le_trans (b := ∫⁻ ω, ∑ p ∈ D, f p ω ∂percolationMeasure L β) ?_ (lintegral_mono fun ω => ?_)
  · rw [lintegral_finsetSum _ fun p _ => (measurable_const.indicator (hm p))]
    exact Finset.sum_le_sum fun p _ => le_of_eq (by
      rw [lintegral_indicator_const (hm p) _, mul_assoc, mul_comm])
  let K := cluster ω 0
  let T := D.filter fun p => ω ∈ E p
  let S := {B : Set X | B ∈ clusters ω ∧ B ≠ K}
  have ha (p) (hp : p ∈ T) : K = (p.1 : Set X) :=
    (realize_at (Finset.mem_filter.mp hp).2.1).2 _ (hD p (Finset.mem_filter.mp hp).1).1
  let g : T → S := fun p => ⟨p.val.2,(Finset.mem_filter.mp p.property).2.2, by
    rw [ha _ p.property]; exact Finset.coe_injective.ne (hD _ (Finset.mem_filter.mp p.property).1).2.symm⟩
  have hi : Function.Injective g := fun p q h => Subtype.ext (Prod.ext
    (Finset.coe_injective ((ha _ p.property).symm.trans (ha _ q.property))) (Finset.coe_injective (congrArg Subtype.val h)))
  rw [← Finset.sum_subset (Finset.filter_subset (fun p => ω ∈ E p) D)
    (fun p hp hn => Set.indicator_of_notMem (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)) _),
    ← Finset.sum_attach, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi _)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun p _ => ?_
  change f p ω ≤ (K.encard : ℝ≥0∞) * ((p.val.2 : Set X).encard : ℝ≥0∞) * F K p.val.2 * (K.encard : ℝ≥0∞)⁻¹
  unfold f
  rw [Set.indicator_of_mem (Finset.mem_filter.mp p.property).2,ha _ p.property]
  have h := Finset.card_pos.mpr (show p.val.1.Nonempty from ⟨0,(hD _ (Finset.mem_filter.mp p.property).1).1⟩)
  simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
  rw [mul_assoc (↑p.val.1.card : ℝ≥0∞), mul_comm _ ((↑p.val.1.card : ℝ≥0∞)⁻¹),
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by finiteness), one_mul]

end ClusterGraphTruncationBounds
end Auxiliary2975
end Z6
