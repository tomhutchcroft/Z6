module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Foundations.UniformIntegrability
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Sharpness
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.DeficitPositivityAux

/-!
# A sprinkling estimate for path observables
Exponential radius tails allow a polynomial cost for observing a path and its two exterior roots.
We apply the estimate separately to the two laws.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary547

abbrev X := Fin 6 → ℤ
abbrev Ω := Bond → Bool
abbrev Wave := EuclideanSpace ℝ (Fin 6)
abbrev T (n : ℕ) := Fin n → Finset X
variable {L n : ℕ} {β b γ : ℝ≥0}
open Foundations Auxiliary218

noncomputable def capacity (D : ℝ) (m : ℕ) := D * (2 * m + 1 : ℝ) ^ 6

theorem cap_one {D : ℝ} (hd : 1 ≤ D) (m : ℕ) : 1 ≤ capacity D m :=
  one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (by simp))

private theorem summable_cap {c : ℝ} (hc : 0 < c) (D : ℝ) (p : ℕ) :
    Summable fun m => capacity D m ^ p * Real.exp (-(c * m)) := by
  simpa only [capacity, mul_pow, pow_mul] using
    summable_pow_mul_exp (C := D ^ p) hc (6 * p)

private theorem layers {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {c D M R : ℝ} (hc : 0 < c) (hd : 1 ≤ D) (hm : 0 ≤ M) (hr : 0 ≤ R) (p : ℕ)
    {E : ℕ → Set α} (he : ∀ m, MeasurableSet (E m))
    (hb : ∀ m, μ.real (E m) ≤ R * capacity D m ^ 2 * Real.exp (-(c * m)))
    {f : α → ℂ} (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, f x ≠ 0 → ∃ m, x ∈ E m ∧ ‖f x‖ ≤ M * capacity D m ^ p) :
    Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤
      M * R * ∑' m, capacity D m ^ (p+2) * Real.exp (-(c * m)) := by
  have hp (m : ℕ) := zero_le_one.trans (cap_one hd m)
  let w := fun m => ENNReal.ofReal (M * capacity D m ^ p)
  have ht : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal
      (M * R * ∑' m, capacity D m ^ (p+2) * Real.exp (-(c * m))) := by
    calc
      _ ≤ ∫⁻ x, ∑' m, (E m).indicator (fun _ => w m) x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [h] with x hx
        by_cases h0 : f x = 0
        · simp [h0]
        obtain ⟨m, h1, h2⟩ := hx h0
        refine (ENNReal.ofReal_le_ofReal h2).trans ?_
        exact le_trans (by rw [Set.indicator_of_mem h1])
          (le_tsum (fun i => (E i).indicator (fun _ => w i) x) m)
      _ = ∑' m, w m * μ (E m) := by
        rw [lintegral_tsum fun i => (measurable_const.indicator (he i)).aemeasurable]
        exact tsum_congr fun i => lintegral_indicator_const (he i) _
      _ ≤ _ := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun i => by have := hp i; positivity) ((summable_cap hc D (p+2)).mul_left _)]
        refine tsum_le_tsum fun i => ?_
        have := hp i
        rw [← ofReal_measureReal (μ := μ) (s := E i), show w i = _ from rfl,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ M * capacity D i ^ p)).trans ?_
        rw [pow_add]
        exact le_of_eq (by ring)
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).2
    (lt_of_le_of_lt ht ENNReal.ofReal_lt_top)⟩, (norm_integral_le_lintegral_norm f).trans ?_⟩
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans ?_
  rw [ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg hm hr) (tsum_nonneg fun m => by have := hp m; positivity)

noncomputable def bad (S : ℕ → Finset X) (m : ℕ) : Set Ω :=
  ⋃ x ∈ S m, shiftConfig (-x) ⁻¹' reachEvent m

private theorem mbad (S : ℕ → Finset X) (m : ℕ) : MeasurableSet (bad S m) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ =>
    (Bridge.measurableSet_reach m).preimage (shiftConfig (-x)).measurable

theorem near {S : ℕ → Finset X} {m : ℕ} {ω : Ω} (h : ω ∉ bad S m)
    {x y : X} (hx : x ∈ S m) (hy : y ∈ cluster ω x) : ‖y - x‖ < m := by
  by_contra! hd
  apply h
  refine Set.mem_iUnion₂.mpr ⟨x, hx, y - x, ?_, hd⟩
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    (add_mem_cluster_shiftConfig_iff (-x) ω x y).2 hy

def Agree (A : Finset X) (ω η : Ω) := ∀ x ∈ A, ∀ y ∈ A, ∀ e : Bond, e.val = s(x,y) → ω e = η e

private def hit (A : Finset X) : Set Ω :=
  ⋃ x ∈ A, ⋃ y ∈ A, {ω | ω (mkBond x y) = true}

private theorem mhit (A : Finset X) : MeasurableSet (hit A) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun y _ =>
      (measurable_pi_apply (mkBond x y)) (measurableSet_singleton _)

private theorem hit_le (hL : 1 ≤ L) (a : ℝ≥0) (A : Finset X) :
    (percolationMeasure L a).real (hit A) ≤ (A.card : ℝ) ^ 2 * a := by
  have h (e : Bond) : (percolationMeasure L a).real {ω | ω e = true} ≤ a := by
    have he : bondRate L e ≤ 1 := by
      rcases bondRate_cases L e with hz|hz
      · simp [hz]
      rw [hz, entryJ]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL)
    rw [Measure.real, percolation_eval_true]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg a.coe_nonneg (bondRate_nonneg L e)))))]
    linarith [Real.add_one_le_exp (-((a : ℝ) * bondRate L e)),
      mul_le_of_le_one_right a.coe_nonneg he]
  unfold hit
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ =>
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => h (mkBond x y))) ?_
  simp [sq, mul_assoc]

structure Local (D : ℝ) (p : ℕ) (M : ℝ) (f : Ω → ℂ) (S : ℕ → Finset X) : Prop where
  meas : Measurable f
  start : (S 0).Nonempty
  size : ∀ m, ((S m).card : ℝ) ≤ capacity D m ∧ ((S (m+1)).card : ℝ) ≤ capacity D m
  bound : ∀ m ω, ω ∉ bad S (m+1) → ‖f ω‖ ≤ M * capacity D m ^ p
  stable : ∀ m ω, ω ∉ bad S (m+1) → ∀ η ≤ ω, Agree (S (m+1)) ω η → f ω = f η

private theorem no_bad {S : ℕ → Finset X} {m : ℕ} {ω η : Ω}
    (h : ω ∉ bad S m) (hle : η ≤ ω) : η ∉ bad S m := by
  intro h'
  obtain ⟨x, hx, y, hy, hd⟩ := Set.mem_iUnion₂.mp h'
  have hs : shiftConfig (-x) η ≤ shiftConfig (-x) ω := by
    intro e
    obtain ⟨i, rfl⟩ := (bondTranslate (-x)).surjective e
    rw [shiftConfig_apply_bondTranslate, shiftConfig_apply_bondTranslate]
    exact hle i
  exact h (Set.mem_iUnion₂.mpr ⟨x, hx, y, cluster_mono hs _ hy, hd⟩)

private theorem interpolate {z P t a C : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hc : 1 ≤ C) (hz : z ≤ C * P * a ^ 4) (hz' : z ≤ P * t ^ 4) :
    z ≤ C * t ^ 3 * P * a := by
  have : 0 ≤ C := zero_le_one.trans hc
  rcases le_total a t with h|h
  · refine hz.trans ?_
    rw [pow_succ, ← mul_assoc, mul_right_comm C]
    gcongr
  · calc z ≤ P * t ^ 4 := hz'
         _ ≤ C * (P * t ^ 3 * t) := by
           rw [mul_assoc P, ← pow_succ]
           exact le_mul_of_one_le_left (by positivity) hc
         _ ≤ C * (P * t ^ 3 * a) := by gcongr
         _ = _ := by ring

/-- Uniform bound and modulus of continuity. A change of intensity of size t⁴
costs at most a constant times t³. -/
theorem local_estimate (hL : 1 ≤ L) (hg : (γ : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ} (hd : 1 ≤ D) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {β b : ℝ≥0}, β ≤ b → b ≤ γ → ∀ {t M : ℝ}, 0 ≤ t →
      (b : ℝ) - β ≤ t ^ 4 → 0 ≤ M → ∀ {f S}, Local D p M f S →
      Integrable f (percolationMeasure L b) ∧ Integrable f (percolationMeasure L β) ∧
      ‖∫ ω, f ω ∂percolationMeasure L b‖ ≤ K * M ∧
      ‖(∫ ω, f ω ∂percolationMeasure L b) - ∫ ω, f ω ∂percolationMeasure L β‖ ≤ K * M * t^3 := by
  obtain ⟨c, hc, C₀, htail⟩ := (subcritical_uniform_integrability hL hg).1
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hc' : 0 < c / 4 := by positivity
  have hC' := zero_le_one.trans hC
  let V := ∑' m, capacity D m ^ (p+2) * Real.exp (-(c / 4 * m))
  have hp (m : ℕ) := zero_le_one.trans (cap_one hd m)
  have hv : 0 ≤ V := tsum_nonneg fun m => by have := hp m; positivity
  refine ⟨2 * C * V, by positivity, ?_⟩
  intro β b hβ hb t M ht hδ hm f S hf
  let μ := (percolationMeasure L β).prod (percolationMeasure L (b-β))
  have hu : MeasurePreserving supC μ (percolationMeasure L b) :=
    ⟨measurable_supC, Auxiliary59.superposition_law L β b hβ⟩
  have hl : MeasurePreserving Prod.fst μ (percolationMeasure L β) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd μ (percolationMeasure L (b-β)) := measurePreserving_snd
  let E (m : ℕ) := supC ⁻¹' bad S m
  have he m : MeasurableSet (E m) := (mbad S m).preimage measurable_supC
  have hsmall (m : ℕ) :
      μ.real (E m) ≤ C * capacity D m ^ 2 * Real.exp (-(c * m)) := by
    rw [show E m = _ from rfl, hu.measureReal_preimage (mbad S m).nullMeasurableSet]
    unfold bad
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h1 (x : X) : (percolationMeasure L b).real (shiftConfig (-x) ⁻¹' reachEvent m) ≤
        C * Real.exp (-(c * m)) := by
      rw [(measurePreserving_shiftConfig L b (-x)).measureReal_preimage (s := reachEvent m)
        (Bridge.measurableSet_reach m).nullMeasurableSet, Measure.real]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((htail b hb).2.2 m |>.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 C₀)
          (Real.exp_pos _).le)))).trans ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ C]
    have := hp m
    gcongr
    exact (hf.size m).1.trans (le_self_pow₀ (cap_one hd m) (by decide))
  have hae : ∀ᵐ q ∂μ, ∃ m, q ∈ E m ∧ q ∉ E (m+1) := by
    have hall : ∀ᵐ q ∂μ, ∃ m, q ∉ E m := by
      rw [ae_iff, ← measureReal_eq_zero_iff]
      refine le_antisymm (ge_of_tendsto' ((summable_cap hc D 2).mul_left C).tendsto_atTop_zero
        fun m => ?_) measureReal_nonneg
      rw [← mul_assoc]
      exact (measureReal_mono (fun q hq => by
        by_contra hn; exact hq ⟨m, hn⟩) (measure_ne_top μ (E m))).trans (hsmall m)
    filter_upwards [hall] with q hq
    obtain ⟨x,hx⟩ := hf.start
    have h0 : q ∈ E 0 := Set.mem_iUnion₂.mpr ⟨x,hx,mem_reachEvent_zero _⟩
    obtain ⟨m, heq⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Nat.find hq ≠ 0 from fun h => (h ▸ Nat.find_spec hq) h0)
    exact ⟨m, by by_contra h; exact Nat.find_min hq (by omega : m < Nat.find hq) h,
      by simpa only [heq] using Nat.find_spec hq⟩
  have hbase {g : Om → Ω} (hmg : Measurable g) (hg : ∀ q, g q ≤ supC q) :
      Integrable (f ∘ g) μ ∧ ‖∫ q, f (g q) ∂μ‖ ≤ M * C * V := by
    refine layers hc' hd hm hC' p he (fun m => (hsmall m).trans ?_) (hf.meas.comp hmg) ?_
    · gcongr; linarith
    filter_upwards [hae] with q hq
    obtain ⟨m, h1, h2⟩ := hq
    exact fun _ => ⟨m, h1, hf.bound m _ (no_bad h2 (hg q))⟩
  have hle (q : Om) : q.1 ≤ supC q :=
    fun e => Bool.le_iff_imp.2 fun h => by simp [supC, h]
  obtain ⟨iu, hnorm⟩ := hbase hu.measurable (fun _ => le_rfl)
  have il := (hbase hl.measurable hle).1
  refine ⟨(hu.integrable_comp hf.meas.aestronglyMeasurable).mp iu,
    (hl.integrable_comp hf.meas.aestronglyMeasurable).mp il, ?_⟩
  have hmap {a : ℝ≥0} {g : Om → Ω} (h : MeasurePreserving g μ (percolationMeasure L a)) :
      (∫ ω, f ω ∂percolationMeasure L a) = ∫ q, f (g q) ∂μ := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.meas.aestronglyMeasurable]
  rw [hmap hu, hmap hl, ← integral_sub (f := fun q => f (supC q)) (g := fun q => f q.1) iu il]
  refine ⟨hnorm.trans (by nlinarith [mul_nonneg (mul_nonneg hm hC') hv]), ?_⟩
  let F m := E m ∩ Prod.snd ⁻¹' hit (S (m+1))
  have hF m : μ.real (F m) ≤ C * t ^ 3 * capacity D m ^ 2 * Real.exp (-(c / 4 * m)) := by
    apply interpolate (sq_nonneg _) ht (Real.exp_pos _).le hC
    · rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * -(c / 4 * m) = -(c * m) by push_cast; ring]
      exact (measureReal_mono inter_subset_left).trans (hsmall m)
    refine (measureReal_mono inter_subset_right).trans ?_
    rw [hs.measureReal_preimage (mhit _).nullMeasurableSet]
    refine (hit_le hL _ _).trans ?_
    rw [NNReal.coe_sub hβ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hf.size m).2 2) hδ
      (sub_nonneg.mpr (by exact_mod_cast hβ)) (sq_nonneg _)
  refine (layers hc' hd (show 0 ≤ 2 * M by positivity) (by positivity) p
    (fun m => (he m).inter ((mhit _).preimage measurable_snd)) hF
    ((hf.meas.comp hu.measurable).sub (hf.meas.comp hl.measurable)) ?_).2.trans ?_
  · filter_upwards [hae] with q hq
    obtain ⟨m, h1, h2⟩ := hq
    intro hne
    refine ⟨m, ⟨h1, ?_⟩, (norm_sub_le _ _).trans ?_⟩
    · by_contra h
      apply hne
      apply sub_eq_zero.mpr
      apply hf.stable m _ h2 _ (hle q)
      intro x hx y hy e heq
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp (heq ▸ e.2)
      have he' : e = mkBond x y := Subtype.ext (heq.trans (mkBond_val hxy).symm)
      have hz : q.2 e ≠ true := fun ho => h (Set.mem_iUnion₂.mpr ⟨x,hx,
        Set.mem_iUnion₂.mpr ⟨y,hy,he' ▸ ho⟩⟩)
      simp [supC, Bool.eq_false_iff.mpr hz]
    · exact (add_le_add (hf.bound m _ h2) (hf.bound m _ (no_bad h2 (hle q)))).trans
        (le_of_eq (by ring))
  · unfold V
    exact le_of_eq (by ring)

theorem cluster_same {S : Finset X} {ω η : Ω} (hle : η ≤ ω) (ha : Agree S ω η)
    {x : X} (h : cluster ω x ⊆ S) : cluster ω x = cluster η x := by
  refine Set.Subset.antisymm ?_ (cluster_mono hle _)
  intro y hy
  change Relation.ReflTransGen _ x y at hy ⊢
  induction hy with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    refine ih.tail ⟨hab.choose, ?_⟩
    rw [← ha a (h hxa) b (h (hxa.tail hab)) _ rfl]
    exact hab.choose_spec

private theorem off_same {S : Finset X} {ω η : Ω} (hle : η ≤ ω) (ha : Agree S ω η)
    (U : Finset X) {x : X} (h : cluster ω x ⊆ S) : clusterOff U ω x = clusterOff U η x := by
  by_cases hx : x ∈ U
  · simp [clusterOff_of_mem hx]
  rw [clusterOff_of_notMem hx, clusterOff_of_notMem hx]
  apply cluster_same (S := S)
  · intro e
    unfold closeAt
    split
    · exact le_rfl
    exact hle e
  · intro a ha' b hb e he
    simp only [closeAt, ha a ha' b hb e he]
  · exact fun y hy => h (Auxiliary47.clusterOff_subset_cluster U ω x ⟨hx, hy⟩)

def box (m : ℕ) : Finset X := Finset.Icc (fun _ => -(m : ℤ)) (fun _ => (m : ℤ))

theorem card_box (m : ℕ) : (box m).card = (2 * m + 1) ^ 6 := by
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem mem_box {m : ℕ} {x : X} (h : ‖x‖ ≤ m) : x ∈ box m := by
  have hh := abs_le_of_norm_lt (m := m) (lt_of_le_of_lt h (lt_add_one _))
  exact Finset.mem_Icc.mpr ⟨fun i => neg_le_of_abs_le (hh i), fun i => le_of_abs_le (hh i)⟩

private def around (u v : X) (m : ℕ) : Finset X :=
  (box m).image (· + u) ∪ (box m).image (· + v)

private theorem around_sub {u v : X} {m : ℕ} {ω : Ω} (h : ω ∉ bad (around u v) m) :
    cluster ω u ⊆ around u v m ∧ cluster ω v ⊆ around u v m := by
  have h0 : (0 : X) ∈ box m := mem_box (by simp)
  have hu : u ∈ around u v m := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,h0,zero_add _⟩)
  have hv : v ∈ around u v m := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,h0,zero_add _⟩)
  exact ⟨fun z hz => Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨z-u,mem_box (near h hu hz).le,sub_add_cancel _ _⟩),
    fun z hz => Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨z-v,mem_box (near h hv hz).le,sub_add_cancel _ _⟩)⟩

private theorem around_size (u v : X) (m : ℕ) :
    ((around u v m).card : ℝ) ≤ capacity (2 * 3^6) m ∧
    ((around u v (m+1)).card : ℝ) ≤ capacity (2 * 3^6) m := by
  suffices ∀ j ≤ m+1, ((around u v j).card : ℝ) ≤ capacity (2 * 3^6) m from
    ⟨this m (by omega), this _ le_rfl⟩
  intro j hj
  have hcard : (around u v j).card ≤ (box j).card + (box j).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rw [card_box, ← two_mul] at hcard
  unfold capacity
  rw [mul_assoc, ← mul_pow]
  exact_mod_cast hcard.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    (by omega : 2*j+1 ≤ 3*(2*m+1)) 6))

private noncomputable def waveSum (F : Finset X) (w : X → ℂ) (A : Set X) :=
  ∑ z ∈ F, if z ∈ A then w z else 0

private theorem wave_bound {F S : Finset X} {w : X → ℂ} (hw : ∀ z, ‖w z‖ = 1)
    {A : Set X} (ha : A ⊆ S) : ‖waveSum F w A‖ ≤ S.card := by
  rw [waveSum, ← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp only [hw, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (show F.filter (· ∈ A) ⊆ S from
    fun z hz => ha (Finset.mem_filter.mp hz).2)

private theorem wave_meas (U F : Finset X) (w : X → ℂ) (u : X) :
    Measurable (fun ω => waveSum F w (clusterOff U ω u)) :=
  Finset.measurable_fun_sum _ fun z _ => Measurable.ite
    ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem z)) measurable_const measurable_const

private theorem wave_local (U : Finset X) (u v : X) (f : Set X → Set X → ℂ)
    (hm : Measurable fun ω => f (clusterOff U ω u) (clusterOff U ω v))
    (hb : ∀ (A B : Set X) (S : Finset X), A ⊆ S → B ⊆ S → 1 ≤ (S.card : ℝ) →
      ‖f A B‖ ≤ (S.card : ℝ)^2) :
    Local (2*3^6) 2 1 (fun ω => f (clusterOff U ω u) (clusterOff U ω v)) (around u v) := by
  have h0 (n : ℕ) : (around u v n).Nonempty :=
    ⟨u, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,mem_box (by simp),zero_add _⟩)⟩
  refine ⟨hm, h0 _, around_size _ _, ?_, ?_⟩
  · intro m ω ho
    obtain ⟨hu,hv⟩ := around_sub ho
    rw [one_mul]
    refine (hb _ _ _ ((Auxiliary47.clusterOff_subset_cluster _ _ _).trans hu)
      ((Auxiliary47.clusterOff_subset_cluster _ _ _).trans hv) ?_).trans
        (pow_le_pow_left₀ (by positivity) (around_size u v m).2 2)
    exact_mod_cast (h0 _).card_pos
  · intro m ω ho η hle ha
    obtain ⟨hu,hv⟩ := around_sub ho
    rw [off_same hle ha U hu, off_same hle ha U hv]

private noncomputable def jointWave (F : Finset X) (a d : X → ℂ) (v : X) (A B : Set X) :=
  if v ∉ A then waveSum F a A * waveSum F d B else 0

private theorem avg_wave (L : ℕ) (b : ℝ≥0) (F U : Finset X) (a : X → ℂ) (u : X) :
    (∫ ω, waveSum F a (clusterOff U ω u) ∂percolationMeasure L b) =
    ∑ z ∈ F, ((twoPointOff L b U u z).toReal : ℂ) * a z := by
  let E z := {ω | z ∈ clusterOff U ω u}
  have hm z : MeasurableSet (E z) := (Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem z)
  change (∫ ω, ∑ z ∈ F, (E z).indicator (fun _ => a z) ω ∂percolationMeasure L b) = _
  rw [integral_finsetSum _ (fun z _ => (integrable_const _).indicator (hm z))]
  exact Finset.sum_congr rfl fun z _ => by
    rw [integral_indicator_const _ (hm z), Complex.real_smul]; rfl

private theorem avg_joint (L : ℕ) (b : ℝ≥0) (F U : Finset X) (a d : X → ℂ) (u v : X) :
    (∫ ω, jointWave F a d v (clusterOff U ω u) (clusterOff U ω v) ∂percolationMeasure L b) =
      ∑ z ∈ F, ∑ y ∈ F, ((percolationMeasure L b {ω | z ∈ clusterOff U ω u ∧
        y ∈ clusterOff U ω v ∧ v ∉ clusterOff U ω u}).toReal : ℂ) * (a z * d y) := by
  let E z y := {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧ v ∉ clusterOff U ω u}
  have hm z y : MeasurableSet (E z y) := Auxiliary47.measurable_off_pair U u v z y
  have he (ω : Ω) : jointWave F a d v (clusterOff U ω u) (clusterOff U ω v) =
      ∑ z ∈ F, ∑ y ∈ F, (E z y).indicator (fun _ => a z * d y) ω := by
    by_cases hv : v ∈ clusterOff U ω u
    · simp [jointWave, hv, E]
    simp only [jointWave, ite_eq_left hv, waveSum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    simp [Set.indicator_apply, E, hv, ite_mul, mul_ite, ← ite_and, and_comm]
  simp_rw [he]
  have hi z y : Integrable ((E z y).indicator (fun _ => a z * d y)) (percolationMeasure L b) :=
    (integrable_const _).indicator (hm z y)
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun y _ => hi z y]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun y _ => hi z y]
  exact Finset.sum_congr rfl fun y _ => by
    rw [integral_indicator_const _ (hm z y), Complex.real_smul]; rfl

private theorem phase_split (k : Wave) (z y : X) :
    F16.latticePhase k (y-z) = F16.latticePhase k (-z) * F16.latticePhase k y := by
  have he : latticeEuclid (y-z) = latticeEuclid (-z) + latticeEuclid y := by
    ext i
    simp [latticeEuclid, sub_eq_neg_add]
  simp only [F16.latticePhase, he, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

private noncomputable def block (L : ℕ) (b : ℝ≥0) (k : Wave) (U : Finset X) (u v : X)
    (F : Finset X) :=
  ∑ z ∈ F, ∑ y ∈ F, F16.latticePhase k (y - z) * (vertexDeficit L b U u z v y : ℂ)

private theorem block_eq (L : ℕ) (b : ℝ≥0) (k : Wave) (U : Finset X) (u v : X) (F : Finset X) :
    let a := fun z => F16.latticePhase k (-z)
    let d := F16.latticePhase k
    let μ := percolationMeasure L b
    block L b k U u v F =
      (∫ ω, waveSum F a (clusterOff U ω u) ∂μ) * (∫ ω, waveSum F d (clusterOff U ω v) ∂μ) -
      ∫ ω, jointWave F a d v (clusterOff U ω u) (clusterOff U ω v) ∂μ := by
  dsimp only
  rw [avg_wave, avg_wave, avg_joint, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [phase_split, vertexDeficit, ENNReal.toReal_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem block_limit (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Wave)
    (U : Finset X) (u v : X) :
    Tendsto (block L b k U u v) atTop (𝓝 (∑' z, ∑' y, F16.latticePhase k (y-z) *
      (vertexDeficit L b U u z v y : ℂ))) := by
  have hs : Summable (fun p : X × X => F16.latticePhase k (p.2-p.1) *
      (vertexDeficit L b U u p.1 v p.2 : ℂ)) :=
    Summable.of_norm_bounded (Auxiliary47.offDeficit_one_eq_tsum_vertex hb U u v).1 fun p => by
      rw [norm_mul, show ‖F16.latticePhase k (p.2-p.1)‖ = 1 by simp [F16.latticePhase],
        one_mul, Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg _ _ _ _ _ _ _)]
  have hprod : Tendsto (fun F : Finset X => F ×ˢ F) atTop atTop := by
    refine tendsto_atTop.2 fun s => ?_
    filter_upwards [eventually_ge_atTop (s.image Prod.fst), eventually_ge_atTop (s.image Prod.snd)]
      with F h1 h2
    exact Finset.subset_product.trans (Finset.product_subset_product h1 h2)
  have h := hs.hasSum.comp hprod
  rw [hs.tsum_prod] at h
  unfold block
  simpa only [Function.comp_def, Finset.sum_product] using! h

private theorem prod_diff {x y z x' y' z' : ℂ} {K T : ℝ}
    (hx : ‖x‖ ≤ K) (hy : ‖y'‖ ≤ K)
    (hdx : ‖x-x'‖ ≤ K*T) (hdy : ‖y-y'‖ ≤ K*T) (hdz : ‖z-z'‖ ≤ K*T) :
    ‖(x*y-z)-(x'*y'-z')‖ ≤ (2*K^2 + K)*T := by
  rw [show (x*y-z)-(x'*y'-z') = x*(y-y')+(x-x')*y'-(z-z') by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hdz).trans ?_)
  rw [norm_mul, norm_mul]
  refine (add_le_add_left (add_le_add
    (mul_le_mul hx hdy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hdx hy (norm_nonneg _) ((norm_nonneg _).trans hdx))) _).trans ?_
  exact le_of_eq (by ring)

private noncomputable def kernel (L : ℕ) (b : ℝ≥0) (k : Wave) (U : Finset X) (u v : X) :=
  ∑' z, ∑' y, F16.latticePhase k (y-z) * (vertexDeficit L b U u z v y : ℂ)

private theorem kernel_estimate (hL : 1 ≤ L) (hg : (γ : ℝ≥0∞) < criticalIntensity L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β b : ℝ≥0}, β ≤ b → b ≤ γ → ∀ {t : ℝ}, 0 ≤ t →
      (b : ℝ) - β ≤ t^4 → ∀ (k : Wave) (U : Finset X) (u v : X),
      ‖kernel L b k U u v‖ ≤ C ∧
      ‖kernel L b k U u v - kernel L β k U u v‖ ≤ C * t^3 := by
  obtain ⟨K,hK,h⟩ := local_estimate hL hg (D := 2*3^6) (by norm_num) 2
  refine ⟨2*K^2+K, by positivity, ?_⟩
  intro β b hβ hb t ht hδ k U u v
  have h1 := block_limit (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hb) hg) k U u v
  have h2 := block_limit (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hβ.trans hb)) hg) k U u v
  suffices ∀ F, ‖block L b k U u v F‖ ≤ 2*K^2+K ∧
      ‖block L b k U u v F - block L β k U u v F‖ ≤ (2*K^2+K)*t^3 from
    ⟨le_of_tendsto' h1.norm fun F => (this F).1,
      le_of_tendsto' (h1.sub h2).norm fun F => (this F).2⟩
  intro F
  let a := fun z => F16.latticePhase k (-z)
  let d := F16.latticePhase k
  have ha z : ‖a z‖ = 1 := by simp [a,F16.latticePhase]
  have hd z : ‖d z‖ = 1 := by simp [d,F16.latticePhase]
  have hx := wave_local U u v (fun A _ => waveSum F a A) (wave_meas U F a u)
    (fun _ _ _ hA _ hn => (wave_bound ha hA).trans (le_self_pow₀ hn (by decide)))
  have hy := wave_local U u v (fun _ B => waveSum F d B) (wave_meas U F d v)
    (fun _ _ _ _ hB hn => (wave_bound hd hB).trans (le_self_pow₀ hn (by decide)))
  have hz := wave_local U u v (jointWave F a d v)
    (Measurable.ite ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem v)).compl
      ((wave_meas U F a u).mul (wave_meas U F d v)) measurable_const)
    (by
      intro A B S hA hB _
      unfold jointWave
      split
      · rw [norm_mul, sq]
        exact mul_le_mul (wave_bound ha hA) (wave_bound hd hB) (norm_nonneg _) (by positivity)
      simp)
  obtain ⟨nx, dx⟩ := (h hβ hb ht hδ zero_le_one hx).2.2
  obtain ⟨ny, dy⟩ := (h hβ hb ht hδ zero_le_one hy).2.2
  obtain ⟨nz, dz⟩ := (h hβ hb ht hδ zero_le_one hz).2.2
  have ny' := (h (le_refl β) (hβ.trans hb) ht
    ((sub_self (β : ℝ)).le.trans (by positivity)) zero_le_one hy).2.2.1
  simp only [mul_one] at nx ny nz dx dy dz ny'
  rw [block_eq, block_eq]
  refine ⟨(norm_sub_le _ _).trans ?_, prod_diff nx ny' dx dy dz⟩
  rw [norm_mul]
  exact (add_le_add (mul_le_mul nx ny (norm_nonneg _) hK) nz).trans (by nlinarith)

theorem merge_le (hL : 1 ≤ L) (A : Finset X) (B : Set X) :
    mergeRate L A B ≤ A.card := by
  calc
    _ ≤ ∑' _ : (A : Set X), (1 : ℝ≥0∞) := by
      refine tsum_le_tsum fun a => ?_
      rw [← Auxiliary2965.rate_row L a hL]
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective (Auxiliary2965.rate L a)
    _ = _ := by simp

private theorem attach_finite (hL : 1 ≤ L) (A : Finset X) :
    ∃ S : Finset X, (∀ u ∉ S, attachWeight L A u = 0) ∧
      ∑ u ∈ S, attachWeight L A u ≤ (A.card : ℝ) := by
  let S := A.biUnion fun a => (box L).image (· + a)
  refine ⟨S, ?_, ?_⟩
  · intro u hu
    refine Finset.sum_eq_zero fun a ha => Bridge.interaction_eq_zero_of_notMem L _ ?_
    intro h
    exact hu (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨u-a,h,sub_add_cancel _ _⟩⟩)
  · unfold attachWeight
    rw [Finset.sum_comm]
    have hh (a : X) : ∑ u ∈ S, interaction L (u-a) ≤ 1 := by
      have h : ∑ u ∈ S, Auxiliary2965.rate L a u ≤ 1 :=
        (sum_le_tsum S).trans (Auxiliary2965.rate_row L a hL).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => Bridge.interaction_nonneg L (u-a))] at h
      exact ENNReal.ofReal_le_one.mp h
    simpa using (Finset.sum_le_sum (s := A) fun a _ => hh a)

private theorem contract {a d : X → ℝ} {S R : Finset X} {M : ℝ}
    (ha : ∀ x, 0 ≤ a x) (hd : ∀ x, 0 ≤ d x) {f : X → X → ℂ}
    (hf : ∀ u v, ‖f u v‖ ≤ M) :
    ‖∑ u ∈ S, ∑ v ∈ R, ((a u * d v : ℝ) : ℂ) * f u v‖ ≤
      (∑ u ∈ S, a u) * (∑ v ∈ R, d v) * M := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha _) (hd _))]
  exact mul_le_mul_of_nonneg_left (hf u v) (mul_nonneg (ha _) (hd _))

theorem end_estimate (hL : 1 ≤ L) (hg : (γ : ℝ≥0∞) < criticalIntensity L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β b : ℝ≥0}, β ≤ b → b ≤ γ → ∀ {t : ℝ}, 0 ≤ t →
      (b : ℝ) - β ≤ t^4 → ∀ (k : Wave) (A B U : Finset X),
      ‖phasedPathEndDeficit L b A B U k‖ ≤ C * A.card * B.card ∧
      ‖phasedPathEndDeficit L b A B U k - phasedPathEndDeficit L β A B U k‖ ≤
        C * t^3 * A.card * B.card := by
  obtain ⟨C,hC,h⟩ := kernel_estimate hL hg
  refine ⟨C,hC,?_⟩
  intro β b hβ hb t ht hδ k A B U
  obtain ⟨S,hs,hs'⟩ := attach_finite hL A
  obtain ⟨R,hr,hr'⟩ := attach_finite hL B
  have he (a : ℝ≥0) : phasedPathEndDeficit L a A B U k =
      ∑ u ∈ S, ∑ v ∈ R, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
        kernel L a k U u v := by
    unfold phasedPathEndDeficit
    rw [tsum_eq_sum (s := S) fun u hu => by simp [hs u hu]]
    exact Finset.sum_congr rfl fun u _ =>
      tsum_eq_sum fun v hv => by simp [hr v hv]
  have hbound {f : X → X → ℂ} {M : ℝ} (hm : 0 ≤ M) (hf : ∀ u v, ‖f u v‖ ≤ M) :
      ‖∑ u ∈ S, ∑ v ∈ R, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * f u v‖ ≤
        M * A.card * B.card := by
    refine (contract (attachWeight_nonneg L A) (attachWeight_nonneg L B) hf).trans ?_
    rw [mul_comm _ M, mul_assoc M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs' hr'
      (Finset.sum_nonneg fun u _ => attachWeight_nonneg L B u) (by positivity)) hm
  rw [he, he]
  refine ⟨hbound hC (fun u v => (h hβ hb ht hδ k U u v).1), ?_⟩
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact hbound (by positivity) fun u v => (h hβ hb ht hδ k U u v).2

end Auxiliary547
end Z6
