module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Free-box exhaustion and rerooting for marked cycle sums -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary1102
abbrev Site := Fin 6 → ℤ

/-- Exact tuple events, including the distinctness requirement, are measurable. -/
@[expose] def tupleEvent {r : ℕ} (A : Fin r → Finset Site) : Set (Bond → Bool) :=
  {ω | (∀ j, (A j : Set Site) ∈ clusters ω) ∧
    Function.Injective (fun j => (A j : Set Site))}

theorem measurableSet_tupleEvent {r : ℕ} (A : Fin r → Finset Site) :
    MeasurableSet (tupleEvent A) := by
  have h (Q : Finset Site) :
      MeasurableSet {ω : Bond → Bool | (Q : Set Site) ∈ clusters ω} := by
    have he : {ω : Bond → Bool | (Q : Set Site) ∈ clusters ω} =
        ⋃ x : Site, {ω | cluster ω x = (Q : Set Site)} := by
      ext ω
      simp [clusters]
    rw [he]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  by_cases hA : Function.Injective (fun j => (A j : Set Site))
  · have he : tupleEvent A = ⋂ j : Fin r, {ω | (A j : Set Site) ∈ clusters ω} := by
      ext ω
      simp [tupleEvent, hA]
    rw [he]
    exact MeasurableSet.iInter fun j => h (A j)
  · simp [tupleEvent, hA]

@[expose] noncomputable def tupleSum {r : ℕ} (g : (Fin r → Finset Site) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' A, (tupleEvent A).indicator (fun _ => g A) ω

theorem measurable_tupleSum {r : ℕ} (g : (Fin r → Finset Site) → ℝ≥0∞) :
    Measurable (tupleSum g) :=
  Measurable.tsum fun A => measurable_const.indicator (measurableSet_tupleEvent A)

private noncomputable def extentTuple_equiv {r : ℕ} [NeZero r] (ω : Bond → Bool)
    (hω : ∀ x, (cluster ω x).Finite) (K : Set Site) :
    {A : Fin r → Finset Site // ω ∈ tupleEvent A ∧ (A 0 : Set Site) = K} ≃
      cycleTuples r ω K where
  toFun A := ⟨fun j => (A.val j : Set Site), A.property.1.1, A.property.1.2, A.property.2⟩
  invFun A := by
    have hfin (j : Fin r) : (A.val j).Finite := by
      obtain ⟨x, hx⟩ := A.property.1 j
      rw [← hx]
      exact hω x
    exact ⟨fun j => (hfin j).toFinset,
      by simpa only [tupleEvent, Set.mem_ofPred_eq, Set.Finite.coe_toFinset] using
        And.intro ⟨A.property.1, A.property.2.1⟩ A.property.2.2⟩
  left_inv A := by ext j x; simp
  right_inv A := by ext j x; simp

theorem cycleSum_eq_tuples {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (r : ℕ) [NeZero r] (a : Fin r → ℕ) :
    cycleSum L β r a =
      ∫⁻ ω, tupleSum (fun A => if (0 : Site) ∈ A 0 then
        cycleWeight L (fun j => (A j : Set Site)) * (∏ j, (A j).card ^ a j : ℝ≥0∞) /
          (A 0).card else 0) ω ∂percolationMeasure L β := by
  classical
  unfold cycleSum rootBracket
  apply lintegral_congr_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
  let K := cluster ω 0
  let body (A : Fin r → Finset Site) : ℝ≥0∞ :=
    cycleWeight L (fun j => (A j : Set Site)) * ∏ j, ((A j).card : ℝ≥0∞) ^ a j
  change (∑' A : cycleTuples r ω K, _) / (K.encard : ℝ≥0∞) = _
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← (extentTuple_equiv ω hω K).tsum_eq]
  let S : Set (Fin r → Finset Site) :=
    {A | ω ∈ tupleEvent A ∧ (A 0 : Set Site) = K}
  simp only [extentTuple_equiv, Equiv.coe_fn_mk, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ← div_eq_mul_inv]
  change (∑' A : S, body A / (K.encard : ℝ≥0∞)) = _
  rw [tsum_subtype S (fun A => body A / (K.encard : ℝ≥0∞))]
  unfold tupleSum
  apply tsum_congr
  intro A
  by_cases ht : ω ∈ tupleEvent A
  · have hroot : (A 0 : Set Site) = K ↔ (0 : Site) ∈ A 0 := by
      constructor
      · intro h
        exact Finset.mem_coe.mp (h.symm ▸ mem_cluster_self ω 0)
      · intro hx
        obtain ⟨x, hx'⟩ := ht.1 0
        exact hx'.symm.trans (cluster_eq_of_mem (hx'.symm ▸ Finset.mem_coe.mpr hx)).symm
    rw [Set.indicator_of_mem ht]
    by_cases h0 : (0 : Site) ∈ A 0
    · have he : (A 0 : Set Site) = K := hroot.mpr h0
      have hcard : (K.encard : ℝ≥0∞) = (A 0).card := by rw [← he]; simp
      simp [S, ht, he, h0, hcard, body]
    · simp [S, ht, mt hroot.mp h0, h0]
  · simp [S, ht]

@[expose] def translateTuple {r : ℕ} (z : Site) :
    (Fin r → Finset Site) ≃ (Fin r → Finset Site) :=
  Equiv.arrowCongr (Equiv.refl _) ((Equiv.addRight z).finsetCongr)

theorem translateTuple_coe {r : ℕ} (z : Site) (A : Fin r → Finset Site) (j : Fin r) :
    (translateTuple z A j : Set Site) = (· + z) '' (A j : Set Site) := by
  exact Finset.coe_map _ _

theorem translateTuple_mem {r : ℕ} (z x : Site) (A : Fin r → Finset Site) (j : Fin r) :
    x + z ∈ translateTuple z A j ↔ x ∈ A j := by
  rw [← Finset.mem_coe, translateTuple_coe]
  simp

private theorem tupleEvent_translate {r : ℕ} (A : Fin r → Finset Site) (z : Site)
    (ω : Bond → Bool) : shiftConfig z ω ∈ tupleEvent (translateTuple z A) ↔ ω ∈ tupleEvent A := by
  have h₁ (j : Fin r) : (translateTuple z A j : Set Site) ∈ clusters (shiftConfig z ω) ↔
      (A j : Set Site) ∈ clusters ω := by
    rw [translateTuple_coe]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x - z, ?_⟩
      have he := cluster_shiftConfig z ω (x - z)
      rw [sub_add_cancel] at he
      exact (Equiv.addRight z).injective.image_injective (he.symm.trans hx)
    · rintro ⟨x, hx⟩
      exact ⟨x + z, (cluster_shiftConfig z ω x).trans (congrArg (Set.image (· + z)) hx)⟩
  have h₂ : Function.Injective (fun j => (translateTuple z A j : Set Site)) ↔
      Function.Injective (fun j => (A j : Set Site)) := by
    simp only [translateTuple_coe]
    constructor
    · intro h x y hxy
      exact h (congrArg (Set.image (· + z)) hxy)
    · intro h x y hxy
      exact h ((Equiv.addRight z).injective.image_injective hxy)
  simp only [tupleEvent, Set.mem_ofPred_eq, h₁, h₂]

theorem tupleSum_translate {r : ℕ} (z : Site) (ω : Bond → Bool)
    (f g : (Fin r → Finset Site) → ℝ≥0∞)
    (hg : ∀ A, f (translateTuple z A) = g A) :
    tupleSum f (shiftConfig z ω) = tupleSum g ω := by
  classical
  unfold tupleSum
  rw [← (translateTuple z).tsum_eq]
  apply tsum_congr
  intro A
  simp only [Set.indicator_apply, tupleEvent_translate, hg]

/-- Mass transport replaces the reciprocal root volume by a sum of scores rooted at a site. -/
theorem reroot_tupleSum (L : ℕ) (β : ℝ≥0) {r : ℕ} [NeZero r]
    (b : Site → (Fin r → Finset Site) → ℝ≥0∞)
    (hb : ∀ x A, x ∉ A 0 → b x A = 0)
    (hz : ∀ z x A, b (x + z) (translateTuple z A) = b x A) :
    (∫⁻ ω, tupleSum (fun A => if (0 : Site) ∈ A 0 then (∑ x ∈ A 0, b x A) / (A 0).card
        else 0) ω ∂percolationMeasure L β) =
      ∫⁻ ω, tupleSum (b 0) ω ∂percolationMeasure L β := by
  classical
  let f (x y : Site) (A : Fin r → Finset Site) : ℝ≥0∞ :=
    if x ∈ A 0 then b y A / (A 0).card else 0
  let t (x y : Site) (ω : Bond → Bool) : ℝ≥0∞ := tupleSum (f x y) ω
  have he (x y z : Site) (ω : Bond → Bool) : t (x + z) (y + z) (shiftConfig z ω) = t x y ω := by
    apply tupleSum_translate
    intro A
    have hc : (translateTuple z A 0).card = (A 0).card := by
      simp [translateTuple, Equiv.arrowCongr_apply]
    simp only [f, translateTuple_mem, hz, hc]
  have hmove : (∫⁻ ω, ∑' y, t 0 y ω ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, t x 0 ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun y => (measurable_tupleSum (f 0 y)).aemeasurable),
      lintegral_tsum (fun x => (measurable_tupleSum (f x 0)).aemeasurable),
      ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun x => ?_
    change (∫⁻ ω, t 0 (-x) ω ∂percolationMeasure L β) =
      ∫⁻ ω, t x 0 ω ∂percolationMeasure L β
    rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp
      (measurable_tupleSum (f 0 (-x)))]
    exact lintegral_congr fun ω => by simpa using he x 0 (-x) ω
  have hrestrict (A : Fin r → Finset Site) (g : Site → ℝ≥0∞)
      (hg : ∀ x, x ∉ A 0 → g x = 0) : (∑' x, g x) = ∑ x ∈ A 0, g x := by
    rw [sum_eq_tsum_indicator]
    exact tsum_congr fun x => by by_cases hx : x ∈ A 0 <;> simp [hx, hg]
  have hf₀ (ω : Bond → Bool) : (∑' y, t 0 y ω) =
      tupleSum (fun A => if (0 : Site) ∈ A 0 then (∑ x ∈ A 0, b x A) / (A 0).card
        else 0) ω := by
    unfold t tupleSum
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [Set.indicator_of_mem hA, f]
      split_ifs with h
      · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right,
          hrestrict A _ (fun x hx => hb x A hx)]
      · simp
    · simp [hA]
  have hf₁ (ω : Bond → Bool) : (∑' x, t x 0 ω) = tupleSum (b 0) ω := by
    unfold t tupleSum
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [Set.indicator_of_mem hA, f]
      rw [hrestrict A _ (fun x hx => ite_eq_right hx)]
      by_cases h0 : (0 : Site) ∈ A 0
      · have hc : (A 0).card ≠ 0 := (Finset.card_pos.mpr ⟨0, h0⟩).ne'
        calc
          _ = ∑ _x ∈ A 0, b 0 A / (A 0).card :=
            Finset.sum_congr rfl fun x hx => ite_eq_left hx
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
              ENNReal.div_mul_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _)]
      · simp [hb 0 A h0]
    · simp [hA]
  simpa only [hf₀, hf₁] using hmove

abbrev sites (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

theorem mem_sites (n : ℕ) (x : Site) :
    x ∈ sites n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  rw [sites, Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

theorem sites_mono {a b : ℕ} (h : a ≤ b) : sites a ⊆ sites b := by
  intro x hx
  exact (mem_sites b x).2 fun i => ((mem_sites a x).1 hx i).trans (by exact_mod_cast h)

private theorem sites_card (n : ℕ) : (sites n).card = (2 * n + 1) ^ 6 := by
  rw [sites, Pi.Icc_eq, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_fin]
  congr 1
  omega

@[expose] noncomputable def boxConfig (n : ℕ) (ω : Bond → Bool) (e : Bond) : Bool :=
  if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private theorem boxConfig_le (n : ℕ) (ω : Bond → Bool) : boxConfig n ω ≤ ω := by
  intro e
  unfold boxConfig
  split_ifs <;> simp

private def badExploration (L r k : ℕ) : Set (Bond → Bool) :=
  ⋃ x ∈ sites ((k + L + 1) * r),
    {ω | ∃ y ∈ cluster ω x, ∃ i, (k : ℤ) < |y i - x i|}

private theorem measurable_badExploration (L r k : ℕ) :
    MeasurableSet (badExploration L r k) := by
  refine MeasurableSet.biUnion (Finset.finite_toSet _).countable fun x _ => ?_
  have he : {ω : Bond → Bool | ∃ y ∈ cluster ω x, ∃ i, (k : ℤ) < |y i - x i|} =
      ⋃ y : {y : Site // ∃ i, (k : ℤ) < |y i - x i|}, {ω | y.val ∈ cluster ω x} := by
    ext ω
    simp
    tauto
  rw [he]
  exact MeasurableSet.iUnion fun y => Auxiliary2965.measurable_mem x y

private theorem badExploration_le (L r k : ℕ) (β : ℝ≥0) (c C : ℝ)
    (h : percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (k : ℝ) ≤ ‖y‖} ≤
      ENNReal.ofReal (C * Real.exp (-(c * k)))) :
    percolationMeasure L β (badExploration L r k) ≤
      (sites ((k + L + 1) * r)).card * ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  let E (x : Site) := {ω | ∃ y ∈ cluster ω x, ∃ i, (k : ℤ) < |y i - x i|}
  have hE (x : Site) : E x = shiftConfig (-x) ⁻¹' E 0 := by
    ext ω
    have hc : cluster (shiftConfig (-x) ω) 0 = (· + -x) '' cluster ω x := by
      simpa using cluster_shiftConfig (-x) ω x
    simp only [E, mem_preimage, mem_ofPred_eq, hc, exists_mem_image,
      Pi.zero_apply, sub_zero, ← sub_eq_add_neg, Pi.sub_apply]
  have hm : MeasurableSet (E 0) := by
    have he : E 0 = ⋃ y : {y : Site // ∃ i, (k : ℤ) < |y i|}, {ω | y.val ∈ cluster ω 0} := by
      ext ω
      simp [E]
      tauto
    rw [he]
    exact MeasurableSet.iUnion fun y => Auxiliary2965.measurable_mem 0 y
  have hsub : E 0 ⊆ {ω | ∃ y ∈ cluster ω 0, (k : ℝ) ≤ ‖y‖} := by
    rintro ω ⟨y, hy, i, hi⟩
    refine ⟨y, hy, ?_⟩
    have hki : (k : ℝ) ≤ ‖y i‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast (by simpa using hi.le : (k : ℤ) ≤ |y i|)
    exact hki.trans (norm_le_pi_norm y i)
  change percolationMeasure L β (⋃ x ∈ sites ((k + L + 1) * r), E x) ≤ _
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hpoint (x : Site) : percolationMeasure L β (E x) ≤
      ENNReal.ofReal (C * Real.exp (-(c * k))) := by
    rw [hE, (measurePreserving_shiftConfig L β (-x)).measure_preimage hm.nullMeasurableSet]
    exact (measure_mono hsub).trans h
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem goodExploration {L r k : ℕ} {ω : Bond → Bool}
    (h : ω ∉ badExploration L r k) :
    ∀ x ∈ sites ((k + L + 1) * r), ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (k : ℤ) := by
  intro x hx y hy i
  apply le_of_not_gt
  intro hi
  exact h (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hx, ⟨y, hy, i, hi⟩⟩⟩)

@[expose] def connectedTuple {r : ℕ} [NeZero r] (L : ℕ) (A : Fin r → Finset Site) : Prop :=
  (0 : Site) ∈ A 0 ∧ ∀ j ≠ 0, ∃ i < j, ∃ x ∈ A i, ∃ y ∈ A j, ∀ k, |y k - x k| ≤ (L : ℤ)

theorem cluster_eq_of_mem_tuple {r : ℕ} {A : Fin r → Finset Site} {ω : Bond → Bool}
    (h : ω ∈ tupleEvent A) {j : Fin r} {x : Site} (hx : x ∈ A j) :
    cluster ω x = (A j : Set Site) := by
  obtain ⟨y, hy⟩ := h.1 j
  exact (cluster_eq_of_mem (show x ∈ cluster ω y by rw [hy]; exact hx)).trans hy

private theorem goodExploration_bounds {L r k : ℕ} [NeZero r] {ω η : Bond → Bool}
    (hη : η ≤ ω) (hgood : ω ∉ badExploration L r k)
    {A : Fin r → Finset Site} (hA : η ∈ tupleEvent A) (hcon : connectedTuple L A) :
    ∀ j, A j ⊆ sites ((k + L + 1) * (j.val + 1)) := by
  suffices hn : ∀ (j : ℕ) (hj : j < r), A ⟨j, hj⟩ ⊆ sites ((k + L + 1) * (j + 1)) from
    fun j => hn j.val j.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj y hy
    let l : Fin r := ⟨j, hj⟩
    change y ∈ sites ((k + L + 1) * (j + 1))
    have hw : ∃ z ∈ A l, ∀ i, |z i| ≤ ((k + L + 1) * j + L : ℕ) := by
      by_cases h0 : l = 0
      · exact ⟨0, h0 ▸ hcon.1, fun i => by simp; positivity⟩
      · obtain ⟨i, hi, a, ha, z, hz, hrange⟩ := hcon.2 l h0
        have ha' := sites_mono (Nat.mul_le_mul_left (k + L + 1) (show i.val + 1 ≤ j from hi))
          (ih i.val hi i.isLt ha)
        refine ⟨z, hz, fun b => ?_⟩
        have ha'' := (mem_sites _ a).1 ha' b
        calc
          |z b| = |(z b - a b) + a b| := by rw [sub_add_cancel]
          _ ≤ |z b - a b| + |a b| := abs_add_le _ _
          _ ≤ _ := by push_cast at *; linarith [hrange b]
    obtain ⟨z, hz, hzr⟩ := hw
    have hzbox : z ∈ sites ((k + L + 1) * r) := by
      refine (mem_sites _ z).2 fun i => (hzr i).trans ?_
      exact_mod_cast (calc
        (k + L + 1) * j + L ≤ (k + L + 1) * (j + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hj)
    have hmem := cluster_mono hη z ((cluster_eq_of_mem_tuple hA hz).symm ▸ Finset.mem_coe.mpr hy)
    refine (mem_sites _ y).2 fun i => ?_
    calc
      |y i| = |(y i - z i) + z i| := by rw [sub_add_cancel]
      _ ≤ |y i - z i| + |z i| := abs_add_le _ _
      _ ≤ _ := by
        have ha := goodExploration hgood z hzbox y hmem i
        have hb := hzr i
        push_cast at hb ⊢
        ring_nf at *
        linarith

private theorem tupleSum_bound {L r k d : ℕ} [NeZero r] {ω η : Bond → Bool}
    (hη : η ≤ ω) (hgood : ω ∉ badExploration L r k)
    (g : (Fin r → Finset Site) → ℝ≥0∞)
    (hcon : ∀ A, g A ≠ 0 → connectedTuple L A)
    (hdom : ∀ A (M : ℕ), (∀ j, (A j).card ≤ M) → g A ≤ (M : ℝ≥0∞) ^ d) :
    tupleSum g η ≤ ((sites ((k + L + 1) * r)).card : ℝ≥0∞) ^ (r + d) := by
  classical
  let B := sites ((k + L + 1) * r)
  let S : Set (Fin r → Finset Site) := {A | η ∈ tupleEvent A ∧ g A ≠ 0}
  have hB (A : S) (j : Fin r) : A.val j ⊆ B :=
    (goodExploration_bounds hη hgood A.property.1 (hcon A.val A.property.2) j).trans
      (sites_mono (Nat.mul_le_mul_left _ j.isLt))
  have hn (A : S) (j : Fin r) : ∃ x : Site, x ∈ A.val j := by
    obtain ⟨x, hx⟩ := A.property.1.1 j
    exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self η x)⟩
  let f (A : S) (j : Fin r) : B := ⟨(hn A j).choose, hB A j (hn A j).choose_spec⟩
  have hf : Function.Injective f := by
    intro A A' h
    apply Subtype.ext
    funext j
    have hval : (hn A j).choose = (hn A' j).choose := congrArg (fun f => (f j : Site)) h
    have h₁ := cluster_eq_of_mem_tuple A.property.1 (hn A j).choose_spec
    have h₂ := cluster_eq_of_mem_tuple A'.property.1 (hn A' j).choose_spec
    rw [hval] at h₁
    exact Finset.coe_injective (h₁.symm.trans h₂)
  let _ := Fintype.ofInjective f hf
  have hc : Fintype.card S ≤ B.card ^ r := by
    simpa using Fintype.card_le_of_injective f hf
  have he : tupleSum g η = ∑' (A : S), g A := by
    unfold tupleSum
    rw [tsum_subtype S g]
    refine tsum_congr fun A => ?_
    by_cases hA : η ∈ tupleEvent A <;> by_cases hm : g A = 0 <;> simp [S, hA, hm]
  rw [he, tsum_fintype, pow_add]
  calc
    _ ≤ ∑ _A : S, (B.card : ℝ≥0∞) ^ d :=
      Finset.sum_le_sum fun A _ => hdom A B.card (fun j => Finset.card_le_card (hB A j))
    _ = (Fintype.card S : ℝ≥0∞) * (B.card : ℝ≥0∞) ^ d := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      change (Fintype.card S : ℝ≥0∞) * (B.card : ℝ≥0∞) ^ d ≤
        (B.card : ℝ≥0∞) ^ r * (B.card : ℝ≥0∞) ^ d
      gcongr
      exact_mod_cast hc

@[expose] noncomputable def boxScore {r : ℕ} (n : ℕ)
    (g : (Fin r → Finset Site) → ℝ≥0∞) (A : Fin r → Finset Site) : ℝ≥0∞ :=
  if ∀ j, A j ⊆ sites n then g A else 0

private theorem boxScore_le {r : ℕ} (n : ℕ) (g : (Fin r → Finset Site) → ℝ≥0∞)
    (ω : Bond → Bool) :
    tupleSum (boxScore n g) ω ≤ tupleSum g ω := by
  apply tsum_le_tsum
  intro A
  by_cases h : ω ∈ tupleEvent A
  · simp only [Set.indicator_of_mem h, boxScore]
    split_ifs <;> simp
  · simp [h]

private theorem tupleSum_box_eq {L r k n : ℕ} [NeZero r] {ω : Bond → Bool}
    (hgood : ω ∉ badExploration L r k)
    (hmargin : (k + L + 1) * r + k + L ≤ n)
    (htrunc : ∀ (n k : ℕ) (x : Site) (ω : Bond → Bool),
      (∀ i, |x i| + k + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (k : ℤ)) →
      cluster (boxConfig n ω) x = cluster ω x)
    (g : (Fin r → Finset Site) → ℝ≥0∞)
    (hcon : ∀ A, g A ≠ 0 → connectedTuple L A) :
    tupleSum (boxScore n g) (boxConfig n ω) = tupleSum g ω := by
  classical
  let η := boxConfig n ω
  have hcut (A : Fin r → Finset Site) (gA : g A ≠ 0) :
      η ∈ tupleEvent A ↔ ω ∈ tupleEvent A := by
    have hcl (ε : Bond → Bool) (hε : ε ≤ ω)
        (hA : ε ∈ tupleEvent A) (j : Fin r) :
        ∃ x, cluster ε x = (A j : Set Site) ∧ cluster η x = cluster ω x := by
      obtain ⟨x, hx⟩ := hA.1 j
      have hxA : x ∈ A j := Finset.mem_coe.mp (hx ▸ mem_cluster_self ε x)
      have hxB := sites_mono (Nat.mul_le_mul_left (k + L + 1) j.isLt)
        (goodExploration_bounds hε hgood hA (hcon A gA) j hxA)
      refine ⟨x, hx, htrunc n k x ω (fun i => ?_) (goodExploration hgood x hxB)⟩
      have hi := (mem_sites _ x).mp hxB i
      have hn : (((k + L + 1) * r + k + L : ℕ) : ℤ) ≤ n := by exact_mod_cast hmargin
      push_cast at hi hn
      linarith
    constructor
    · intro hA
      exact ⟨fun j => by obtain ⟨x, hx, hx'⟩ := hcl η (boxConfig_le n ω) hA j
                         exact ⟨x, hx'.symm.trans hx⟩, hA.2⟩
    · intro hA
      exact ⟨fun j => by obtain ⟨x, hx, hx'⟩ := hcl ω le_rfl hA j
                         exact ⟨x, hx'.trans hx⟩, hA.2⟩
  unfold tupleSum
  refine tsum_congr fun A => ?_
  by_cases hA : g A = 0
  · simp [hA, boxScore]
  · rw [Set.indicator_apply, Set.indicator_apply, hcut A hA]
    by_cases hω : ω ∈ tupleEvent A
    · have hsub : ∀ j, A j ⊆ sites n := fun j =>
        (goodExploration_bounds le_rfl hgood hω (hcon A hA) j).trans
          (sites_mono ((Nat.mul_le_mul_left (k + L + 1) j.isLt).trans (by omega)))
      simp [hω, boxScore, hsub]
    · simp [hω]

private noncomputable def explorationCap (L r d k : ℕ) : ℝ≥0∞ :=
  ((sites ((k + L + 1) * r)).card : ℝ≥0∞) ^ (r + d)

private noncomputable def explorationTail (L r d m : ℕ) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' k, (badExploration L r (k + m)).indicator
    (fun _ => explorationCap L r d (k + m + 1)) ω

private theorem measurable_explorationTail (L r d m : ℕ) :
    Measurable (explorationTail L r d m) :=
  Measurable.tsum fun k => measurable_const.indicator (measurable_badExploration L r (k + m))

private theorem explorationCap_ge_one (L r d k : ℕ) : 1 ≤ explorationCap L r d k := by
  have h : 1 ≤ (sites ((k + L + 1) * r)).card := by rw [sites_card]; exact Nat.one_le_pow _ _ (by omega)
  exact one_le_pow₀ (by exact_mod_cast h)

private theorem tupleSum_le_explorationTail {L r d m : ℕ} [NeZero r] {ω η : Bond → Bool}
    (hη : η ≤ ω) (hbad : ω ∈ badExploration L r m)
    (g : (Fin r → Finset Site) → ℝ≥0∞)
    (hcon : ∀ A, g A ≠ 0 → connectedTuple L A)
    (hdom : ∀ A (M : ℕ), (∀ j, (A j).card ≤ M) → g A ≤ (M : ℝ≥0∞) ^ d) :
    tupleSum g η ≤ explorationTail L r d m ω := by
  classical
  by_cases h : ∃ k : ℕ, ω ∉ badExploration L r (k + m)
  · have hpos : Nat.find h ≠ 0 := by
      intro hn
      have hgood := Nat.find_spec h
      rw [hn, zero_add] at hgood
      exact hgood hbad
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hAt : ω ∈ badExploration L r (k + m) :=
      not_not.mp (Nat.find_min h (by omega : k < Nat.find h))
    have hgood := Nat.find_spec h
    rw [hk, Nat.succ_add] at hgood
    exact (tupleSum_bound hη hgood g hcon hdom).trans
      (by
        unfold explorationTail
        have ht := le_tsum (fun k => (badExploration L r (k + m)).indicator
          (fun _ => explorationCap L r d (k + m + 1)) ω) k
        rwa [indicator_of_mem hAt] at ht)
  · push Not at h
    unfold explorationTail
    simp_rw [indicator_of_mem (h _)]
    have htop : (∑' _k : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    have hb : (∑' _k : ℕ, (1 : ℝ≥0∞)) ≤
        ∑' k : ℕ, explorationCap L r d (k + m + 1) :=
      tsum_le_tsum fun k => explorationCap_ge_one L r d _
    rw [htop] at hb
    exact le_top.trans hb

private theorem sites_card_pow_le (L r k : ℕ) :
    (sites ((k + L + 1) * r)).card ≤ (2 * (L + 1) * r + 1) ^ 6 * (k + 1) ^ 6 := by
  rw [sites_card, ← mul_pow]
  have h₁ : k + L + 1 ≤ (L + 1) * (k + 1) := by nlinarith
  have h₂ := Nat.mul_le_mul_right (2 * r) h₁
  apply Nat.pow_le_pow_left
  nlinarith

private theorem explorationTail_integral_bound (L r d : ℕ) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (β₂ : ℝ≥0)
    (hprob : ∀ β : ℝ≥0, β ≤ β₂ → ∀ k : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (k : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * k)))) :
    ∃ q : ℕ → ℝ≥0∞, (∑' k, q k) ≠ ⊤ ∧ ∀ (β : ℝ≥0), β ≤ β₂ → ∀ m : ℕ,
      (∫⁻ ω, explorationTail L r d m ω ∂percolationMeasure L β) ≤
        ∑' k, q (k + m) := by
  let B := (2 * (L + 1) * r + 1) ^ 6
  let D := r + d + 1
  let q (k : ℕ) := ENNReal.ofReal ((B : ℝ) ^ D * C *
    ((k : ℝ) + 2) ^ (6 * D) * Real.exp (-(c * k)))
  have hq : (∑' k, q k) ≠ ⊤ := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ =>
      (n : ℝ) ^ (6 * D) * Real.exp (-(c * n))) 2).2
      (by simpa only [neg_mul] using Real.summable_pow_mul_exp_neg_nat_mul (6 * D) hc)
    have hs' : Summable (fun k : ℕ => (B : ℝ) ^ D * C *
        ((k : ℝ) + 2) ^ (6 * D) * Real.exp (-(c * k))) := by
      convert hs.mul_left ((B : ℝ) ^ D * C * Real.exp (c * 2)) using 1
      ext k
      push_cast
      rw [show -(c * (k + 2)) = -(c * k) + -(c * 2) by ring, Real.exp_add]
      calc
        _ = ((B : ℝ) ^ D * C * (((k : ℝ) + 2) ^ (6 * D)) * Real.exp (-(c * k))) *
            (Real.exp (c * 2) * Real.exp (-(c * 2))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = _ := by ring
    unfold q
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs']
    exact ENNReal.ofReal_ne_top
  refine ⟨q, hq, fun β hβ m => ?_⟩
  unfold explorationTail
  rw [lintegral_tsum fun k => (measurable_const.indicator (measurable_badExploration L r (k + m))).aemeasurable]
  apply tsum_le_tsum
  intro k
  set n := k + m
  change (∫⁻ ω, (badExploration L r n).indicator
    (fun _ => explorationCap L r d (n + 1)) ω ∂percolationMeasure L β) ≤ q n
  rw [lintegral_indicator_const (measurable_badExploration L r n)]
  have hcard (j : ℕ) : (sites ((j + L + 1) * r)).card ≤ B * (j + 1) ^ 6 :=
    sites_card_pow_le L r j
  have hB (j : ℕ) (hj : j ≤ n + 1) :
      ((sites ((j + L + 1) * r)).card : ℝ≥0∞) ≤ (B : ℝ≥0∞) * (n + 2) ^ 6 := by
    exact_mod_cast (hcard j).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) _))
  calc
    _ ≤ explorationCap L r d (n + 1) *
        ((sites ((n + L + 1) * r)).card * ENNReal.ofReal (C * Real.exp (-(c * n)))) :=
      mul_le_mul_right (badExploration_le L r n β c C (hprob β hβ n)) _
    _ ≤ ((B : ℝ≥0∞) * (n + 2) ^ 6) ^ (r + d) *
        (((B : ℝ≥0∞) * (n + 2) ^ 6) * ENNReal.ofReal (C * Real.exp (-(c * n)))) :=
      by dsimp only [explorationCap]; gcongr <;> exact hB _ (by omega)
    _ = q n := by
      rw [← mul_assoc, ← pow_succ, mul_pow, ← pow_mul]
      dsimp only [q]
      rw [show (B : ℝ) ^ D * C * ((n : ℝ) + 2) ^ (6 * D) * Real.exp (-(c * n)) =
        (B : ℝ) ^ D * ((n : ℝ) + 2) ^ (6 * D) * (C * Real.exp (-(c * n))) by ring]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (B : ℝ) ^ D * ((n : ℝ) + 2) ^ (6 * D)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (B : ℝ) ^ D)]
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg B), ENNReal.ofReal_pow
        (show 0 ≤ (n : ℝ) + 2 by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num), ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_ofNat]

/-- Exhaustion of a polynomially bounded connected tuple score in free boxes. -/
theorem box_exhaustion {L r d : ℕ} [NeZero r] (β₂ : ℝ≥0)
    (htrunc : ∀ (n k : ℕ) (x : Site) (ω : Bond → Bool),
      (∀ i, |x i| + k + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (k : ℤ)) →
      cluster (boxConfig n ω) x = cluster ω x)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hprob : ∀ β : ℝ≥0, β ≤ β₂ → ∀ k : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (k : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * k))))
    (g : (Fin r → Finset Site) → ℝ≥0∞)
    (hcon : ∀ A, g A ≠ 0 → connectedTuple L A)
    (hdom : ∀ A (M : ℕ), (∀ j, (A j).card ≤ M) → g A ≤ (M : ℝ≥0∞) ^ d) :
    (∀ (β : ℝ≥0), β ≤ β₂ → (∫⁻ ω, tupleSum g ω ∂percolationMeasure L β) < ⊤) ∧
      TendstoUniformlyOn
        (fun n b => (∫⁻ ω, tupleSum (boxScore n g) (boxConfig n ω) ∂percolationMeasure L b.toNNReal).toReal)
        (fun b => (∫⁻ ω, tupleSum g ω ∂percolationMeasure L b.toNNReal).toReal)
        atTop (Icc (0 : ℝ) (β₂ : ℝ)) := by
  obtain ⟨q, hq, hbound⟩ := explorationTail_integral_bound L r d hc hC β₂ hprob
  have hfin {β : ℝ≥0} (hβ : β ≤ β₂) (cfg : (Bond → Bool) → Bond → Bool)
      (hcfg : ∀ ω, cfg ω ≤ ω) :
      (∫⁻ ω, tupleSum g (cfg ω) ∂percolationMeasure L β) < ⊤ := by
    calc
      _ ≤ ∫⁻ ω, explorationCap L r d 0 + explorationTail L r d 0 ω
          ∂percolationMeasure L β := lintegral_mono fun ω => by
        by_cases hw : ω ∈ badExploration L r 0
        · exact (tupleSum_le_explorationTail (hcfg ω) hw g hcon hdom).trans le_add_self
        · exact (tupleSum_bound (hcfg ω) hw g hcon hdom).trans le_self_add
      _ = explorationCap L r d 0 + ∫⁻ ω, explorationTail L r d 0 ω ∂percolationMeasure L β := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        simp
      _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.pow_lt_top (ENNReal.natCast_lt_top _),
          (hbound β hβ 0).trans_lt (by simpa using hq.lt_top)⟩
  refine ⟨fun β hβ => hfin hβ id fun _ => le_rfl, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((ENNReal.tendsto_sum_nat_add q hq).eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  filter_upwards [eventually_ge_atTop ((k + L + 1) * r + k + L)] with n hn b hb
  have hβ : b.toNNReal ≤ β₂ := by exact_mod_cast (Real.coe_toNNReal b hb.1 ▸ hb.2)
  let μ := percolationMeasure L b.toNNReal
  let f ω := tupleSum g ω
  let f' ω := tupleSum (boxScore n g) (boxConfig n ω)
  let e ω := explorationTail L r d k ω
  have h₁ : ∀ ω, f ω ≤ f' ω + e ω := fun ω => by
    by_cases hw : ω ∈ badExploration L r k
    · exact (tupleSum_le_explorationTail le_rfl hw g hcon hdom).trans le_add_self
    · exact (tupleSum_box_eq hw hn htrunc g hcon).ge.trans le_self_add
  have h₂ : ∀ ω, f' ω ≤ f ω + e ω := fun ω => by
    by_cases hw : ω ∈ badExploration L r k
    · exact ((boxScore_le n g _).trans
        (tupleSum_le_explorationTail (boxConfig_le n ω) hw g hcon hdom)).trans le_add_self
    · exact (tupleSum_box_eq hw hn htrunc g hcon).le.trans le_self_add
  have he : (∫⁻ ω, e ω ∂μ) < ENNReal.ofReal ε :=
    (hbound _ hβ k).trans_lt (hk k le_rfl)
  have he' : (∫⁻ ω, e ω ∂μ).toReal < ε := by
    rw [← ENNReal.toReal_ofReal hε.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top he
  have hf : (∫⁻ ω, f ω ∂μ) ≠ ⊤ := (hfin hβ id fun _ => le_rfl).ne
  have hf' : (∫⁻ ω, f' ω ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin hβ (boxConfig n) (boxConfig_le n)).ne
      (lintegral_mono fun ω => boxScore_le n g _)
  have he₁ := lintegral_mono (μ := μ) h₁
  have he₂ := lintegral_mono (μ := μ) h₂
  rw [lintegral_add_right _ (measurable_explorationTail L r d k)] at he₁ he₂
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf', ne_top_of_lt he⟩) he₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, ne_top_of_lt he⟩) he₂
  rw [ENNReal.toReal_add hf' (ne_top_of_lt he)] at h₁'
  rw [ENNReal.toReal_add hf (ne_top_of_lt he)] at h₂'
  change dist ((∫⁻ ω, f ω ∂μ).toReal) ((∫⁻ ω, f' ω ∂μ).toReal) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Integrate the free-box derivatives before taking the limit, also at intensity zero. -/
theorem limit_derivative {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {b t : ℝ}
    (ht : 0 ≤ t) (htb : t < b)
    (hcont : ∀ n, ContinuousOn (G n) (Icc 0 b))
    (hd : ∀ n x, x ∈ Icc 0 b → HasDerivWithinAt (F n) (G n x) (Ici 0) x)
    (hF : ∀ x ∈ Icc 0 b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hG : TendstoUniformlyOn G g atTop (Icc 0 b)) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  have hg : ContinuousOn g (Icc 0 b) :=
    hG.continuousOn (Eventually.of_forall hcont).frequently
  have hInt {x : ℝ} (hx : x ∈ Icc 0 b) : IntervalIntegrable g volume 0 x :=
    (hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hvalue (x : ℝ) (hx : x ∈ Icc 0 b) : (∫ y in 0..x, g y) = f x - f 0 := by
    have hlim : Tendsto (fun n => ∫ y in 0..x, G n y) atTop (𝓝 (∫ y in 0..x, g y)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hx' : 0 < x + 1 := by linarith [hx.1]
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG (ε / (x + 1)) (div_pos hε hx')]
        with n hn
      have hGn : IntervalIntegrable (G n) volume 0 x := ((hcont n).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hGn (hInt hx)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y => G n y - g y) (C := ε / (x + 1)) (fun y hy => ?_)).trans_lt ?_
      · rw [uIoc_of_le hx.1] at hy
        rw [← dist_eq_norm, dist_comm]
        exact (hn y ⟨hy.1.le, hy.2.trans hx.2⟩).le
      · rw [sub_zero, abs_of_nonneg hx.1, div_mul_eq_mul_div, div_lt_iff₀ hx']
        nlinarith
    have hfin (n : ℕ) : (∫ y in 0..x, G n y) = F n x - F n 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
        (fun y hy => (hd n y ⟨hy.1, hy.2.trans hx.2⟩).continuousWithinAt.mono fun z hz => hz.1)
        (fun y hy => (hd n y ⟨hy.1.le, hy.2.le.trans hx.2⟩).mono fun z hz => hy.1.le.trans hz.le)
        (((hcont n).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    simp_rw [hfin] at hlim
    exact tendsto_nhds_unique hlim ((hF x hx).sub (hF 0 ⟨le_rfl, hx.1.trans hx.2⟩))
  let G₀ (x : ℝ) := g (max x 0)
  have hagree (x : ℝ) (hx : 0 ≤ x) : G₀ x = g x := congrArg g (max_eq_left hx)
  have hGc : ContinuousOn G₀ (Iio b) :=
    hg.comp (by fun_prop) (fun x hx => ⟨le_max_right _ _, max_le hx.le (ht.trans htb.le)⟩)
  have hint : IntervalIntegrable G₀ volume 0 t :=
    (hGc.mono (show Icc 0 t ⊆ Iio b from fun _ hx => hx.2.trans_lt htb)).intervalIntegrable_of_Icc ht
  have hdc := (intervalIntegral.integral_hasDerivAt_right hint
    (hGc.stronglyMeasurableAtFilter isOpen_Iio _ htb)
    (hGc.continuousAt (Iio_mem_nhds htb))).add_const (f 0)
  have he (x : ℝ) (hx : x ∈ Icc 0 b) : f x = (∫ y in 0..x, G₀ y) + f 0 := by
    rw [intervalIntegral.integral_congr (fun y hy => hagree y ((uIcc_of_le hx.1 ▸ hy).1)), hvalue x hx, sub_add_cancel]
  have hnear : f =ᶠ[𝓝[Ici 0] t] (fun x => (∫ y in 0..x, G₀ y) + f 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with x hx hx'
    exact he x ⟨hx, hx'.le⟩
  rw [hagree t ht] at hdc
  exact hdc.hasDerivWithinAt.congr_of_eventuallyEq hnear (he t ⟨ht, htb.le⟩)

@[expose] def rootedTarget (x : Site) {r : ℕ} [NeZero r]
    (j : Fin r) (B : Finset Site) : Finset Site :=
  if j = 0 then B ∩ {x} else B

@[expose] noncomputable def rootedProduct (L : ℕ) (x : Site) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) : ℝ≥0∞ :=
  ∏ j, mergeRate L (A j) (rootedTarget x (finRotate r j) (A (finRotate r j)))

theorem mergeRate_finsets (L : ℕ) (A B : Finset Site) :
    mergeRate L A B = ∑ x ∈ B, ENNReal.ofReal (attachWeight L A x) := by
  rw [Auxiliary49.mergeRate_finite_left]
  exact Finset.tsum_subtype B (fun x => ENNReal.ofReal (attachWeight L A x))

theorem rootedProduct_erase (L : ℕ) (x : Site) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) :
    rootedProduct L x A =
      (∏ j ∈ Finset.univ.erase ((finRotate r).symm 0), mergeRate L (A j) (A (finRotate r j))) *
        mergeRate L (A ((finRotate r).symm 0)) (A 0 ∩ {x} : Finset Site) := by
  classical
  let p := (finRotate r).symm 0
  unfold rootedProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hp : finRotate r j ≠ 0 := fun hj₀ =>
      (Finset.ne_of_mem_erase hj) ((finRotate r).eq_symm_apply.mpr hj₀)
    rw [rootedTarget, ite_eq_right hp]
  · simp [p, rootedTarget]

theorem rootedProduct_eq_zero (L : ℕ) (x : Site) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) (hx : x ∉ A 0) :
    rootedProduct L x A = 0 := by
  rw [rootedProduct_erase, mergeRate_finsets]
  have he : A 0 ∩ {x} = ∅ := by ext y; by_cases h : y = x <;> simp [h, hx]
  simp [he]

theorem sum_rootedProduct (L : ℕ) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) :
    ∑ x ∈ A 0, rootedProduct L x A = cycleWeight L (fun j => (A j : Set Site)) := by
  classical
  let p := (finRotate r).symm 0
  have he (x : Site) (hx : x ∈ A 0) : A 0 ∩ {x} = {x} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.2 hx)
  simp_rw [rootedProduct_erase]
  rw [← Finset.mul_sum, cycleWeight, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  congr 1
  rw [show finRotate r p = 0 by simp [p], mergeRate_finsets]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [he x hx, mergeRate_finsets, Finset.sum_singleton]

theorem rootedProduct_translate (L : ℕ) (x z : Site) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) :
    rootedProduct L (x + z) (translateTuple z A) = rootedProduct L x A := by
  classical
  unfold rootedProduct
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [translateTuple_coe]
  have h (k : Fin r) :
      (rootedTarget (x + z) k (translateTuple z A k) : Set Site) =
      (· + z) '' (rootedTarget x k (A k) : Set Site) := by
    unfold rootedTarget
    split_ifs
    · rw [Finset.coe_inter, Finset.coe_inter, Finset.coe_singleton, Finset.coe_singleton,
        translateTuple_coe, Set.image_inter (f := fun a : Site => a + z) (Equiv.addRight z).injective, Set.image_singleton]
    · rw [translateTuple_coe]
  rw [h, Auxiliary45.mergeRate_shift]

@[expose] noncomputable def cycleScore (L : ℕ) {r : ℕ} [NeZero r]
    (a : Fin r → ℕ) (A : Fin r → Finset Site) : ℝ≥0∞ :=
  rootedProduct L 0 A * ∏ j, ((A j).card : ℝ≥0∞) ^ a j

theorem rootedProduct_bound {L r : ℕ} [NeZero r] (hL : 1 ≤ L)
    (A : Fin r → Finset Site) (M : ℕ) (hM : ∀ j, (A j).card ≤ M) :
    rootedProduct L 0 A ≤ (M : ℝ≥0∞) ^ r := by
  classical
  unfold rootedProduct
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod fun j _ =>
    (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast hM j)

end Z6.Auxiliary1102
