module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.ContinuumIntegrals
import Z6.Foundations.FlowVariables
import Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4

/-! # Mass and decreasing tests for decorated cycle clocks -/

public section

open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open Classical Filter MeasureTheory UnitAddTorus Set

namespace Z6

private abbrev ClockFrequency := EuclideanSpace ℝ (Fin 6)

private theorem clock_profile_bounds (w : ClockFrequency) : 0 ≤ profilePsi w ∧ profilePsi w ≤ 1 := by
  unfold profilePsi
  have h : 1 ≤ 1 + ‖w‖ ^ 2 / 12 := le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

private theorem clock_mark_bound (a : Fin 3) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ clockMarkWeight a r ∧ clockMarkWeight a r ≤ 3 := by
  fin_cases a
  · norm_num [clockMarkWeight]
  · change 0 ≤ r ∧ r ≤ 3
    exact ⟨hr, hr₁.trans (by norm_num)⟩
  · change 0 ≤ r + 2 * r ^ 2 ∧ r + 2 * r ^ 2 ≤ 3
    exact ⟨by positivity, by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]⟩

private theorem exponential_third_moment_finite :
    (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ 3) ∂ProbabilityTheory.expMeasure 1) < ⊤ := by
  have hInt : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (3 : ℕ)) (Ici 0) := by
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (by
      simpa only [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] using
        Real.GammaIntegral_convergent (s := 4) (by norm_num))
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] fun x => Real.exp (-x) * x ^ (3 : ℕ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hx _)
  have hInt' := (hasFiniteIntegral_iff_ofReal hNonneg).mp hInt.2
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  have hPDF : Measurable (ProbabilityTheory.gammaPDF 1 1) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hPDF (by fun_prop)]
  have he (x : ℝ) : ProbabilityTheory.gammaPDF 1 1 x * ENNReal.ofReal (|x| ^ 3) =
      (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-y) * y ^ 3)) x := by
    change ProbabilityTheory.exponentialPDF 1 x * _ = _
    rw [ProbabilityTheory.exponentialPDF_eq]
    by_cases hx : 0 ≤ x
    · simp only [hx, ite_true, one_mul, Set.indicator_of_mem (Set.mem_Ici.mpr hx),
        abs_of_nonneg hx, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · simp [hx]
  simp only [Pi.mul_apply, he, lintegral_indicator measurableSet_Ici]
  exact hInt'

private theorem clock_model_bound (R : ℕ) :
    ∃ D > (0 : ℝ), ∀ m : ℕ, 4 ≤ m → m ≤ R → ∀ d : ℕ, d ≤ 3 →
      ∀ a : Fin m → Fin 3,
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3)
        ∂((omegaMeasure.withDensity fun w =>
            ENNReal.ofReal (profilePsi w ^ m * ∏ i, clockMarkWeight (a i) (profilePsi w))).prod
          (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
            (fun p : ClockFrequency × (Fin d → ℝ) =>
              fun i => (profilePsi p.1 * p.2 i).toNNReal)) ≤ ENNReal.ofReal D := by
  let J := ∫⁻ w, ENNReal.ofReal (profilePsi w ^ (4 : ℕ)) ∂omegaMeasure
  let E := ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ 3) ∂ProbabilityTheory.expMeasure 1
  have hJ : J < ⊤ := by
    have hInt : Integrable (fun w => profilePsi w ^ (4 : ℕ)) omegaMeasure := by
      unfold omegaMeasure
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      simpa only [Real.rpow_natCast] using (continuum_integrals.1 (4 : ℕ) (by norm_num)).1
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun w => pow_nonneg (clock_profile_bounds w).1 _)).mp hInt.2
  have hE : E < ⊤ := exponential_third_moment_finite
  let B : ℝ≥0∞ := (3 : ℝ≥0∞) ^ R * J * (1 + 3 * E)
  have hB : B < ⊤ := by
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hJ)
      (ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.mul_lt_top (by simp) hE⟩)
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro m hm hR d hd a
  let ν := omegaMeasure.withDensity fun w =>
    ENNReal.ofReal (profilePsi w ^ m * ∏ i, clockMarkWeight (a i) (profilePsi w))
  let μ := Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1
  let hExp : ∀ _ : Fin d, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let f : ClockFrequency × (Fin d → ℝ) → Fin d → ℝ≥0 :=
    fun p i => (profilePsi p.1 * p.2 i).toNNReal
  have hν : ν univ ≤ (3 : ℝ≥0∞) ^ R * J := by
    rw [show ν univ = _ from withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_lt_top (by simp)).ne]
    apply lintegral_mono
    intro w
    have hp := clock_profile_bounds w
    have hmark := fun i => clock_mark_bound (a i) hp.1 hp.2
    have hprod : ∏ i, clockMarkWeight (a i) (profilePsi w) ≤ (3 : ℝ) ^ R := by
      calc
        _ ≤ ∏ _ : Fin m, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => (hmark i).1) (fun i _ => (hmark i).2)
        _ ≤ _ := by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hR)
    have hpower : profilePsi w ^ m ≤ profilePsi w ^ (4 : ℕ) :=
      pow_le_pow_of_le_one hp.1 hp.2 hm
    change ENNReal.ofReal (profilePsi w ^ m * ∏ i, clockMarkWeight (a i) (profilePsi w)) ≤
      (3 : ℝ≥0∞) ^ R * ENNReal.ofReal (profilePsi w ^ (4 : ℕ))
    rw [← show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)]
    rw [mul_comm ((3 : ℝ) ^ R)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul hpower hprod (Finset.prod_nonneg fun i _ => (hmark i).1)
        (pow_nonneg hp.1 _))
  change (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3) ∂(ν.prod μ).map f) ≤ _
  have hf : Measurable f := by
    unfold f profilePsi
    fun_prop
  rw [lintegral_map (by fun_prop) hf]
  have hReal : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    exact (ENNReal.ofReal_toReal hB.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine le_trans (b := ∫⁻ p : ClockFrequency × (Fin d → ℝ),
    1 + ∑ i, ENNReal.ofReal (|p.2 i| ^ 3) ∂ν.prod μ) ?_ (le_trans ?_ hReal)
  · apply lintegral_mono (g := fun p : ClockFrequency × (Fin d → ℝ) =>
      1 + ∑ i, ENNReal.ofReal (|p.2 i| ^ 3))
    intro p
    change ENNReal.ofReal (1 + ∑ i, (f p i : ℝ) ^ 3) ≤
      1 + ∑ i, ENNReal.ofReal (|p.2 i| ^ 3)
    have hsum : 0 ≤ ∑ i, (f p i : ℝ) ^ 3 :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [ENNReal.ofReal_add zero_le_one hsum, ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_)
    apply pow_le_pow_left₀ (by positivity) _ 3
    change (↑(profilePsi p.1 * p.2 i).toNNReal : ℝ) ≤ |p.2 i|
    rw [Real.coe_toNNReal']
    have hp := clock_profile_bounds p.1
    exact max_le
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hp.1).trans
        (mul_le_of_le_one_left (abs_nonneg _) hp.2))
      (abs_nonneg _)
  · have hfun : Measurable (fun x : Fin d → ℝ => (1 : ℝ≥0∞) +
        ∑ i, ENNReal.ofReal (|x i| ^ 3)) := by fun_prop
    rw [show (fun p : ClockFrequency × (Fin d → ℝ) => 1 + ∑ i, ENNReal.ofReal (|p.2 i| ^ 3)) =
        fun p => (1 : ℝ≥0∞) * (1 + ∑ i, ENNReal.ofReal (|p.2 i| ^ 3)) by simp,
      lintegral_prod_mul measurable_const.aemeasurable hfun.aemeasurable, lintegral_one]
    have hEval (i : Fin d) : (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (|x i| ^ 3) ∂μ) = E :=
      (@measurePreserving_eval (Fin d) (fun _ => ℝ) _ _
        (fun _ => ProbabilityTheory.expMeasure 1) hExp i).lintegral_comp
          (f := fun x : ℝ => ENNReal.ofReal (|x| ^ 3)) (by fun_prop)
    rw [lintegral_add_left measurable_const, lintegral_one,
      lintegral_finsetSum _ (fun i _ => by fun_prop)]
    simp only [measure_univ, hEval, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hd' : (d : ℝ≥0∞) ≤ 3 := by exact_mod_cast hd
    exact mul_le_mul' hν (add_le_add le_rfl (mul_le_mul' hd' le_rfl))

private theorem genuine_mass_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (root : Fin (2 * k))
    (a : Fin (2 * k) → ℕ) :
    exposureSum L β (.cycle k) root Auxiliary576.genuineLaw (fun ω _ _ => ω none) a
      (fun _ _ _ _ => 1) < ⊤ := by
  refine Auxiliary164.raw_finite hβ _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨k, rfl⟩)) _ _ .univ ?_
  exact fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩

private noncomputable def exposure_contact_weight (L : ℕ) (g : ContactGraph)
    (ℓ : Fin g.m → Site × Site)
    (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
  ∏ i, if (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2 then
    ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0

private theorem exposure_unit_test_labels (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (law : Auxiliary576.Law (Fin g.n)) (hLaw : ∀ A, MeasurableSet {ω | law ω A})
    (η : Auxiliary576.Sample (Fin g.n) → (Fin g.n → Finset Site) →
      Fin g.n → Bond → Bool) (a : Fin g.n → ℕ) :
    exposureSum L β g root law η a (fun _ _ _ _ => 1) =
      ∑' ℓ, Auxiliary576.atomSum L β law (fun A => exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0)) := by
  let marks (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
    if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0
  have hContact (A : Fin g.n → Finset Site) :
      (∑' ℓ, exposure_contact_weight L g ℓ A) =
        ∏ e, mergeRate L (A (g.ends e).1)
          (A (g.ends e).2) := by
    have h := Auxiliary164.label_identity L g (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
    simp only [labelledWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
      mul_one, tsum_fintype, Fintype.sum_unique, pow_zero] at h
    exact h
  unfold exposureSum Auxiliary576.atomSum
  have h (A : Fin g.n → Finset Site) (ω : Auxiliary576.Sample (Fin g.n)) :
      (if law ω A ∧ (0 : Site) ∈ A root then
        labelledWeight L g a (fun _ _ _ _ => 1) (η ω A) A / (A root).card else 0) =
      {ω | law ω A}.indicator (fun _ => (∑' ℓ, exposure_contact_weight L g ℓ A) * marks A) ω := by
    rw [hContact]
    by_cases h' : law ω A
    · simp only [h', true_and, Set.indicator_of_mem (show ω ∈ {ω | law ω A} from h'),
        marks]
      split_ifs
      · rw [Auxiliary164.label_identity, mul_one, mul_div_assoc]
      · exact (mul_zero _).symm
    · simp [h']
  simp_rw [h]
  rw [lintegral_tsum (fun A => (measurable_const.indicator (hLaw A)).aemeasurable), tsum_comm]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hLaw A), ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  change (exposure_contact_weight L g ℓ A * marks A) * _ = _ * (exposure_contact_weight L g ℓ A * marks A)
  exact mul_comm _ _

private theorem alternating_mass_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (root : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) :
    let g := ContactGraph.cycle k
    exposureSum L β g root
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ := by
  intro g
  let I := Fin g.n
  let evenPos (i : I) : Prop := g.odd i = false
  let remove (A : I → Finset Site) (i : I) :=
    if g.odd i then g.evenNeighbourUnion A i else ∅
  let full (_ : I → Finset Site) (_ : I) := (∅ : Finset Site)
  let avoid (B : Subtype evenPos → Finset Site) (i : {j // ¬ evenPos j}) :=
    g.evenNeighbourUnion (fun j => if hj : evenPos j then B ⟨j, hj⟩ else ∅) i.val
  let a' (i : I) := a i + if i = root then 1 else 0
  have hLaw : (fun (ω : Auxiliary576.Sample I) (A : I → Finset Site) =>
      (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      ∀ i, g.odd i = true →
        (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))) =
      Auxiliary576.separateLaw remove := by
    funext ω A
    apply propext
    change _ ↔ ∀ i, (A i : Set Site) ∈ clustersOff (remove A i) (ω (some i))
    constructor
    · rintro ⟨he, ho⟩ i
      cases hi : g.odd i
      · simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using he i hi
      · simpa only [remove, hi, ite_true] using ho i hi
    · intro h
      constructor
      · intro i hi
        simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using h i
      · intro i hi
        simpa only [remove, hi, ite_true] using h i
  rw [hLaw]
  refine lt_of_le_of_lt ?_ (Auxiliary164.raw_finite hβ g root a'
    (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) (Auxiliary576.separateLaw full)
      (fun ω _ i => ω (some i)) ∅ ?_)
  · rw [exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate remove),
      exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate full)]
    refine tsum_le_tsum fun ℓ => ?_
    -- One extra root mark cancels the root divisor on the dominating law.
    let w (A : I → Finset Site) : ℝ≥0∞ :=
      exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then ∏ i, ((A i).card : ℝ≥0∞) ^ a i else 0)
    have hw : Monotone w := by
      intro A B hab
      apply mul_le_mul'
      · apply Finset.prod_le_prod
        intro i _
        split_ifs with ha hb hb
        · rfl
        · exact (hb ⟨hab _ ha.1, hab _ ha.2⟩).elim
        · exact zero_le
        · rfl
      · split_ifs with ha hb hb
        · exact Finset.prod_le_prod fun i _ => by
            gcongr
            exact hab i
        · exact (hb (hab root ha)).elim
        · exact zero_le
        · rfl
    have hroot (A : I → Finset Site) (hA : w A ≠ 0) (i : I) : (ℓ i).1 ∈ A i := by
      by_contra hi
      apply hA
      unfold w exposure_contact_weight
      let j : Fin g.m := i
      have hj : (ℓ j).1 ∉ A (g.ends j).1 := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    have hcompare : Auxiliary576.atomSum L β (Auxiliary576.separateLaw remove) w ≤
        Auxiliary576.atomSum L β (Auxiliary576.separateLaw full) w := by
      apply Auxiliary576.separate_le_full hβ evenPos (fun i => (ℓ i).1) avoid remove _ _ w hw hroot
      · intro A i
        simp [remove, evenPos, i.2]
      · intro A i
        have hi : g.odd i = true := Bool.eq_true_of_ne_false i.2
        simp only [remove, hi, ite_true, avoid, ContactGraph.evenNeighbourUnion]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hj' : evenPos j := (Finset.mem_filter.mp hj).2.1
        rw [dite_eq_left hj']
    refine le_trans ?_ (le_trans hcompare ?_)
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right ?_ _) _
      dsimp only [w]
      split_ifs with hA
      · rw [div_eq_mul_inv]
        refine mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr ?_)
        exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
      · exact le_rfl
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right (le_of_eq ?_) _) _
      dsimp only [w, a']
      split_ifs with hA
      · have hc : (0 : ℝ≥0∞) < (A root).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
        rw [show (∏ i : I, ((A i).card : ℝ≥0∞) ^ (a i + if i = root then 1 else 0)) =
            (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (A root).card by
          simp only [pow_add, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single root]
          · simp
          · intro i _ hi
            simp [hi]
          · simp]
        rw [ENNReal.mul_div_cancel_right hc.ne' (ENNReal.natCast_ne_top _)]
      · rfl
  · intro ω A h
    exact ⟨fun i hi => (Finset.notMem_empty i hi).elim,
      fun i _ => by simpa only [Finset.biUnion_empty] using h i⟩

theorem decorated_cycle_clock_mass_and_decreasing_comparison_of_inputs_v2
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let _n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3) ∂π) ≤ ENNReal.ofReal C ∧
            |genuine (fun _ _ _ _ => 1) - alternating (fun _ _ _ _ => 1)| ≤
              C * flowLambda L β ^ c ∧
            ∀ h : (Fin d → ℕ) → ℝ≥0∞, Antitone h → (∀ v, h v ≤ 1) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              genuine (readTest b h) ≤ alternating (readTest b h) + C * flowLambda L β ^ c := by
  have _hq := hq
  let ranks := (Finset.range (3 * q + 7)).filter fun k => 2700 ≤ 2 * k
  have hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k := fun _ hk => (Finset.mem_filter.mp hk).2
  obtain ⟨γ₀, hγ₀, -, catalogue⟩ :=
    h_finite_decorated_cycle_catalogue_bounds ranks hranks Cb CopAbs δ c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, catalogue⟩ := catalogue γ₀ hγ₀ le_rfl
  obtain ⟨τe₀, hτe₀, catalogue⟩ := catalogue (max 2 M_B)
  obtain ⟨D, hD, modelBound⟩ := clock_model_bound (3 * q + 6)
  refine ⟨c, hc, τe₀, hτe₀, ?_⟩
  intro τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  obtain ⟨C, hC, L₀, catalogue⟩ := catalogue τe hτe hτe_le Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo
  refine ⟨max C D, hC.trans_le (le_max_left _ _), L₀, ?_⟩
  intro L hL T hStanding _ β hβ hs hT k hk hklo hkhi g root a ha hamin hamax
    d pos hd hodd hneigh hsep _n N readTest genuine alternating density π one massG massA
  have hkr : k ∈ ranks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hklo⟩
  obtain ⟨-, -, -, -, -, hlower, hupper⟩ :=
    catalogue L hL T hStanding β hβ hs hT k hkr a ha hamin hamax
  have compare := hupper d pos hd hodd hneigh hsep
  have hunit := compare (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => 1) (fun _ _ => le_rfl)
  have h_genuine_upper : genuine one ≤ alternating one + C * flowLambda L β ^ c := by
    simpa only [one_mul] using hunit
  have h_alternating_lower : alternating one - C * flowLambda L β ^ c ≤ genuine one :=
    hlower
  have hlam : 0 ≤ flowLambda L β := by
    have := flowS_nonneg L (β : ℝ)
    unfold flowLambda continuumC4
    positivity
  have herror : C * flowLambda L β ^ c ≤ max C D * flowLambda L β ^ c :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam c)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact genuine_mass_finite hβ k root a
  · exact alternating_mass_finite hβ k root a
  · exact (modelBound (2 * k) (by omega) hkhi d hd
      (fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · change |genuine one - alternating one| ≤ _
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans herror
  · intro h hh hh1 b hb
    exact (compare h hh hh1 b hb).trans (add_le_add_right herror _)

end Z6
