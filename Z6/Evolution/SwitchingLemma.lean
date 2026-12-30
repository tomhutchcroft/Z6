module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Mathlib.Probability.Independence.Integration
import Z6.Evolution.SwitchingLemmaAux

/-!
# Switching lemma

This module develops the finite-bond weight comparison and the pivotal-count identities used by
the switching lemma.
-/

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

private theorem switching_pattern_probability {ι : Type*} [DecidableEq ι]
    (p : ι → unitInterval) (R : Finset ι) (b : Bool) :
    (bernoulliPi p) {ω | ∀ e ∈ R, ω e = b} =
      ∏ e ∈ R, if b then (unitInterval.toNNReal (p e) : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm (p e)) : ℝ≥0∞) := by
  classical
  have hset : {ω : ι → Bool | ∀ e ∈ R, ω e = b} =
      Set.pi (R : Set ι) (fun _ => {b}) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, bernoulliPi, Measure.infinitePi_pi]
  · apply Finset.prod_congr rfl
    intro e he
    cases b <;> simp
  · intro e he
    exact measurableSet_singleton b

private theorem switching_pattern_lintegral {ι : Type*} [DecidableEq ι]
    (p : ι → unitInterval) (R : Finset ι) (b : Bool)
    (G : (ι → Bool) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, (if ∀ e ∈ R, ω e = b then
        G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p) =
      (bernoulliPi p) {ω | ∀ e ∈ R, ω e = b} *
        ∫⁻ ω, G (fun e => if e ∈ R then true else ω e) ∂bernoulliPi p := by
  classical
  let μ : Measure (ι → Bool) := bernoulliPi p
  let F : (ι → Bool) → ℝ≥0∞ :=
    fun ω => G (fun e => if e ∈ R then true else ω e)
  let H : (ι → Bool) → ℝ≥0∞ :=
    fun ω => ({ξ : R → Bool | ∀ e, ξ e = b}.indicator 1) (fun e => ω e)
  have hF : Measurable F := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ R
    · simp [he]
    · simpa [he] using (measurable_pi_apply e : Measurable fun ω : ι → Bool => ω e)
  have hH : Measurable H := by
    have hset : MeasurableSet {ξ : R → Bool | ∀ e, ξ e = b} := by
      have heq : {ξ : R → Bool | ∀ e, ξ e = b} = {fun _ => b} := by
        ext ξ
        simp [funext_iff]
      rw [heq]
      exact measurableSet_singleton _
    exact (measurable_one.indicator hset).comp
      (measurable_pi_iff.mpr fun e =>
        (measurable_pi_apply (e : ι) : Measurable fun ω : ι → Bool => ω e))
  have hInd : IndepFun F H μ := by
    let S : Set ι := (R : Set ι)ᶜ
    let T : Set ι := R
    have hST : Disjoint S T := disjoint_compl_left
    have hbase : IndepFun (fun (ω : ι → Bool) (i : S) => ω i)
        (fun (ω : ι → Bool) (i : T) => ω i) μ := by
      exact (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun i => ProbabilityTheory.bernoulliMeasure true false (p i))
        (X := fun _ (v : Bool) => v) (by fun_prop)).indepFun_set S T hST
          (by fun_prop)
    let f : (S → Bool) → ℝ≥0∞ :=
      fun ξ => G (fun e => if he : e ∈ R then true else ξ ⟨e, he⟩)
    let g : (T → Bool) → ℝ≥0∞ :=
      fun ξ => ({η : R → Bool | ∀ e, η e = b}.indicator 1) ξ
    have hf : Measurable f := by
      apply hG.comp
      apply measurable_pi_iff.mpr
      intro e
      by_cases he : e ∈ R
      · simp [he]
      · simpa [he] using
          (measurable_pi_apply (⟨e, he⟩ : S) : Measurable fun ξ : S → Bool => ξ ⟨e, he⟩)
    have hg : Measurable g := by
      have hset : MeasurableSet {η : R → Bool | ∀ e, η e = b} := by
        have heq : {η : R → Bool | ∀ e, η e = b} = {fun _ => b} := by
          ext η
          simp [funext_iff]
        rw [heq]
        exact measurableSet_singleton _
      exact measurable_one.indicator hset
    have h := hbase.comp hf hg
    convert h using 1 <;> funext ω <;> rfl
  have hfactor := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF hH hInd
  have hH_eq (ω : ι → Bool) : H ω = if ∀ e ∈ R, ω e = b then 1 else 0 := by
    have hiff : (∀ e : R, ω e = b) ↔ ∀ e ∈ R, ω e = b := by
      constructor
      · intro h e he
        exact h ⟨e, he⟩
      · intro h e
        exact h e e.property
    simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, hiff, Pi.one_apply]
  have hleft (ω : ι → Bool) : F ω * H ω =
      if ∀ e ∈ R, ω e = b then F ω else 0 := by
    rw [hH_eq]
    split_ifs <;> simp
  change (∫⁻ ω, F ω * H ω ∂μ) = _ at hfactor
  simp_rw [hleft] at hfactor
  have hmeasure : (∫⁻ ω, H ω ∂μ) = μ {ω | ∀ e ∈ R, ω e = b} := by
    have hE : MeasurableSet {ω : ι → Bool | ∀ e ∈ R, ω e = b} := by
      have h := Finset.measurableSet_biInter R fun e _ =>
        (measurable_pi_apply e) (measurableSet_singleton b)
      convert h using 1
      ext ω
      simp
    simp_rw [hH_eq]
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply]
  rw [hmeasure] at hfactor
  exact hfactor.trans (mul_comm _ _)

private theorem switching_pattern_balance {ι : Type*} [DecidableEq ι]
    (p : ι → unitInterval) (R : Finset ι)
    (G : (ι → Bool) → ℝ≥0∞) (hG : Measurable G) :
    (∏ e ∈ R, (unitInterval.toNNReal (unitInterval.symm (p e)) : ℝ≥0∞)) *
        (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂bernoulliPi p) =
      (∏ e ∈ R, (unitInterval.toNNReal (p e) : ℝ≥0∞)) *
        ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
          G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p := by
  classical
  have hopen := switching_pattern_lintegral p R true G hG
  have hclosed := switching_pattern_lintegral p R false G hG
  have hopen' :
      (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂bernoulliPi p) =
        (∫⁻ ω, (if ∀ e ∈ R, ω e = true then
          G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p) := by
    refine lintegral_congr fun ω => ?_
    by_cases h : ∀ e ∈ R, ω e = true
    · rw [ite_eq_left h, ite_eq_left h]
      congr 1
      funext e
      by_cases he : e ∈ R
      · simp [he, h e he]
      · simp [he]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hopen']
  rw [switching_pattern_probability] at hopen hclosed
  simp only [ite_true] at hopen hclosed
  rw [hopen, hclosed]
  ac_rfl

private theorem switching_homogeneous_lintegral {ι : Type*} [DecidableEq ι]
    (p : ι → unitInterval) (R : Finset ι) (p₀ : unitInterval)
    (hp : ∀ e ∈ R, p e = p₀)
    (hq : unitInterval.toNNReal (unitInterval.symm p₀) ≠ 0)
    (G : (ι → Bool) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂bernoulliPi p) =
      ((unitInterval.toNNReal p₀ : ℝ≥0∞) /
        (unitInterval.toNNReal (unitInterval.symm p₀) : ℝ≥0∞)) ^ R.card *
        ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
          G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p := by
  classical
  let a : ℝ≥0∞ := unitInterval.toNNReal p₀
  let q : ℝ≥0∞ := unitInterval.toNNReal (unitInterval.symm p₀)
  have hq' : q ≠ 0 := by simpa only [q, Ne, ENNReal.coe_eq_zero] using hq
  have hqtop : q ≠ ⊤ := ENNReal.coe_ne_top
  have hbal := switching_pattern_balance p R G hG
  have hprod_a : (∏ e ∈ R, (unitInterval.toNNReal (p e) : ℝ≥0∞)) = a ^ R.card := by
    rw [Finset.prod_eq_pow_card]
    intro e he
    rw [hp e he]
  have hprod_q :
      (∏ e ∈ R, (unitInterval.toNNReal (unitInterval.symm (p e)) : ℝ≥0∞)) =
        q ^ R.card := by
    rw [Finset.prod_eq_pow_card]
    intro e he
    rw [hp e he]
  rw [hprod_a, hprod_q] at hbal
  apply (ENNReal.mul_right_inj (pow_ne_zero _ hq') (ENNReal.pow_ne_top hqtop)).mp
  calc
    q ^ R.card * (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂bernoulliPi p) =
        a ^ R.card *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
            G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p := hbal
    _ = q ^ R.card * ((a / q) ^ R.card *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
            G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi p) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_div_cancel hq' hqtop]

private theorem switching_factor_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < Real.exp ((β : ℝ) * entryJ L) - 1 := by
  have hj := entryJ_pos hL
  have hbj : (0 : ℝ) < (β : ℝ) * entryJ L := mul_pos (NNReal.coe_pos.mpr hβ) hj
  linarith [Real.add_one_le_exp ((β : ℝ) * entryJ L)]

private theorem switching_factor_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
        ((1 - Real.exp (-((β : ℝ) * entryJ L))) /
          Real.exp (-((β : ℝ) * entryJ L))) = entryJ L := by
  have hden := (switching_factor_pos hL hβ).ne'
  have hexp := (Real.exp_pos (-((β : ℝ) * entryJ L))).ne'
  rw [Real.exp_neg]
  have hE : Real.exp ((β : ℝ) * entryJ L) ≠ 0 := Real.exp_ne_zero _
  have hstep : (1 - (Real.exp ((β : ℝ) * entryJ L))⁻¹) /
      (Real.exp ((β : ℝ) * entryJ L))⁻¹ =
        Real.exp ((β : ℝ) * entryJ L) - 1 := by
    field_simp
  rw [hstep]
  exact div_mul_cancel₀ _ hden

private theorem switching_weight_identity {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L)
    (G : (Bond → Bool) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (((1 - Real.exp (-((β : ℝ) * entryJ L))) /
        Real.exp (-((β : ℝ) * entryJ L))) ^ R.card) *
        ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
          G (fun e => if e ∈ R then true else ω e) else 0) ∂percolationMeasure L β := by
  classical
  let j := entryJ L
  let u : ℝ := 1 - Real.exp (-((β : ℝ) * j))
  let v : ℝ := Real.exp (-((β : ℝ) * j))
  have hj : 0 < j := entryJ_pos hL
  have hv : 0 < v := Real.exp_pos _
  have hu : 0 ≤ u := by
    dsimp [u, v]
    have hbj : (0 : ℝ) ≤ (β : ℝ) * j := mul_nonneg (NNReal.coe_nonneg β) hj.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hbj))
  let p₀ : unitInterval := ⟨u, hu, by dsimp [u]; linarith [Real.exp_pos (-((β : ℝ) * j))]⟩
  have hp : ∀ e ∈ R, percolationProfile L β e = p₀ := by
    intro e he
    apply Subtype.ext
    rw [coe_percolationProfile, hR e he]
    simp [p₀, u, j, neg_mul]
  have hq : unitInterval.toNNReal (unitInterval.symm p₀) ≠ 0 := by
    intro h
    have hr : ((unitInterval.toNNReal (unitInterval.symm p₀) : ℝ)) = 0 :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at hr
    change 1 - u = 0 at hr
    dsimp [u] at hr
    linarith
  have h := switching_homogeneous_lintegral (percolationProfile L β) R p₀ hp hq G hG
  rw [← percolationMeasure_eq_bernoulliPi] at h
  have hratio :
      ((unitInterval.toNNReal p₀ : ℝ≥0∞) /
        (unitInterval.toNNReal (unitInterval.symm p₀) : ℝ≥0∞)) =
        ENNReal.ofReal (u / v) := by
    have hp₀ : (unitInterval.toNNReal p₀ : ℝ≥0∞) = ENNReal.ofReal u := by
      rw [ENNReal.ofReal_eq_coe_nnreal hu]
      congr 1
    have hq₀ : (unitInterval.toNNReal (unitInterval.symm p₀) : ℝ≥0∞) =
        ENNReal.ofReal v := by
      rw [ENNReal.ofReal_eq_coe_nnreal hv.le]
      congr 1
      apply NNReal.coe_injective
      simp [p₀, u, v, unitInterval.coe_symm_eq]
    rw [hp₀, hq₀, ENNReal.ofReal_div_of_pos hv]
  rw [hratio, ← ENNReal.ofReal_pow (div_nonneg hu hv.le)] at h
  exact h

private theorem switching_rate_identity {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β) (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L)
    (G : (Bond → Bool) → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal ((entryJ L) ^ R.card) *
        (∫⁻ ω, (if ∀ e ∈ R, ω e = false then
          G (fun e => if e ∈ R then true else ω e) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal ((entryJ L /
          (Real.exp ((β : ℝ) * entryJ L) - 1)) ^ R.card) *
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β := by
  let j := entryJ L
  let a := j / (Real.exp ((β : ℝ) * j) - 1)
  let c := (1 - Real.exp (-((β : ℝ) * j))) / Real.exp (-((β : ℝ) * j))
  have hj : 0 ≤ j := (entryJ_pos hL).le
  have ha : 0 ≤ a := div_nonneg hj (switching_factor_pos hL hβ).le
  have hc : 0 ≤ c := by
    have hbj : (0 : ℝ) ≤ (β : ℝ) * j := mul_nonneg (NNReal.coe_nonneg β) hj
    have hnum : 0 ≤ 1 - Real.exp (-((β : ℝ) * j)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hbj))
    exact div_nonneg hnum (Real.exp_pos _).le
  have hac : a * c = j := switching_factor_eq hL hβ
  have hw := switching_weight_identity (β := β) hL R hR G hG
  change (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) =
    ENNReal.ofReal (c ^ R.card) *
      ∫⁻ ω, (if ∀ e ∈ R, ω e = false then
        G (fun e => if e ∈ R then true else ω e) else 0) ∂percolationMeasure L β at hw
  change ENNReal.ofReal (j ^ R.card) * _ = ENNReal.ofReal (a ^ R.card) * _
  rw [hw, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ha _), ← mul_pow, hac]

private theorem pivotalBonds_mem_iff_pivotalEvent_open
    (ω : Bond → Bool) (x : Fin 6 → ℤ) (e : Bond) (he : ω e = true) :
    e ∈ pivotalBonds ω 0 x ↔
      ω ∈ PivotalEvent {η | x ∈ cluster η 0} e ∧ x ∈ cluster ω 0 := by
  classical
  simp only [pivotalBonds, Set.mem_ofPred_eq, PivotalEvent]
  have hup : Function.update ω e true = ω := by
    funext i
    by_cases hi : i = e <;> simp [hi, he]
  rw [hup]
  simp only [he, true_and]
  tauto

private theorem pivotalBonds_mem_iff_open_pivotal
    (ω : Bond → Bool) (x : Fin 6 → ℤ) (e : Bond) :
    e ∈ pivotalBonds ω 0 x ↔
      ω e = true ∧ ω ∈ PivotalEvent {η | x ∈ cluster η 0} e := by
  classical
  by_cases he : ω e = true
  · rw [pivotalBonds_mem_iff_pivotalEvent_open ω x e he]
    constructor
    · rintro ⟨hp, -⟩
      exact ⟨he, hp⟩
    · rintro ⟨-, hp⟩
      exact ⟨hp, by
        simpa only [PivotalEvent, Set.mem_ofPred_eq, (by
          funext i
          by_cases hi : i = e <;> simp [hi, he] : Function.update ω e true = ω)]
          using hp.1⟩
  · simp [pivotalBonds, he]

private theorem measurableSet_connectionPivotal (x : Fin 6 → ℤ) (e : Bond) :
    MeasurableSet (PivotalEvent {ω | x ∈ cluster ω 0} e) := by
  classical
  have htrue : Measurable (fun ω : Bond → Bool => Function.update ω e true) := by fun_prop
  have hfalse : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by fun_prop
  exact ((measurableSet_mem_cluster x).preimage htrue).inter
    ((measurableSet_mem_cluster x).preimage hfalse).compl

private theorem measurable_pivotalBonds (x : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalBonds ω 0 x) := by
  classical
  apply Measurable.of_mem
  intro e
  have hupdate : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by
    fun_prop
  have hclosed : MeasurableSet {ω : Bond → Bool |
      x ∈ cluster (Function.update ω e false) 0} :=
    (measurableSet_mem_cluster x).preimage hupdate
  apply measurableSet_setOfPred.mp
  change MeasurableSet {ω : Bond → Bool |
    ω e = true ∧ x ∈ cluster ω 0 ∧ x ∉ cluster (Function.update ω e false) 0}
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    ((measurableSet_mem_cluster x).inter hclosed.compl)

private theorem measurable_pivotalDist (x : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalDist ω 0 x) := by
  unfold pivotalDist
  exact measurable_ncard.comp (measurable_pivotalBonds x)

private theorem pivotalBonds_finite_all (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    (pivotalBonds ω 0 x).Finite := by
  by_cases hc : x ∈ cluster ω 0
  · exact pivotalBonds_finite hc
  · have hempty : pivotalBonds ω 0 x = ∅ := by
      ext e
      simp [pivotalBonds, hc]
    rw [hempty]
    exact Set.finite_empty

private theorem pivotalDist_eq_tsum_indicator (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    (pivotalDist ω 0 x : ℝ≥0∞) =
      open Classical in
      ∑' e : Bond, if e ∈ pivotalBonds ω 0 x then (1 : ℝ≥0∞) else 0 := by
  classical
  have hf := pivotalBonds_finite_all ω x
  calc
    (pivotalDist ω 0 x : ℝ≥0∞) = ((pivotalBonds ω 0 x).encard : ℝ≥0∞) := by
      rw [pivotalDist, Set.ncard_eq_toFinset_card _ hf,
        hf.encard_eq_coe_toFinset_card]
      simp
    _ = ∑' e : pivotalBonds ω 0 x, (1 : ℝ≥0∞) :=
      (ENNReal.tsum_set_one (pivotalBonds ω 0 x)).symm
    _ = ∑' e : Bond, if e ∈ pivotalBonds ω 0 x then (1 : ℝ≥0∞) else 0 := by
      simpa only [Set.indicator_apply] using
        (tsum_subtype (pivotalBonds ω 0 x) (fun _ : Bond => (1 : ℝ≥0∞)))

private theorem lintegral_pivotalDist_eq_tsum_open (L : ℕ) (β : ℝ≥0)
    (x : Fin 6 → ℤ) :
    (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
      ∂percolationMeasure L β) =
      ∑' e : Bond,
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = true}) := by
  classical
  let A : Set (Bond → Bool) := {ω | x ∈ cluster ω 0}
  let E : Bond → Set (Bond → Bool) :=
    fun e => PivotalEvent A e ∩ {ω | ω e = true}
  have hE (e : Bond) : MeasurableSet (E e) := by
    have hsingle : MeasurableSet {ω : Bond → Bool | ω e = true} := by
      have h := (measurable_pi_apply e : Measurable fun ω : Bond → Bool => ω e)
        (measurableSet_singleton true)
      convert h using 1
      ext ω
      simp
    exact (measurableSet_connectionPivotal x e).inter hsingle
  have hpoint (ω : Bond → Bool) :
      A.indicator (fun ω => (pivotalDist ω 0 x : ℝ≥0∞)) ω =
        ∑' e : Bond, (E e).indicator 1 ω := by
    have hterm (e : Bond) :
        (E e).indicator 1 ω =
          if e ∈ pivotalBonds ω 0 x then (1 : ℝ≥0∞) else 0 := by
      simp only [E, A, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq,
        pivotalBonds_mem_iff_open_pivotal]
      by_cases he : ω e = true <;> simp [he, and_comm]
    simp_rw [hterm]
    by_cases hc : x ∈ cluster ω 0
    · simp only [Set.indicator_apply, A, Set.mem_ofPred_eq, hc, ite_true]
      exact pivotalDist_eq_tsum_indicator ω x
    · have hempty : pivotalBonds ω 0 x = ∅ := by
        ext e
        simp [pivotalBonds, hc]
      simp [A, hc, hempty]
  calc
    (∫⁻ ω in A, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β) =
        ∫⁻ ω, A.indicator (fun ω => (pivotalDist ω 0 x : ℝ≥0∞)) ω
          ∂percolationMeasure L β := by
          rw [lintegral_indicator (measurableSet_mem_cluster x)]
    _ = ∫⁻ ω, ∑' e : Bond, (E e).indicator 1 ω ∂percolationMeasure L β := by
          exact lintegral_congr hpoint
    _ = ∑' e : Bond, percolationMeasure L β (E e) := by
          rw [lintegral_tsum fun e => (measurable_one.indicator (hE e)).aemeasurable]
          congr 1
          funext e
          exact lintegral_indicator_one (hE e)

private theorem pivotalEvent_update_true (ω : Bond → Bool) (x : Fin 6 → ℤ) (e : Bond) :
    Function.update ω e true ∈ PivotalEvent {η | x ∈ cluster η 0} e ↔
      ω ∈ PivotalEvent {η | x ∈ cluster η 0} e := by
  simp [PivotalEvent, Function.update_idem]

private theorem closed_open_pivotal_weight {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β) (e : Bond) (he : bondRate L e = entryJ L)
    (x : Fin 6 → ℤ) :
    ENNReal.ofReal (entryJ L) *
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false}) =
      ENNReal.ofReal (entryJ L /
          (Real.exp ((β : ℝ) * entryJ L) - 1)) *
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = true}) := by
  classical
  let A : Set (Bond → Bool) := PivotalEvent {ω | x ∈ cluster ω 0} e
  let G : (Bond → Bool) → ℝ≥0∞ := A.indicator 1
  have hG : Measurable G := measurable_one.indicator (measurableSet_connectionPivotal x e)
  have hs := switching_rate_identity hL hβ {e} (by simpa using he) G hG
  simp only [Finset.card_singleton, pow_one] at hs
  have hopen (ω : Bond → Bool) :
      (if ∀ f ∈ ({e} : Finset Bond), ω f = true then G ω else 0) =
        (A ∩ {ω | ω e = true}).indicator 1 ω := by
    by_cases hb : ω e = true <;> by_cases hp : ω ∈ A <;>
      simp [G, hb, hp]
  have hclosed (ω : Bond → Bool) :
      (if ∀ f ∈ ({e} : Finset Bond), ω f = false then
        G (fun f => if f ∈ ({e} : Finset Bond) then true else ω f) else 0) =
        (A ∩ {ω | ω e = false}).indicator 1 ω := by
    have hup : (fun f => if f ∈ ({e} : Finset Bond) then true else ω f) =
        Function.update ω e true := by
      funext f
      by_cases hf : f = e <;> simp [hf, Function.update_of_ne]
    have hGup : G (fun f => if f ∈ ({e} : Finset Bond) then true else ω f) = G ω := by
      rw [hup]
      simp only [G, Set.indicator_apply, A, pivotalEvent_update_true, Pi.one_apply]
    rw [hGup]
    by_cases hb : ω e = false <;> by_cases hp : ω ∈ A <;>
      simp [G, hb, hp]
  simp_rw [hopen, hclosed] at hs
  rw [lintegral_indicator_one, lintegral_indicator_one] at hs
  · exact hs
  · exact (measurableSet_connectionPivotal x e).inter
      (by change MeasurableSet ((fun ω : Bond → Bool => ω e) ⁻¹' {true});
          exact (measurable_pi_apply e) (measurableSet_singleton true))
  · exact (measurableSet_connectionPivotal x e).inter
      (by change MeasurableSet ((fun ω : Bond → Bool => ω e) ⁻¹' {false});
          exact (measurable_pi_apply e) (measurableSet_singleton false))

private theorem bondRate_eq_entryJ_or_zero (L : ℕ) (e : Bond) :
    bondRate L e = entryJ L ∨ bondRate L e = 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [bondRate_eq]
    simp only [Sym2.lift_mk]
    rw [interaction_eq_ite]
    split_ifs <;> simp

private theorem measure_bond_open_eq_zero {L : ℕ} {β : ℝ≥0} (e : Bond)
    (he : bondRate L e = 0) :
    percolationMeasure L β {ω | ω e = true} = 0 := by
  have hp : percolationProfile L β e = 0 := by
    apply Subtype.ext
    rw [coe_percolationProfile, he]
    simp
  have hset : {ω : Bond → Bool | ω e = true} =
      Set.pi ({e} : Finset Bond) (fun _ => {true}) := by
    ext ω
    simp
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi, hset,
    Measure.infinitePi_pi]
  · simp [hp]
  · intro i hi
    exact measurableSet_singleton true

private theorem pivotal_rate_term_eq {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β) (x : Fin 6 → ℤ) (e : Bond) :
    ENNReal.ofReal (bondRate L e) *
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false}) =
      ENNReal.ofReal (entryJ L /
          (Real.exp ((β : ℝ) * entryJ L) - 1)) *
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = true}) := by
  rcases bondRate_eq_entryJ_or_zero L e with he | he
  · rw [he]
    exact closed_open_pivotal_weight hL hβ e he x
  · have hzero : percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = true}) = 0 := by
      apply le_antisymm
      · exact (measure_mono Set.inter_subset_right).trans_eq
          (measure_bond_open_eq_zero e he)
      · exact bot_le
    simp [he, hzero]

private theorem pivotal_integral_finite_and_eq {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β) (x : Fin 6 → ℤ)
    (hsum : Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)) :
    (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
      ∂percolationMeasure L β) < ⊤ ∧
    (∑' e : Bond, bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) =
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
        (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal := by
  let a : ℝ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let I : ℝ≥0∞ := ∫⁻ ω in {ω | x ∈ cluster ω 0},
    (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β
  let t : Bond → ℝ := fun e => bondRate L e *
    (percolationMeasure L β
      (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal
  have ha : 0 < a := div_pos (entryJ_pos hL) (switching_factor_pos hL hβ)
  have ht (e : Bond) : 0 ≤ t e := by
    have hr : 0 ≤ bondRate L e := by
      rcases bondRate_eq_entryJ_or_zero L e with h | h <;> simp [h, (entryJ_pos hL).le]
    exact mul_nonneg hr ENNReal.toReal_nonneg
  have hterm (e : Bond) : ENNReal.ofReal (t e) =
      ENNReal.ofReal (bondRate L e) *
        percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false}) := by
    rw [ENNReal.ofReal_mul (by
      rcases bondRate_eq_entryJ_or_zero L e with h | h <;> simp [h, (entryJ_pos hL).le]),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum_ofReal : ENNReal.ofReal (∑' e, t e) = ENNReal.ofReal a * I := by
    rw [ENNReal.ofReal_tsum_of_nonneg ht hsum]
    simp_rw [hterm, pivotal_rate_term_eq hL hβ x]
    rw [ENNReal.tsum_mul_left, ← lintegral_pivotalDist_eq_tsum_open]
  have hfinite_prod : ENNReal.ofReal a * I ≠ ⊤ := by
    rw [← hsum_ofReal]
    exact ENNReal.ofReal_ne_top
  have hIfinite : I < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hfinite_prod
    (ENNReal.ofReal_ne_zero_iff.mpr ha)
  refine ⟨hIfinite, ?_⟩
  have hnonneg : 0 ≤ ∑' e, t e := tsum_nonneg ht
  apply (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg ha.le ENNReal.toReal_nonneg)).mp
  calc
    ENNReal.ofReal (∑' e, t e) = ENNReal.ofReal a * I := hsum_ofReal
    _ = ENNReal.ofReal (a * I.toReal) := by
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hIfinite.ne]

private theorem switching_point_derivative {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β) (x : Fin 6 → ℤ)
    (hinput : Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (∑' e : Bond, bondRate L e *
          (percolationMeasure L β
            (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
        (Set.Ici 0) β) :
    (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
      ∂percolationMeasure L β) < ⊤ ∧
    HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
      ((entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
        (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β := by
  obtain ⟨hfin, heq⟩ := pivotal_integral_finite_and_eq hL hβ x hinput.1
  refine ⟨hfin, ?_⟩
  rw [← heq]
  exact hinput.2

private theorem lintegral_tsum_pivotalDist (L : ℕ) (β : ℝ≥0) :
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β) =
      ∑' x : Fin 6 → ℤ, ∫⁻ ω in {ω | x ∈ cluster ω 0},
        (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β := by
  classical
  let f (x : Fin 6 → ℤ) (ω : Bond → Bool) :=
    {η | x ∈ cluster η 0}.indicator (fun η => (pivotalDist η 0 x : ℝ≥0∞)) ω
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := Measurable.of_discrete
  have hf (x : Fin 6 → ℤ) : Measurable (f x) :=
    (hcast.comp (measurable_pivotalDist x)).indicator (measurableSet_mem_cluster x)
  have hpoint (ω : Bond → Bool) :
      (∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞)) = ∑' x, f x ω := by
    exact (tsum_subtype (cluster ω 0) (fun x : Fin 6 → ℤ =>
      (pivotalDist ω 0 x : ℝ≥0∞))).trans (tsum_congr fun x => rfl)
  simp_rw [hpoint]
  rw [lintegral_tsum fun x => (hf x).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator (measurableSet_mem_cluster x) _

/-- **Switching.** Let `j = D_L⁻¹`, `a_β = j/(e^(βj) - 1)`, `n_χ = Gχ/a_β`, `0 < β < β_c`. For a
finite set `R` of `r` distinct bonds of rate `j` and a nonnegative measurable `G`: opening the
bonds of `R` changes the weight by `[(1 - e^(-βj))/e^(-βj)]^r`, i.e. `𝔼[G; R open] = [(1 -
e^(-βj))/e^(-βj)]^r 𝔼[G(ω with R opened); R closed]`, so `j^r 𝔼[G(ω with R opened); R closed] =
a_β^r 𝔼[G; R open]`. In particular, with `N(0,x)` the number of open bonds separating `0` from `x`
(`pivotalDist`), `∂_β τ(x) = a_β 𝔼[N(0,x) 1(x ∈ K)]` and `𝖯N = χ⁻¹ 𝔼∑_(x ∈ K) N(0,x) = n_χ` (both
finite). -/
theorem switching_lemma_of_inputs
    (h_twoPoint_deriv_pivotal : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ),
      Summable (fun e : Bond => bondRate L e *
        (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (∑' e : Bond, bondRate L e *
          (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
        (Set.Ici 0) β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ := by
  dsimp only
  refine ⟨fun R hR G hG => ⟨switching_weight_identity hL R hR G hG,
    switching_rate_identity hL hβ0 R hR G hG⟩, ?_, ?_⟩
  · exact fun x => switching_point_derivative hL hβ0 x (h_twoPoint_deriv_pivotal L hL β hβ x)
  let a : ℝ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let I (x : Fin 6 → ℤ) : ℝ≥0∞ := ∫⁻ ω in {ω | x ∈ cluster ω 0},
    (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β
  have ha : 0 < a := div_pos (entryJ_pos hL) (switching_factor_pos hL hβ0)
  have hpoint (x : Fin 6 → ℤ) :=
    pivotal_integral_finite_and_eq hL hβ0 x (h_twoPoint_deriv_pivotal L hL β hβ x).1
  have hIfin (x : Fin 6 → ℤ) : I x ≠ ⊤ := (hpoint x).1.ne
  have hswitch (x : Fin 6 → ℤ) :
      (∑' e : Bond, bondRate L e *
        (percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) =
        a * (I x).toReal := (hpoint x).2
  obtain ⟨hsum, hderiv⟩ :=
    Auxiliary43.chiReal_deriv_tsum_russo hL hβ0 hβ (h_twoPoint_deriv_pivotal L hL)
  simp_rw [hswitch] at hsum hderiv
  have hsumReal : Summable (fun x => (I x).toReal) := (summable_mul_left_iff ha.ne').mp hsum
  have hsumFin : (∑' x, I x) < ⊤ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun x => ENNReal.toReal_nonneg (a := I x)) hsumReal
    simp_rw [ENNReal.ofReal_toReal (hIfin _)] at heq
    rw [← heq]
    exact ENNReal.ofReal_lt_top
  rw [lintegral_tsum_pivotalDist]
  change (∑' x, I x) < ⊤ ∧ (∑' x, I x).toReal / chiReal L β =
    flowG L β * chiReal L β / a
  refine ⟨hsumFin, ?_⟩
  rw [flowG, hderiv.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg),
    tsum_mul_left, ← ENNReal.tsum_toReal_eq hIfin]
  have hχ : chiReal L β ≠ 0 :=
    (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)).ne'
  field_simp [ha.ne', hχ]

end Z6

end
