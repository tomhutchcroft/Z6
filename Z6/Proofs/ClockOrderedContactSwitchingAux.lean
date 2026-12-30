module

public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
import Mathlib.Probability.Independence.Integration
import Z6.Evolution.SwitchingLemmaAux

/-! # Finite-coordinate product comparison for ordered contact switching -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

public section

namespace Z6.Auxiliary652

-- Product comparison from Z6.Evolution.SwitchingLemma, whose helpers are private.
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

theorem switching_rate_identity {L : ℕ} (hL : 1 ≤ L)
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

end Z6.Auxiliary652
