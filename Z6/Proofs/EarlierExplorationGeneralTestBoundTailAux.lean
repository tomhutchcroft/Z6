module

public import Mathlib
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux

/-!
# Exploration at an earlier intensity: the tested martingale (helper module)

Every process of the paper (`P_n`, `S_n` and the comparison product `∏ (1 - X_i v_i / 2) / (1 - p
v_i / 2)`) is a function of the earlier configuration and the current transcript. One exploration
step averages a function of the state against the test outcome (`lintegral_step`, from the
factorization clause of the transcript). The product restarted at the first time `P_n ≥ 1` is a
martingale that stays at least `exp (P_n / 2 - S_n - 1)` after that time, and its mean equals `P(P_n
≥ 1) ≤ 𝔼 P_n = 𝔼 S_n` (`tail_core`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2455

open Auxiliary218

/-! ### Sums and products along a transcript -/

/-- A sum along a transcript: term `k` sees the first `k` entries and the entry `k`. -/
noncomputable def sumT (h : Tr → Option (Bond × Bool) → ℝ) (T : Tr) : ℝ :=
  ∑ k ∈ Finset.range T.length, h (T.take k) T[k]?

/-- A product along a transcript. -/
noncomputable def prodT (h : Tr → Option (Bond × Bool) → ℝ) (T : Tr) : ℝ :=
  ∏ k ∈ Finset.range T.length, h (T.take k) T[k]?

theorem sumT_nil (h : Tr → Option (Bond × Bool) → ℝ) : sumT h [] = 0 := by
  simp [sumT]

theorem prodT_nil (h : Tr → Option (Bond × Bool) → ℝ) : prodT h [] = 1 := by
  simp [prodT]

theorem take_snoc (T : Tr) (x : Bond × Bool) {k : ℕ} (hk : k < T.length) :
    (T ++ [x]).take k = T.take k ∧ (T ++ [x])[k]? = T[k]? :=
  ⟨List.take_append_of_le_length hk.le, List.getElem?_append_left hk⟩

theorem take_snoc_length (T : Tr) (x : Bond × Bool) :
    (T ++ [x]).take T.length = T ∧ (T ++ [x])[T.length]? = some x := by
  constructor
  · rw [List.take_append_of_le_length le_rfl, List.take_length]
  · simp

theorem sumT_snoc (h : Tr → Option (Bond × Bool) → ℝ) (T : Tr) (x : Bond × Bool) :
    sumT h (T ++ [x]) = sumT h T + h T (some x) := by
  unfold sumT
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  obtain ⟨h1, h2⟩ := take_snoc_length T x
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := take_snoc T x (Finset.mem_range.mp hk)
  rw [h1, h2]

theorem prodT_snoc (h : Tr → Option (Bond × Bool) → ℝ) (T : Tr) (x : Bond × Bool) :
    prodT h (T ++ [x]) = prodT h T * h T (some x) := by
  unfold prodT
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  obtain ⟨h1, h2⟩ := take_snoc_length T x
  rw [h1, h2]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := take_snoc T x (Finset.mem_range.mp hk)
  rw [h1, h2]

/-! ### The comparison ratio -/

/-- `-t ≤ log (1 - t/2)` for `0 ≤ t ≤ 1`. -/
private theorem neg_le_log_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -t ≤ Real.log (1 - t / 2) := by
  have hpos : 0 < 1 - t / 2 := by linarith
  rw [Real.le_log_iff_exp_le hpos, Real.exp_neg]
  have hq := Real.quadratic_le_exp_of_nonneg ht0
  have he : 0 < Real.exp t := Real.exp_pos t
  rw [inv_le_iff_one_le_mul₀ he]
  have h3 : t ^ 3 ≤ t := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith

/-- One step of the comparison. -/
private theorem step_le_log_ratio {x v p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * v / 2 - x * v ≤ Real.log ((1 - x * v / 2) / (1 - p * v / 2)) := by
  have hxv0 : 0 ≤ x * v := mul_nonneg hx0 hv0
  have hxv1 : x * v ≤ 1 := by nlinarith
  have hpv0 : 0 ≤ p * v := mul_nonneg hp0 hv0
  have hpv1 : p * v ≤ 1 := by nlinarith
  have ha : 0 < 1 - x * v / 2 := by linarith
  have hb : 0 < 1 - p * v / 2 := by linarith
  rw [Real.log_div ha.ne' hb.ne']
  have h1 := neg_le_log_one_sub_half hxv0 hxv1
  have h2 := Real.log_le_sub_one_of_pos hb
  linarith

/-- The comparison ratio `(1 - b v / 2) / (1 - p v / 2)`. -/
noncomputable def rat (p b v : ℝ) : ℝ := (1 - b * v / 2) / (1 - p * v / 2)

theorem exp_le_rat {b v p : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Real.exp (p * v / 2 - b * v) ≤ rat p b v := by
  have hpv1 : p * v ≤ 1 := by nlinarith
  have hbv1 : b * v ≤ 1 := by nlinarith
  have hr : 0 < rat p b v := by
    unfold rat
    apply div_pos <;> nlinarith
  calc Real.exp (p * v / 2 - b * v) ≤ Real.exp (Real.log (rat p b v)) :=
        Real.exp_le_exp.2 (step_le_log_ratio hb0 hb1 hv0 hv1 hp0 hp1)
    _ = rat p b v := Real.exp_log hr

theorem rat_nonneg {b v p : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hp1 : p ≤ 1) : 0 ≤ rat p b v := by
  unfold rat
  apply div_nonneg <;> nlinarith

theorem rat_mix {v p : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hp1 : p ≤ 1) :
    p * rat p 1 v + (1 - p) * rat p 0 v = 1 := by
  have hb : 1 - p * v / 2 ≠ 0 := by nlinarith
  unfold rat
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hb]
  ring

/-! ### The processes as functions of the state -/

/-- The outcome of a transcript entry as a real number. -/
def outc (o : Option (Bond × Bool)) : ℝ := o.elim 0 (fun x => if x.2 then 1 else 0)

theorem outc_nonneg (o : Option (Bond × Bool)) : 0 ≤ outc o := by
  unfold outc
  cases o with
  | none => simp
  | some x => simp only [Option.elim_some]; split_ifs <;> norm_num

theorem outc_le_one (o : Option (Bond × Bool)) : outc o ≤ 1 := by
  unfold outc
  cases o with
  | none => simp
  | some x => simp only [Option.elim_some]; split_ifs <;> norm_num

variable (next : (Bond → Bool) → Tr → Option Bond) (vS : (Bond → Bool) → Tr → ℝ) (p : ℝ)

/-- `P` of a state: the sum of `p v` over the tests made. -/
noncomputable def pSum (ω1 : Bond → Bool) : Tr → ℝ := sumT (fun T _ => p * vS ω1 T)

/-- `S` of a state: the sum of `X v` over the tests made. -/
noncomputable def sSum (ω1 : Bond → Bool) : Tr → ℝ := sumT (fun T o => outc o * vS ω1 T)

/-- The comparison product restarted at the first time `P ≥ 1`. -/
noncomputable def rProd (ω1 : Bond → Bool) : Tr → ℝ :=
  prodT (fun T o => if 1 ≤ pSum vS p ω1 T then rat p (outc o) (vS ω1 T) else 1)

theorem pSum_snoc (ω1 : Bond → Bool) (T : Tr) (x : Bond × Bool) :
    pSum vS p ω1 (T ++ [x]) = pSum vS p ω1 T + p * vS ω1 T := by
  unfold pSum
  rw [sumT_snoc]

theorem sSum_snoc (ω1 : Bond → Bool) (T : Tr) (x : Bond × Bool) :
    sSum vS ω1 (T ++ [x]) = sSum vS ω1 T + outc (some x) * vS ω1 T := by
  unfold sSum
  rw [sumT_snoc]

theorem rProd_snoc (ω1 : Bond → Bool) (T : Tr) (x : Bond × Bool) :
    rProd vS p ω1 (T ++ [x]) = rProd vS p ω1 T *
      (if 1 ≤ pSum vS p ω1 T then rat p (outc (some x)) (vS ω1 T) else 1) := by
  unfold rProd
  rw [prodT_snoc]

section Bounds

variable {vS p}
variable (hv0 : ∀ ω1 T, 0 ≤ vS ω1 T) (hv1 : ∀ ω1 T, vS ω1 T ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hv0 hv1 hp0 hp1

omit hv1 hp0 hp1 in
theorem sSum_nonneg (ω1 : Bond → Bool) (T : Tr) : 0 ≤ sSum vS ω1 T := by
  unfold sSum sumT
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (outc_nonneg _) (hv0 _ _)

omit hp0 in
theorem rProd_nonneg (ω1 : Bond → Bool) (T : Tr) : 0 ≤ rProd vS p ω1 T := by
  unfold rProd prodT
  refine Finset.prod_nonneg fun k _ => ?_
  dsimp only
  split_ifs
  · exact rat_nonneg (outc_nonneg _) (outc_le_one _) (hv0 _ _) (hv1 _ _) hp1
  · exact zero_le_one

/-- Before the first time `P ≥ 1` the restarted product is `1`; after it, it dominates `exp (P / 2 - S
- 1)`. -/
theorem rProd_claim (ω1 : Bond → Bool) (T : Tr) :
    (pSum vS p ω1 T < 1 → rProd vS p ω1 T = 1) ∧
      (1 ≤ pSum vS p ω1 T →
        Real.exp (pSum vS p ω1 T / 2 - sSum vS ω1 T - 1) ≤ rProd vS p ω1 T) := by
  induction T using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => prodT_nil _, fun h => ?_⟩
    have : pSum vS p ω1 [] = 0 := sumT_nil _
    linarith
  | append_singleton T x ih =>
    rw [pSum_snoc, sSum_snoc, rProd_snoc]
    have hv := hv0 ω1 T
    have hv' := hv1 ω1 T
    have hpv0 : 0 ≤ p * vS ω1 T := mul_nonneg hp0 hv
    have hpv1 : p * vS ω1 T ≤ 1 := by nlinarith
    have hS := sSum_nonneg hv0 ω1 T
    have hb0 := outc_nonneg (some x)
    have hb1 := outc_le_one (some x)
    by_cases h1 : 1 ≤ pSum vS p ω1 T
    · simp only [h1, ↓reduceIte]
      refine ⟨fun h => absurd h (by linarith), fun _ => ?_⟩
      have hR := ih.2 h1
      have hrat := exp_le_rat hb0 hb1 hv hv' hp0 hp1
      calc Real.exp ((pSum vS p ω1 T + p * vS ω1 T) / 2 - (sSum vS ω1 T + outc (some x) *
            vS ω1 T) - 1) = Real.exp (pSum vS p ω1 T / 2 - sSum vS ω1 T - 1) *
              Real.exp (p * vS ω1 T / 2 - outc (some x) * vS ω1 T) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ rProd vS p ω1 T * rat p (outc (some x)) (vS ω1 T) :=
            mul_le_mul hR hrat (Real.exp_pos _).le (rProd_nonneg hv0 hv1 hp1 ω1 T)
    · simp only [h1, ↓reduceIte]
      rw [ih.1 (lt_of_not_ge h1), mul_one]
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      rw [Real.exp_le_one_iff]
      have : 0 ≤ outc (some x) * vS ω1 T := mul_nonneg hb0 hv
      linarith

end Bounds

/-! ### One exploration step -/

/-- The mean of a function of the next state given the current state. -/
noncomputable def stepF (F : (Bond → Bool) → Tr → ℝ≥0∞) (ω1 : Bond → Bool) (T : Tr) : ℝ≥0∞ :=
  (next ω1 T).elim (F ω1 T) (fun e => ENNReal.ofReal p * F ω1 (T ++ [(e, true)]) +
    ENNReal.ofReal (1 - p) * F ω1 (T ++ [(e, false)]))

/-- The real version of `stepF`. -/
noncomputable def stepR (f : (Bond → Bool) → Tr → ℝ) (ω1 : Bond → Bool) (T : Tr) : ℝ :=
  (next ω1 T).elim (f ω1 T) (fun e => p * f ω1 (T ++ [(e, true)]) +
    (1 - p) * f ω1 (T ++ [(e, false)]))

theorem stepF_ofReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (Bond → Bool) → Tr → ℝ)
    (hf : ∀ ω1 T, 0 ≤ f ω1 T) (ω1 : Bond → Bool) (T : Tr) :
    stepF next p (fun ω1 T => ENNReal.ofReal (f ω1 T)) ω1 T =
      ENNReal.ofReal (stepR next p f ω1 T) := by
  unfold stepF stepR
  cases next ω1 T with
  | none => rfl
  | some e =>
    simp only [Option.elim_some]
    rw [ENNReal.ofReal_add (mul_nonneg hp0 (hf _ _)) (mul_nonneg (sub_nonneg.2 hp1) (hf _ _)),
      ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul (sub_nonneg.2 hp1)]

variable {next}

theorem measurableSet_next_eq (hnext : ∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e})
    (T : Tr) (o : Option Bond) : MeasurableSet {ω : Bond → Bool | next ω T = o} := by
  cases o with
  | some e => exact hnext T e
  | none =>
    have : {ω : Bond → Bool | next ω T = none} = (⋃ e, {ω : Bond → Bool | next ω T = some e})ᶜ := by
      ext ω
      cases h : next ω T <;> simp [h]
    rw [this]
    exact (MeasurableSet.iUnion fun e => hnext T e).compl

theorem measurable_comp_runF (hnext : ∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e})
    {F : (Bond → Bool) → Tr → ℝ≥0∞} (hF : ∀ T, Measurable fun ω1 => F ω1 T) (n : ℕ) :
    Measurable fun ω : Om => F ω.1 (runF next ω n) := by
  classical
  have h : (fun ω : Om => F ω.1 (runF next ω n)) = fun ω =>
      ∑' T : Tr, {ω : Om | runF next ω n = T}.indicator (fun ω => F ω.1 T) ω := by
    funext ω
    rw [tsum_eq_single (runF next ω n)]
    · simp
    · intro T hT
      simp [Ne.symm hT]
  rw [h]
  exact Measurable.tsum fun T =>
    ((hF T).comp measurable_fst).indicator (measurableSet_runF next hnext n T)

/-- One exploration step averages a function of the state against the test outcome. -/
theorem lintegral_step (P : Measure Om) [IsFiniteMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnext : ∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e})
    (hfac : ∀ (T : Tr) (e : Bond) (i : ℕ) (A : Set (Bond → Bool)), MeasurableSet A →
      P ({ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e} ∩ {ω | ω.2 e = true}) =
        ENNReal.ofReal p * P {ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e})
    (F : (Bond → Bool) → Tr → ℝ≥0∞) (hF : ∀ T, Measurable fun ω1 => F ω1 T) (n : ℕ) :
    ∫⁻ ω, F ω.1 (runF next ω (n + 1)) ∂P = ∫⁻ ω, stepF next p F ω.1 (runF next ω n) ∂P := by
  classical
  let s : Tr × Option Bond → Set Om := fun q => {ω | runF next ω n = q.1 ∧ next ω.1 q.1 = q.2}
  have hsm : ∀ q, MeasurableSet (s q) := fun q =>
    (measurableSet_runF next hnext n q.1).inter
      (measurable_fst (measurableSet_next_eq hnext q.1 q.2))
  have hsd : Pairwise (Function.onFun Disjoint s) := by
    intro q q' hqq'
    refine Set.disjoint_left.mpr fun ω h1 h2 => hqq' ?_
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    have h : q.1 = q'.1 := h11.symm.trans h21
    refine Prod.ext h (h12.symm.trans ?_)
    rw [h]
    exact h22
  have hsU : (⋃ q, s q) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(runF next ω n, next ω.1 (runF next ω n)), rfl, rfl⟩
  have hdecomp : ∀ f : Om → ℝ≥0∞, ∫⁻ ω, f ω ∂P = ∑' q, ∫⁻ ω in s q, f ω ∂P := fun f => by
    rw [← lintegral_iUnion hsm hsd, hsU, Measure.restrict_univ]
  rw [hdecomp, hdecomp]
  refine tsum_congr fun q => ?_
  obtain ⟨T, o⟩ := q
  cases o with
  | none =>
    refine setLIntegral_congr_fun (hsm _) fun ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    simp only [runF_succ, stp, stepF, h1]
    simp only at h2
    rw [h2]
    rfl
  | some e =>
    let S : Set Om := s (T, some e)
    let t : Set Om := {ω | ω.2 e = true}
    have hS : MeasurableSet S := hsm _
    have ht : MeasurableSet t := by
      change MeasurableSet ((fun ω : Om => ω.2 e) ⁻¹' {true})
      exact (measurable_pi_apply e |>.comp measurable_snd) (MeasurableSet.singleton true)
    let ν : Measure (Bond → Bool) := (P.restrict S).map Prod.fst
    have hνt : (P.restrict (S ∩ t)).map Prod.fst = ENNReal.ofReal p • ν := by
      ext A hA
      rw [Measure.map_apply measurable_fst hA, smul_apply,
        Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
        Measure.restrict_apply (measurable_fst hA), smul_eq_mul]
      have e1 : Prod.fst ⁻¹' A ∩ (S ∩ t) =
          {ω : Om | ω.1 ∈ A ∧ runF next ω n = T ∧ next ω.1 T = some e} ∩ {ω | ω.2 e = true} := by
        ext ω
        simp only [S, s, t, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        tauto
      have e2 : Prod.fst ⁻¹' A ∩ S =
          {ω : Om | ω.1 ∈ A ∧ runF next ω n = T ∧ next ω.1 T = some e} := by
        ext ω
        simp only [S, s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [e1, e2]
      exact hfac T e n A hA
    have hνf : (P.restrict (S \ t)).map Prod.fst = ENNReal.ofReal (1 - p) • ν := by
      ext A hA
      have hsum : ((P.restrict (S ∩ t)).map Prod.fst) A + ((P.restrict (S \ t)).map Prod.fst) A =
          ν A := by
        rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
          Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
          Measure.restrict_apply (measurable_fst hA), Measure.restrict_apply (measurable_fst hA),
          ← Set.inter_assoc, ← Set.inter_sdiff_assoc]
        exact measure_inter_add_sdiff _ ht
      rw [hνt, smul_apply, smul_eq_mul, add_comm] at hsum
      have hfin : ENNReal.ofReal p * ν A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      rw [smul_apply, smul_eq_mul, ENNReal.eq_sub_of_add_eq hfin hsum]
      refine (ENNReal.eq_sub_of_add_eq hfin ?_).symm
      rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel,
        ENNReal.ofReal_one, one_mul]
    have hmapF : ∀ (R : Set Om) (T' : Tr), ∫⁻ ω in R, F ω.1 T' ∂P =
        ∫⁻ x, F x T' ∂((P.restrict R).map Prod.fst) := fun R T' =>
      (lintegral_map (hF T') measurable_fst).symm
    rw [← lintegral_inter_add_sdiff _ S ht]
    have hL1 : ∫⁻ ω in S ∩ t, F ω.1 (runF next ω (n + 1)) ∂P =
        ∫⁻ ω in S ∩ t, F ω.1 (T ++ [(e, true)]) ∂P := by
      refine setLIntegral_congr_fun (hS.inter ht) fun ω hω => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      simp only at h2
      simp only [t, Set.mem_ofPred_eq] at h3
      simp only [runF_succ, stp, h1, h2, Option.elim_some, h3]
    have hL2 : ∫⁻ ω in S \ t, F ω.1 (runF next ω (n + 1)) ∂P =
        ∫⁻ ω in S \ t, F ω.1 (T ++ [(e, false)]) ∂P := by
      refine setLIntegral_congr_fun (hS.diff ht) fun ω hω => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      simp only at h2
      simp only [t, Set.mem_ofPred_eq, Bool.not_eq_true] at h3
      simp only [runF_succ, stp, h1, h2, Option.elim_some, h3]
    have hR : ∫⁻ ω in S, stepF next p F ω.1 (runF next ω n) ∂P =
        ∫⁻ ω in S, (ENNReal.ofReal p * F ω.1 (T ++ [(e, true)]) +
          ENNReal.ofReal (1 - p) * F ω.1 (T ++ [(e, false)])) ∂P := by
      refine setLIntegral_congr_fun hS fun ω hω => ?_
      obtain ⟨h1, h2⟩ := hω
      simp only at h2
      simp only [stepF, h1, h2, Option.elim_some]
    have hm : ∀ T' : Tr, Measurable fun ω : Om => F ω.1 T' := fun T' =>
      (hF T').comp measurable_fst
    rw [hL1, hL2, hR, lintegral_add_left ((hm _).const_mul _),
      lintegral_const_mul _ (hm _), lintegral_const_mul _ (hm _), hmapF, hmapF, hmapF, hmapF, hνt, hνf,
      lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Equal increments give equal means along the exploration. -/
theorem lintegral_eq_of_step (P : Measure Om) [IsFiniteMeasure P] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hnext : ∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e})
    (hfac : ∀ (T : Tr) (e : Bond) (i : ℕ) (A : Set (Bond → Bool)), MeasurableSet A →
      P ({ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e} ∩ {ω | ω.2 e = true}) =
        ENNReal.ofReal p * P {ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e})
    (f g k : (Bond → Bool) → Tr → ℝ) (hf0 : ∀ ω1 T, 0 ≤ f ω1 T) (hg0 : ∀ ω1 T, 0 ≤ g ω1 T)
    (hk0 : ∀ ω1 T, 0 ≤ k ω1 T) (hfm : ∀ T, Measurable fun ω1 => f ω1 T)
    (hgm : ∀ T, Measurable fun ω1 => g ω1 T)
    (hfs : ∀ ω1 T, stepR next p f ω1 T = f ω1 T + k ω1 T)
    (hgs : ∀ ω1 T, stepR next p g ω1 T = g ω1 T + k ω1 T) (h0 : ∀ ω1, f ω1 [] = g ω1 [])
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (f ω.1 (runF next ω n)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (g ω.1 (runF next ω n)) ∂P := by
  induction n with
  | zero =>
    refine lintegral_congr fun ω => ?_
    change ENNReal.ofReal (f ω.1 []) = ENNReal.ofReal (g ω.1 [])
    rw [h0]
  | succ n ih =>
    have key : ∀ h : (Bond → Bool) → Tr → ℝ, (∀ ω1 T, 0 ≤ h ω1 T) →
        (∀ T, Measurable fun ω1 => h ω1 T) →
        (∀ ω1 T, stepR next p h ω1 T = h ω1 T + k ω1 T) →
        ∫⁻ ω, ENNReal.ofReal (h ω.1 (runF next ω (n + 1))) ∂P =
          ∫⁻ ω, ENNReal.ofReal (h ω.1 (runF next ω n)) ∂P +
            ∫⁻ ω, ENNReal.ofReal (k ω.1 (runF next ω n)) ∂P := by
      intro h hh0 hhm hhs
      have hm : ∀ T, Measurable fun ω1 => ENNReal.ofReal (h ω1 T) := fun T =>
        ENNReal.measurable_ofReal.comp (hhm T)
      rw [lintegral_step P hp0 hp1 hnext hfac (fun ω1 T => ENNReal.ofReal (h ω1 T)) hm n,
        ← lintegral_add_left (measurable_comp_runF hnext hm n)]
      refine lintegral_congr fun ω => ?_
      rw [stepF_ofReal next hp0 hp1 h hh0, hhs, ENNReal.ofReal_add (hh0 _ _) (hk0 _ _)]
    rw [key f hf0 hfm hfs, key g hg0 hgm hgs, ih]

theorem runF_stable {ω : Om} {N₀ : ℕ} (h : next ω.1 (runF next ω N₀) = none) {m : ℕ}
    (hm : N₀ ≤ m) : runF next ω m = runF next ω N₀ := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [runF_succ, ih]; simp [stp, h]

variable (next) in
theorem sum_eq_pSum (ω : Om) (n : ℕ) :
    ∑ i ∈ Finset.range n, p * (next ω.1 (runF next ω i)).elim 0 (fun _ => (1 : ℝ)) *
      vS ω.1 (runF next ω i) = pSum vS p ω.1 (runF next ω n) := by
  induction n with
  | zero => simp [runF, pSum, sumT_nil]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, runF_succ]
    unfold stp
    cases hn : next ω.1 (runF next ω n) with
    | none => simp
    | some e => simp [pSum_snoc]

variable (next) in
theorem sum_eq_sSum (ω : Om) (n : ℕ) :
    ∑ i ∈ Finset.range n, (next ω.1 (runF next ω i)).elim 0
      (fun e => if ω.2 e then (1 : ℝ) else 0) * vS ω.1 (runF next ω i) =
      sSum vS ω.1 (runF next ω n) := by
  induction n with
  | zero => simp [runF, sSum, sumT_nil]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, runF_succ]
    unfold stp
    cases hn : next ω.1 (runF next ω n) with
    | none => simp
    | some e => simp [sSum_snoc, outc]

theorem sSum_le_of_stop {vS : (Bond → Bool) → Tr → ℝ} (hv0 : ∀ ω1 T, 0 ≤ vS ω1 T) {ω : Om}
    {N₀ : ℕ} (h : next ω.1 (runF next ω N₀) = none) (N : ℕ) :
    sSum vS ω.1 (runF next ω N) ≤ sSum vS ω.1 (runF next ω N₀) := by
  rcases le_total N N₀ with hN | hN
  · rw [← sum_eq_sSum next, ← sum_eq_sSum next]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun i _ _ => ?_
    refine mul_nonneg ?_ (hv0 _ _)
    cases next ω.1 (runF next ω i) with
    | none => simp
    | some e => simp only [Option.elim_some]; split_ifs <;> norm_num
  · rw [runF_stable h hN]

/-! ### The tail bound for the exploration -/

theorem measurable_pSum {vS : (Bond → Bool) → Tr → ℝ} (hvm : ∀ T, Measurable fun ω1 => vS ω1 T)
    (p : ℝ) (T : Tr) : Measurable fun ω1 => pSum vS p ω1 T := by
  unfold pSum sumT
  exact Finset.measurable_sum _ fun k _ => (hvm _).const_mul p

theorem measurable_sSum {vS : (Bond → Bool) → Tr → ℝ} (hvm : ∀ T, Measurable fun ω1 => vS ω1 T)
    (T : Tr) : Measurable fun ω1 => sSum vS ω1 T := by
  unfold sSum sumT
  exact Finset.measurable_sum _ fun k _ => (hvm _).const_mul _

theorem measurable_rProd {vS : (Bond → Bool) → Tr → ℝ} (hvm : ∀ T, Measurable fun ω1 => vS ω1 T)
    (p : ℝ) (T : Tr) : Measurable fun ω1 => rProd vS p ω1 T := by
  unfold rProd prodT
  refine Finset.measurable_prod _ fun k _ => ?_
  refine Measurable.ite (measurableSet_le measurable_const (measurable_pSum hvm p _)) ?_
    measurable_const
  unfold rat
  exact (measurable_const.sub (((hvm _).const_mul _).div_const 2)).div
    (measurable_const.sub (((hvm _).const_mul _).div_const 2))

/-- The tail of `P/2 - S`: the restarted comparison product has mean `P(P ≥ 1) ≤ 𝔼 P = 𝔼 S`, and it is
at least `exp (u - 1)` where `P/2 - S > u ≥ 1`. -/
theorem tail_core (P : Measure Om) [IsFiniteMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnext : ∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e})
    (hfac : ∀ (T : Tr) (e : Bond) (i : ℕ) (A : Set (Bond → Bool)), MeasurableSet A →
      P ({ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e} ∩ {ω | ω.2 e = true}) =
        ENNReal.ofReal p * P {ω : Om | ω.1 ∈ A ∧ runF next ω i = T ∧ next ω.1 T = some e})
    {vS : (Bond → Bool) → Tr → ℝ} (hvm : ∀ T, Measurable fun ω1 => vS ω1 T)
    (hv0 : ∀ ω1 T, 0 ≤ vS ω1 T) (hv1 : ∀ ω1 T, vS ω1 T ≤ 1) (u : ℝ) (hu : 1 ≤ u) (N : ℕ) :
    P {ω : Om | u < pSum vS p ω.1 (runF next ω N) / 2 - sSum vS ω.1 (runF next ω N)} ≤
      ENNReal.ofReal (Real.exp (1 - u)) *
        ∫⁻ ω, ENNReal.ofReal (sSum vS ω.1 (runF next ω N)) ∂P := by
  classical
  have hPm := measurable_pSum hvm p
  have hRm := measurable_rProd hvm p
  have hpv0 : ∀ ω1 T, 0 ≤ p * vS ω1 T := fun ω1 T => mul_nonneg hp0 (hv0 ω1 T)
  have hP0 : ∀ ω1 T, 0 ≤ pSum vS p ω1 T := fun ω1 T => by
    unfold pSum sumT
    exact Finset.sum_nonneg fun _ _ => hpv0 _ _
  let k1 : (Bond → Bool) → Tr → ℝ := fun ω1 T => (next ω1 T).elim 0 (fun _ => p * vS ω1 T)
  let Ψ : (Bond → Bool) → Tr → ℝ := fun ω1 T =>
    if 1 ≤ pSum vS p ω1 T then rProd vS p ω1 T else 0
  let I : (Bond → Bool) → Tr → ℝ := fun ω1 T => if 1 ≤ pSum vS p ω1 T then 1 else 0
  let J : (Bond → Bool) → Tr → ℝ := fun ω1 T => (next ω1 T).elim 0
    (fun _ => if pSum vS p ω1 T < 1 ∧ 1 ≤ pSum vS p ω1 T + p * vS ω1 T then 1 else 0)
  have hk10 : ∀ ω1 T, 0 ≤ k1 ω1 T := fun ω1 T => by
    simp only [k1]
    cases next ω1 T with
    | none => simp
    | some e => exact hpv0 _ _
  have hΨ0 : ∀ ω1 T, 0 ≤ Ψ ω1 T := fun ω1 T => by
    simp only [Ψ]
    split_ifs
    · exact rProd_nonneg hv0 hv1 hp1 ω1 T
    · exact le_rfl
  have hI0 : ∀ ω1 T, 0 ≤ I ω1 T := fun ω1 T => by
    simp only [I]
    split_ifs <;> norm_num
  have hJ0 : ∀ ω1 T, 0 ≤ J ω1 T := fun ω1 T => by
    simp only [J]
    cases next ω1 T with
    | none => simp
    | some e => simp only [Option.elim_some]; split_ifs <;> norm_num
  have hΨm : ∀ T, Measurable fun ω1 => Ψ ω1 T := fun T =>
    Measurable.ite (measurableSet_le measurable_const (hPm T)) (hRm T) measurable_const
  have hIm : ∀ T, Measurable fun ω1 => I ω1 T := fun T =>
    Measurable.ite (measurableSet_le measurable_const (hPm T)) measurable_const measurable_const
  -- `𝔼 P = 𝔼 S`
  have hPS := lintegral_eq_of_step P hp0 hp1 hnext hfac (pSum vS p) (sSum vS) k1 hP0
    (sSum_nonneg hv0) hk10 hPm (measurable_sSum hvm)
    (fun ω1 T => by
      unfold stepR
      simp only [k1]
      cases next ω1 T with
      | none => simp
      | some e => simp only [Option.elim_some, pSum_snoc]; ring)
    (fun ω1 T => by
      unfold stepR
      simp only [k1]
      cases next ω1 T with
      | none => simp
      | some e => simp only [Option.elim_some, sSum_snoc, outc]; simp; ring)
    (fun ω1 => by simp [pSum, sSum, sumT_nil]) N
  -- `𝔼 Ψ = P(P ≥ 1)`
  have hΨI := lintegral_eq_of_step P hp0 hp1 hnext hfac Ψ I J hΨ0 hI0 hJ0 hΨm hIm
    (fun ω1 T => by
      unfold stepR
      simp only [Ψ, J]
      cases next ω1 T with
      | none => simp
      | some e =>
        simp only [Option.elim_some, pSum_snoc, rProd_snoc]
        have hpv := hpv0 ω1 T
        by_cases h1 : 1 ≤ pSum vS p ω1 T
        · have h2 : 1 ≤ pSum vS p ω1 T + p * vS ω1 T := by linarith
          have hmix := rat_mix (hv0 ω1 T) (hv1 ω1 T) hp1
          simp only [h1, h2, ↓reduceIte, not_lt.2 h1, false_and]
          simp only [outc, Option.elim_some, ↓reduceIte, Bool.false_eq_true]
          linear_combination rProd vS p ω1 T * hmix
        · have hR := (rProd_claim hv0 hv1 hp0 hp1 ω1 T).1 (lt_of_not_ge h1)
          simp only [h1, ↓reduceIte, lt_of_not_ge h1, true_and, hR, mul_one]
          split_ifs <;> ring)
    (fun ω1 T => by
      unfold stepR
      simp only [I, J]
      cases next ω1 T with
      | none => simp
      | some e =>
        simp only [Option.elim_some, pSum_snoc]
        have hpv := hpv0 ω1 T
        by_cases h1 : 1 ≤ pSum vS p ω1 T
        · have h2 : 1 ≤ pSum vS p ω1 T + p * vS ω1 T := by linarith
          simp only [h1, h2, ↓reduceIte, not_lt.2 h1, false_and]
          ring
        · simp only [h1, ↓reduceIte, lt_of_not_ge h1, true_and]
          split_ifs <;> ring)
    (fun ω1 => by
      have : ¬ (1 ≤ pSum vS p ω1 []) := by simp [pSum, sumT_nil]
      simp only [Ψ, I, this, ↓reduceIte]) N
  have hΨm' : Measurable fun ω : Om =>
      ENNReal.ofReal (Real.exp (1 - u)) * ENNReal.ofReal (Ψ ω.1 (runF next ω N)) :=
    (measurable_comp_runF hnext (F := fun ω1 T => ENNReal.ofReal (Ψ ω1 T))
      (fun T => ENNReal.measurable_ofReal.comp (hΨm T)) N).const_mul _
  have hsub : {ω : Om | u < pSum vS p ω.1 (runF next ω N) / 2 - sSum vS ω.1 (runF next ω N)} ⊆
      {ω | 1 ≤ ENNReal.ofReal (Real.exp (1 - u)) * ENNReal.ofReal (Ψ ω.1 (runF next ω N))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hS := sSum_nonneg hv0 ω.1 (runF next ω N)
    have h1 : 1 ≤ pSum vS p ω.1 (runF next ω N) := by linarith
    have hR := (rProd_claim hv0 hv1 hp0 hp1 ω.1 (runF next ω N)).2 h1
    simp only [Ψ, h1, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.one_le_ofReal]
    calc (1 : ℝ) ≤ Real.exp (1 - u) * Real.exp (pSum vS p ω.1 (runF next ω N) / 2 -
          sSum vS ω.1 (runF next ω N) - 1) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
  calc P {ω : Om | u < pSum vS p ω.1 (runF next ω N) / 2 - sSum vS ω.1 (runF next ω N)}
      ≤ P {ω | 1 ≤ ENNReal.ofReal (Real.exp (1 - u)) * ENNReal.ofReal (Ψ ω.1 (runF next ω N))} :=
        measure_mono hsub
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (1 - u)) * ENNReal.ofReal (Ψ ω.1 (runF next ω N)) ∂P := by
        have := mul_meas_ge_le_lintegral₀ (μ := P) hΨm'.aemeasurable 1
        rwa [one_mul] at this
    _ = ENNReal.ofReal (Real.exp (1 - u)) * ∫⁻ ω, ENNReal.ofReal (I ω.1 (runF next ω N)) ∂P := by
        rw [lintegral_const_mul _ (measurable_comp_runF hnext (F := fun ω1 T => ENNReal.ofReal (Ψ ω1 T))
          (fun T => ENNReal.measurable_ofReal.comp (hΨm T)) N), hΨI]
    _ ≤ ENNReal.ofReal (Real.exp (1 - u)) *
          ∫⁻ ω, ENNReal.ofReal (pSum vS p ω.1 (runF next ω N)) ∂P := by
        refine mul_le_mul_right (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) _
        simp only [I]
        split_ifs with h
        · exact h
        · exact hP0 _ _
    _ = _ := by rw [hPS]

end Auxiliary2455

end Z6
