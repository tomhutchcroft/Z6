/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Window/ExplorationBridge.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Window/ExplorationScoreProof.lean (perclib_research)
  Author: Yujin H. Kim.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import PercLib.Probability.Exploration.Transcript

/-! # Derivative of a bounded exploration transcript -/

public section

open MeasureTheory UnitAddTorus Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private noncomputable def aux19Mass (L : ℕ) (b : ℝ) (q : Bond × Bool) : ℝ :=
  if q.2 then 1 - Real.exp (-(b * bondRate L q.1))
  else Real.exp (-(b * bondRate L q.1))

private noncomputable def aux19Prob (L : ℕ) (b : ℝ) (T : List (Bond × Bool)) : ℝ :=
  (T.map (aux19Mass L b)).prod

private noncomputable def aux19Score (L : ℕ) (b : ℝ) (T : List (Bond × Bool)) : ℝ :=
  (T.map fun p => if p.2 then bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
      (1 - Real.exp (-(b * bondRate L p.1))) else -bondRate L p.1).sum

private def aux19Run (next : List (Bond × Bool) → Option Bond) (ω : Bond → Bool) :
    ℕ → List (Bond × Bool) → List (Bond × Bool)
  | 0, T => T
  | n + 1, T =>
      (next T).elim T fun e => aux19Run next ω n (T ++ [(e, ω e)])

private def aux19Leaves (next : List (Bond × Bool) → Option Bond) :
    ℕ → List (Bond × Bool) → Finset (List (Bond × Bool))
  | 0, T => {T}
  | n + 1, T =>
      (next T).elim {T} fun e =>
        aux19Leaves next n (T ++ [(e, true)]) ∪ aux19Leaves next n (T ++ [(e, false)])

private inductive aux19Reach (next : List (Bond × Bool) → Option Bond) :
    List (Bond × Bool) → Prop
  | nil : aux19Reach next []
  | step {T : List (Bond × Bool)} {e : Bond} (bit : Bool) :
      aux19Reach next T → next T = some e → aux19Reach next (T ++ [(e, bit)])

private def aux19Consistent (T : List (Bond × Bool)) : Set (Bond → Bool) :=
  {ω | ∀ q ∈ T, ω q.1 = q.2}

private theorem aux19Run_eq_iter (next : List (Bond × Bool) → Option Bond)
    (ω : Bond → Bool) (n : ℕ) (T : List (Bond × Bool)) :
    aux19Run next ω n T =
      (fun S : List (Bond × Bool) => (next S).elim S fun e => S ++ [(e, ω e)])^[n] T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    simp only [aux19Run, Function.iterate_succ_apply]
    cases h : next T with
    | none =>
      simpa [h] using (Function.iterate_fixed (f := fun S : List (Bond × Bool) =>
        (next S).elim S fun e => S ++ [(e, ω e)]) (by simp [h]) n).symm
    | some e => simpa [h] using ih (T ++ [(e, ω e)])

private theorem aux19Reach_nodup (next : List (Bond × Bool) → Option Bond)
    (fresh : ∀ T, aux19Reach next T → ∀ e, next T = some e → e ∉ T.map Prod.fst)
    {T : List (Bond × Bool)} (hT : aux19Reach next T) : (T.map Prod.fst).Nodup := by
  induction hT with
  | nil => simp
  | @step T e bit hT he ih =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨ih, by simp, by
      intro x hx y hy hxy
      have hye : y = e := by simpa using hy
      have hxe : x = e := hxy.trans hye
      exact (fresh _ hT e he) (hxe ▸ hx)⟩

private theorem aux19Consistent_image (T : List (Bond × Bool)) :
    openSetEquiv Bond '' aux19Consistent T =
      {S : Set Bond | ∀ i : Fin T.length, T[i].1 ∈ S ↔ T[i].2 = true} := by
  ext S
  obtain ⟨ω, rfl⟩ := (openSetEquiv Bond).surjective S
  rw [mem_image_openSetEquiv]
  simp only [aux19Consistent, Set.mem_ofPred_eq]
  constructor
  · intro h i
    rw [mem_openSetEquiv]
    have hi : T[i] ∈ T := List.getElem_mem i.isLt
    rw [h _ hi]
  · intro h q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    have hi := h i
    rw [mem_openSetEquiv] at hi
    cases hb : ω T[i].1 <;> cases ht : T[i].2 <;> simp_all

private theorem aux19Consistent_real (L : ℕ) (β : ℝ≥0) (T : List (Bond × Bool))
    (hnd : (T.map Prod.fst).Nodup) :
    (percolationMeasure L β).real (aux19Consistent T) = aux19Prob L β T := by
  classical
  have hinj : Function.Injective (fun i : Fin T.length => T[i].1) := by
    intro i j hij
    let i' : Fin (T.map Prod.fst).length := ⟨i, by simp⟩
    let j' : Fin (T.map Prod.fst).length := ⟨j, by simp⟩
    have h : (T.map Prod.fst).get i' = (T.map Prod.fst).get j' := by
      simpa [i', j'] using hij
    exact Fin.ext (by simpa [i', j'] using congrArg Fin.val (hnd.injective_get h))
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi_real, Measure.real,
    aux19Consistent_image, PercLib.Probability.prodBernoulli_transcript
      (percolationProfile L β) (fun i : Fin T.length => T[i].1) hinj
      (fun i => T[i].2)]
  rw [ENNReal.toReal_prod]
  unfold aux19Prob
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.getElem_fin]
  by_cases hb : T[i.val].2 = true
  · simp only [hb, ↓reduceIte]
    simp [aux19Mass, hb, coe_percolationProfile]
  · have hf : T[i.val].2 = false := Bool.eq_false_iff.mpr hb
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    simp [aux19Mass, hf, unitInterval.coe_symm_eq, coe_percolationProfile]

private theorem aux19Run_succ_empty (next : List (Bond × Bool) → Option Bond)
    (ω : Bond → Bool) (n : ℕ) :
    aux19Run next ω (n + 1) [] =
      (next (aux19Run next ω n [])).elim (aux19Run next ω n [])
        fun e => aux19Run next ω n [] ++ [(e, ω e)] := by
  rw [aux19Run_eq_iter, Function.iterate_succ_apply', ← aux19Run_eq_iter]

private theorem aux19Consistent_append (T : List (Bond × Bool)) (e : Bond) (bit : Bool) :
    aux19Consistent (T ++ [(e, bit)]) = aux19Consistent T ∩ {ω | ω e = bit} := by
  ext ω
  simp [aux19Consistent, List.mem_append, or_imp, forall_and]

private theorem aux19Run_consistent (next : List (Bond × Bool) → Option Bond)
    (ω : Bond → Bool) (n : ℕ) (T : List (Bond × Bool))
    (hT : ω ∈ aux19Consistent T) : ω ∈ aux19Consistent (aux19Run next ω n T) := by
  induction n generalizing T with
  | zero => exact hT
  | succ n ih =>
    cases he : next T with
    | none => simpa [aux19Run, he] using hT
    | some e =>
      simpa [aux19Run, he] using ih (T ++ [(e, ω e)]) (by
        rw [aux19Consistent_append]
        exact ⟨hT, rfl⟩)

private theorem aux19Run_of_consistent (next : List (Bond × Bool) → Option Bond)
    {T : List (Bond × Bool)} (hT : aux19Reach next T)
    {ω : Bond → Bool} (hω : ω ∈ aux19Consistent T) :
    aux19Run next ω T.length [] = T := by
  induction hT with
  | nil => rfl
  | @step T e bit hT he ih =>
    rw [aux19Consistent_append] at hω
    have hb : ω e = bit := hω.2
    simp [List.length_append, aux19Run_succ_empty, ih hω.1, he, hb]

private theorem aux19Reach_realizable (next : List (Bond × Bool) → Option Bond)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    {T : List (Bond × Bool)} (hT : aux19Reach next T) :
    ∃ ω : Bond → Bool, aux19Run next ω T.length [] = T := by
  classical
  induction hT with
  | nil => exact ⟨fun _ => false, rfl⟩
  | @step T e bit hT he ih =>
    obtain ⟨ω, hω⟩ := ih
    have hfresh : e ∉ T.map Prod.fst := by
      simpa [hω] using freshRun ω T.length e (by simpa [hω] using he)
    let η := Function.update ω e bit
    have hagree : ∀ q ∈ T, η q.1 = ω q.1 := by
      intro q hq
      have hne : q.1 ≠ e := by
        intro h
        exact hfresh (h ▸ List.mem_map_of_mem hq)
      simp [η, Function.update_of_ne hne]
    have hcons : ω ∈ aux19Consistent T := by
      rw [← hω]
      exact aux19Run_consistent next ω T.length [] (by simp [aux19Consistent])
    have hconsη : η ∈ aux19Consistent (T ++ [(e, bit)]) := by
      rw [aux19Consistent_append]
      exact ⟨fun q hq => (hagree q hq).trans (hcons q hq), by simp [η]⟩
    refine ⟨η, ?_⟩
    exact aux19Run_of_consistent next (aux19Reach.step bit hT he) hconsη

private theorem aux19Fresh_reach (next : List (Bond × Bool) → Option Bond)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    (T : List (Bond × Bool)) (hT : aux19Reach next T) (e : Bond)
    (he : next T = some e) : e ∉ T.map Prod.fst := by
  obtain ⟨ω, hω⟩ := aux19Reach_realizable next freshRun hT
  simpa [hω] using freshRun ω T.length e (by simpa [hω] using he)

private theorem aux19Consistent_measurable (T : List (Bond × Bool)) :
    MeasurableSet (aux19Consistent T) := by
  classical
  apply measurableSet_of_dependsOn (T.map Prod.fst).toFinset
  intro ω η hagree
  constructor <;> intro h q hq
  · rw [← hagree q.1 (by exact List.mem_toFinset.mpr (List.mem_map_of_mem hq))]
    exact h q hq
  · rw [hagree q.1 (by exact List.mem_toFinset.mpr (List.mem_map_of_mem hq))]
    exact h q hq

private theorem aux19Consistent_measure (L : ℕ) (β : ℝ≥0) (T : List (Bond × Bool))
    (hnd : (T.map Prod.fst).Nodup) :
    percolationMeasure L β (aux19Consistent T) = ENNReal.ofReal (aux19Prob L β T) := by
  rw [← aux19Consistent_real L β T hnd, Measure.real]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private theorem aux19Leaves_prefix (next : List (Bond × Bool) → Option Bond)
    {n : ℕ} {T U : List (Bond × Bool)}
    (hU : U ∈ aux19Leaves next n T) : T <+: U := by
  induction n generalizing T U with
  | zero =>
    have : U = T := by simpa [aux19Leaves] using hU
    exact this ▸ List.prefix_refl T
  | succ n ih =>
    cases he : next T with
    | none =>
      have : U = T := by simpa [aux19Leaves, he] using hU
      exact this ▸ List.prefix_refl T
    | some e =>
      simp only [aux19Leaves, he, Option.elim_some, Finset.mem_union] at hU
      rcases hU with hU | hU
      · exact (List.prefix_append _ _).trans (ih hU)
      · exact (List.prefix_append _ _).trans (ih hU)

private theorem aux19Leaves_disjoint (next : List (Bond × Bool) → Option Bond)
    (n : ℕ) (T : List (Bond × Bool)) (e : Bond) :
    Disjoint (aux19Leaves next n (T ++ [(e, true)]))
      (aux19Leaves next n (T ++ [(e, false)])) := by
  rw [Finset.disjoint_left]
  intro U h₁ h₂
  have p₁ := aux19Leaves_prefix next h₁
  have p₂ := aux19Leaves_prefix next h₂
  rw [List.prefix_iff_eq_take] at p₁ p₂
  simp only [List.length_append, List.length_singleton] at p₁ p₂
  have h := p₁.trans p₂.symm
  simp at h

private theorem aux19Lintegral_run (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    (Y : List (Bond × Bool) → ℝ≥0∞) (n : ℕ) :
    ∀ T, aux19Reach next T →
      ∫⁻ ω in aux19Consistent T, Y (aux19Run next ω n T) ∂percolationMeasure L β =
        ∑ U ∈ aux19Leaves next n T, ENNReal.ofReal (aux19Prob L β U) * Y U := by
  classical
  induction n with
  | zero =>
    intro T hT
    simp only [aux19Run, aux19Leaves, Finset.sum_singleton]
    rw [setLIntegral_const, aux19Consistent_measure L β T
      (aux19Reach_nodup next (aux19Fresh_reach next freshRun) hT)]
    exact mul_comm _ _
  | succ n ih =>
    intro T hT
    cases he : next T with
    | none =>
      simp only [aux19Run, aux19Leaves, he, Option.elim_none, Finset.sum_singleton]
      rw [setLIntegral_const, aux19Consistent_measure L β T
        (aux19Reach_nodup next (aux19Fresh_reach next freshRun) hT)]
      exact mul_comm _ _
    | some e =>
      have hc : aux19Consistent T =
          aux19Consistent (T ++ [(e, true)]) ∪ aux19Consistent (T ++ [(e, false)]) := by
        ext ω
        simp only [aux19Consistent_append, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        cases h : ω e <;> simp
      have hd : Disjoint (aux19Consistent (T ++ [(e, true)]))
          (aux19Consistent (T ++ [(e, false)])) := by
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        rw [aux19Consistent_append] at h₁ h₂
        simp_all
      have ht : ∫⁻ ω in aux19Consistent (T ++ [(e, true)]),
          Y (aux19Run next ω (n + 1) T) ∂percolationMeasure L β =
          ∫⁻ ω in aux19Consistent (T ++ [(e, true)]),
            Y (aux19Run next ω n (T ++ [(e, true)])) ∂percolationMeasure L β := by
        refine setLIntegral_congr_fun (aux19Consistent_measurable _) fun ω hω => ?_
        have hb : ω e = true := by
          rw [aux19Consistent_append] at hω
          exact hω.2
        simp [aux19Run, he, hb]
      have hf : ∫⁻ ω in aux19Consistent (T ++ [(e, false)]),
          Y (aux19Run next ω (n + 1) T) ∂percolationMeasure L β =
          ∫⁻ ω in aux19Consistent (T ++ [(e, false)]),
            Y (aux19Run next ω n (T ++ [(e, false)])) ∂percolationMeasure L β := by
        refine setLIntegral_congr_fun (aux19Consistent_measurable _) fun ω hω => ?_
        have hb : ω e = false := by
          rw [aux19Consistent_append] at hω
          exact hω.2
        simp [aux19Run, he, hb]
      rw [hc, lintegral_union (aux19Consistent_measurable _) hd, ht, hf,
        ih _ (aux19Reach.step true hT he), ih _ (aux19Reach.step false hT he)]
      simp only [aux19Leaves, he, Option.elim_some]
      rw [Finset.sum_union (aux19Leaves_disjoint next n T e)]

private theorem aux19Lintegral_run_empty (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    (Y : List (Bond × Bool) → ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω, Y (aux19Run next ω n []) ∂percolationMeasure L β =
      ∑ U ∈ aux19Leaves next n [], ENNReal.ofReal (aux19Prob L β U) * Y U := by
  have h : aux19Consistent ([] : List (Bond × Bool)) = Set.univ := by
    ext ω
    simp [aux19Consistent]
  have h0 := aux19Lintegral_run L β next freshRun Y n [] aux19Reach.nil
  rwa [h, Measure.restrict_univ] at h0

private theorem aux19Prob_nonneg (L : ℕ) (β : ℝ≥0) (T : List (Bond × Bool)) :
    0 ≤ aux19Prob L β T := by
  unfold aux19Prob
  apply List.prod_nonneg
  intro x hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  unfold aux19Mass
  split_ifs
  · have h := (percolationProfile L β q.1).property.1
    rw [coe_percolationProfile] at h
    simpa only [neg_mul] using h
  · exact (Real.exp_pos _).le

private theorem aux19Integrable_run (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (Y : List (Bond × Bool) → ℝ) (n : ℕ) (T : List (Bond × Bool)) :
    Integrable (fun ω => Y (aux19Run next ω n T)) (percolationMeasure L β) := by
  induction n generalizing T with
  | zero => simp [aux19Run]
  | succ n ih =>
    cases he : next T with
    | none => simp [aux19Run, he]
    | some e =>
      let E : Set (Bond → Bool) := {ω | ω e = true}
      have hm : MeasurableSet E := by
        apply measurableSet_of_dependsOn ({e} : Finset Bond)
        intro ω η hagree
        change (ω e = true) ↔ (η e = true)
        rw [hagree e (by simp)]
      have h := Integrable.piecewise hm.nullMeasurableSet
        (ih (T ++ [(e, true)])).integrableOn
        (ih (T ++ [(e, false)])).integrableOn
      convert h using 1
      funext ω
      cases hb : ω e <;> simp [aux19Run, he, E, piecewise, hb]

private theorem aux19Integral_eq (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    (Y : List (Bond × Bool) → ℝ) (n : ℕ) :
    (∫ ω, Y (aux19Run next ω n []) ∂percolationMeasure L β) =
      ∑ T ∈ aux19Leaves next n [], aux19Prob L β T * Y T := by
  have hI := aux19Integrable_run L β next Y n []
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI]
  have hp := aux19Lintegral_run_empty L β next freshRun
    (fun T => (Y T).toNNReal) n
  have hn := aux19Lintegral_run_empty L β next freshRun
    (fun T => (-Y T).toNNReal) n
  change (∫⁻ ω, ((Y (aux19Run next ω n [])).toNNReal : ℝ≥0∞)
      ∂percolationMeasure L β).toReal -
      (∫⁻ ω, ((-Y (aux19Run next ω n [])).toNNReal : ℝ≥0∞)
      ∂percolationMeasure L β).toReal = _
  rw [hp, hn]
  rw [ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top),
    ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (aux19Prob_nonneg L β T)]
  simp only [ENNReal.coe_toReal, ← mul_sub]
  congr 1
  by_cases h : 0 ≤ Y T
  · simp [Real.toNNReal_of_nonpos (neg_nonpos.mpr h), Real.coe_toNNReal _ h]
  · have hn := (lt_of_not_ge h).le
    simp [Real.toNNReal_of_nonpos hn, Real.coe_toNNReal _ (neg_nonneg.mpr hn)]

private theorem aux19BondRate_nonneg (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change 0 ≤ interaction L (y - x)
    unfold interaction
    split_ifs <;> positivity

private noncomputable def aux19Increment (L : ℕ) (b : ℝ) (q : Bond × Bool) : ℝ :=
  if q.2 then bondRate L q.1 * Real.exp (-(b * bondRate L q.1)) /
    (1 - Real.exp (-(b * bondRate L q.1))) else -bondRate L q.1

private theorem aux19OpenMass_pos (L : ℕ) {β : ℝ} (hβ : 0 < β) (e : Bond)
    (hj : bondRate L e ≠ 0) :
    0 < 1 - Real.exp (-(β * bondRate L e)) := by
  have hr : 0 < bondRate L e := lt_of_le_of_ne (aux19BondRate_nonneg L e) (Ne.symm hj)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hr)))

private theorem aux19Mass_true_mul_score (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (e : Bond) :
    aux19Mass L β (e, true) * aux19Increment L β (e, true) =
      bondRate L e * Real.exp (-(β * bondRate L e)) := by
  by_cases hj : bondRate L e = 0
  · simp [aux19Mass, aux19Increment, hj]
  · have hp := (aux19OpenMass_pos L hβ e hj).ne'
    simp only [aux19Mass, aux19Increment, ↓reduceIte]
    field_simp [hp]

private theorem aux19Mass_deriv (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (q : Bond × Bool) :
    HasDerivAt (fun b => aux19Mass L b q)
      (aux19Mass L β q * aux19Increment L β q) β := by
  rcases q with ⟨e, bit⟩
  let j := bondRate L e
  have he : HasDerivAt (fun b => Real.exp (-(b * j)))
      (Real.exp (-(β * j)) * -j) β := by
    simpa only [id_eq, Pi.neg_apply, one_mul] using
      ((((hasDerivAt_id β).mul_const j).neg).exp)
  cases bit
  · simpa [aux19Mass, aux19Increment, j, mul_comm] using he
  · rw [show aux19Mass L β (e, true) * aux19Increment L β (e, true) =
        j * Real.exp (-(β * j)) from by
        simpa [j] using aux19Mass_true_mul_score L hβ e]
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun b => Real.exp (-(b * j))) _ β
    simpa [mul_comm] using (hasDerivAt_const β (1 : ℝ)).sub he

private theorem aux19Prob_deriv (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (T : List (Bond × Bool)) :
    HasDerivAt (fun b => aux19Prob L b T)
      (aux19Prob L β T * aux19Score L β T) β := by
  induction T with
  | nil => simpa [aux19Prob, aux19Score] using hasDerivAt_const β (1 : ℝ)
  | cons q T ih =>
    have h := (aux19Mass_deriv L hβ q).mul ih
    apply h.congr_deriv
    simp only [aux19Prob, aux19Score, List.map_cons, List.prod_cons, List.sum_cons]
    dsimp only [aux19Increment]
    ring

private theorem aux19Expect_deriv (L : ℕ)
    (next : List (Bond × Bool) → Option Bond) (n : ℕ)
    (Y : List (Bond × Bool) → ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b => ∑ T ∈ aux19Leaves next n [], aux19Prob L b T * Y T)
      (∑ T ∈ aux19Leaves next n [], aux19Prob L β T * (Y T * aux19Score L β T)) β := by
  have h := HasDerivAt.fun_sum (u := aux19Leaves next n [])
    (fun T _ => (aux19Prob_deriv L hβ T).mul_const (Y T))
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro T _
  ring

private theorem aux19Integral_deriv (L : ℕ)
    (next : List (Bond × Bool) → Option Bond) (n : ℕ)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    (Y : List (Bond × Bool) → ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ =>
        ∫ ω, Y (aux19Run next ω n []) ∂percolationMeasure L b.toNNReal)
      (∫ ω, Y (aux19Run next ω n []) * aux19Score L β (aux19Run next ω n [])
        ∂percolationMeasure L β.toNNReal) β := by
  have hEq (b : ℝ) (hb : 0 ≤ b) (f : List (Bond × Bool) → ℝ) :
      (∫ ω, f (aux19Run next ω n []) ∂percolationMeasure L b.toNNReal) =
        ∑ T ∈ aux19Leaves next n [], aux19Prob L b T * f T := by
    simpa only [Real.coe_toNNReal _ hb] using
      aux19Integral_eq L b.toNNReal next freshRun f n
  have h := aux19Expect_deriv L next n Y hβ
  have hscore := hEq β hβ.le (fun T => Y T * aux19Score L β T)
  rw [← hscore] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hβ] with b hb
  exact hEq b hb.le Y

private theorem aux19Integral_score_zero (L : ℕ)
    (next : List (Bond × Bool) → Option Bond) (n : ℕ)
    (freshRun : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst)
    {β : ℝ} (hβ : 0 < β) :
    (∫ ω, aux19Score L β (aux19Run next ω n [])
      ∂percolationMeasure L β.toNNReal) = 0 := by
  have h := aux19Integral_deriv L next n freshRun (fun _ => 1) hβ
  have hc : (fun b : ℝ =>
      ∫ ω, (1 : ℝ) ∂percolationMeasure L b.toNNReal) = fun _ => 1 := by
    funext b
    simp
  rw [hc] at h
  have hz := h.deriv
  simpa using hz.symm

/-- **Score formula.** An exploration from the root `r` is a fixed (`β`-independent) query rule
`next`: from the transcript so far (list of queried bonds with their states) it stops (`none`) or
queries a bond. Suppose it stops within `N` queries, queries each bond at most once, and always
queries a bond from a discovered to an undiscovered vertex (discovered: `r` and the endpoints of
the open queried bonds). For a bounded function `Y` of the transcript and `β > 0`, `∂_β 𝔼_β Y =
𝔼_β[Y 𝒮]` and `𝔼_β 𝒮 = 0`, with `𝒮 = ∑_(e queried)[J(e)e^(-βJ(e))/(1 - e^(-βJ(e))) 1(e open) -
J(e) 1(e closed)]`. -/
theorem exploration_score_derivative (L : ℕ) (r : Fin 6 → ℤ)
    (next : List (Bond × Bool) → Option Bond) (N : ℕ) (Y : List (Bond × Bool) → ℝ) :
    let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
      (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
    let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
      insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
    let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
      (T.map fun p => if p.2 = true then
          bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
            (1 - Real.exp (-(b * bondRate L p.1)))
        else -bondRate L p.1).sum
    (∀ ω, next (run ω N) = none) →
    (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
    (∀ ω m e, next (run ω m) = some e →
      ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
    (∃ C, ∀ T, |Y T| ≤ C) →
    ∀ β : ℝ, 0 < β →
      HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
        (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
      ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 := by
  intro run disc score hstop hfresh hdisc hY β hβ
  have hr (ω : Bond → Bool) (m : ℕ) : run ω m = aux19Run next ω m [] := by
    simpa only [run] using (aux19Run_eq_iter next ω m []).symm
  have hs (b : ℝ) (T : List (Bond × Bool)) : score b T = aux19Score L b T := rfl
  have hfresh' : ∀ ω m e, next (aux19Run next ω m []) = some e →
      e ∉ (aux19Run next ω m []).map Prod.fst := by
    intro ω m e he
    have he' : next (run ω m) = some e := by simpa only [hr] using he
    simpa only [hr] using hfresh ω m e he'
  constructor
  · simpa only [hr, hs] using aux19Integral_deriv L next N hfresh' Y hβ
  · simpa only [hr, hs] using aux19Integral_score_zero L next N hfresh' hβ

end Z6

end
