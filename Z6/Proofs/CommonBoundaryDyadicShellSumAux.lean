module

public import Mathlib
public import Z6.Defs.Sec3
import Z6.Evolution.ExplorationScoreVariance
import Z6.Evolution.ScoreDerivative
import Z6.Foundations.FlowVariables
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Small middle clusters for the common-boundary shell sum

The capped cluster-volume expectation grows at rate at most twice the square root of its cutoff on
the intensity interval.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary104

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Transcript := List (Bond × Bool)

/-! ### The stopped exploration -/

private def discovered (u : Site) (T : Transcript) : Set Site :=
  insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private theorem discovered_nil (u : Site) : discovered u [] = {u} := by
  ext x
  simp [discovered]

private theorem discovered_append (u : Site) (T : Transcript) (e : Bond) (b : Bool) :
    discovered u (T ++ [(e, b)]) =
      if b = true then discovered u T ∪ {x | x ∈ e.1} else discovered u T := by
  ext x
  cases b <;> simp [discovered, or_and_right, exists_or, or_assoc]

private theorem discovered_finite (u : Site) (T : Transcript) : (discovered u T).Finite := by
  classical
  induction T using List.reverseRecOn with
  | nil => rw [discovered_nil]; exact finite_singleton _
  | append_singleton T p ih =>
    rcases p with ⟨e, b⟩
    rw [discovered_append]
    split_ifs
    · have h : (↑e.1.toFinset : Set Site) = {x | x ∈ e.1} := by
        ext x
        exact Sym2.mem_toFinset
      exact ih.union (h ▸ e.1.toFinset.finite_toSet)
    · exact ih

private def eligible (L : ℕ) (U : Finset Site) (D : Set Site) (T : Transcript) (e : Bond) : Prop :=
  0 < bondRate L e ∧ e ∉ T.map Prod.fst ∧
    (∀ x ∈ e.1, x ∉ U) ∧ ∃ a ∈ D, ∃ b ∉ D, e.1 = s(a, b)

private noncomputable def nextBond (L : ℕ) (U : Finset Site) (u : Site) (k : ℕ)
    (T : Transcript) : Option Bond := by
  classical
  exact if (discovered u T).ncard ≤ k then
    if h : ∃ e, eligible L U (discovered u T) T e then some (Classical.choose h) else none
  else none

private theorem nextBond_some {L : ℕ} {U : Finset Site} {u : Site} {k : ℕ}
    {T : Transcript} {e : Bond} (h : nextBond L U u k T = some e) :
    (discovered u T).ncard ≤ k ∧ eligible L U (discovered u T) T e := by
  classical
  unfold nextBond at h
  split at h
  · rename_i hk
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      exact ⟨hk, Classical.choose_spec he⟩
    · contradiction
  · contradiction

private theorem no_eligible_of_stop {L : ℕ} {U : Finset Site} {u : Site} {k : ℕ}
    {T : Transcript} (h : nextBond L U u k T = none) (hk : (discovered u T).ncard ≤ k)
    {e : Bond} (he : eligible L U (discovered u T) T e) : False := by
  classical
  simp [nextBond, hk, show ∃ e, eligible L U (discovered u T) T e from ⟨e, he⟩] at h

private abbrev run (next : Transcript → Option Bond) (ω : Config) : ℕ → Transcript :=
  Auxiliary218.runF (fun _ => next) ((fun _ => false), ω)

private theorem run_eq_iter (next : Transcript → Option Bond) (ω : Config) (n : ℕ) :
    run next ω n = (fun T : Transcript => (next T).elim T fun e => T ++ [(e, ω e)])^[n] [] :=
  rfl

private theorem run_succ (next : Transcript → Option Bond) (ω : Config) (n : ℕ) :
    run next ω (n + 1) =
      (next (run next ω n)).elim (run next ω n) (fun e => run next ω n ++ [(e, ω e)]) :=
  Auxiliary218.runF_succ (fun _ => next) _ n

private theorem closeAt_eq_of_avoids {U : Finset Site} (ω : Config) (e : Bond)
    (h : ∀ x ∈ e.1, x ∉ U) : closeAt U ω e = ω e := by
  classical
  simp [closeAt, show ¬ (∃ a ∈ U, a ∈ e.1) from fun ⟨a, ha, hae⟩ => h a hae ha]

private theorem avoids_of_closeAt_true {U : Finset Site} {ω : Config} {e : Bond}
    (h : closeAt U ω e = true) : ∀ x ∈ e.1, x ∉ U := by
  classical
  intro x hxe hxU
  simp [closeAt, show ∃ a ∈ U, a ∈ e.1 from ⟨x, hxU, hxe⟩] at h

private theorem discovered_append_frontier {u a b : Site} {T : Transcript} {e : Bond}
    (he : e.1 = s(a, b)) (ha : a ∈ discovered u T) :
    discovered u (T ++ [(e, true)]) = insert b (discovered u T) := by
  rw [discovered_append, ite_eq_left rfl]
  ext x
  simp only [mem_union, mem_insert_iff, mem_ofPred_eq, he, Sym2.mem_iff]
  constructor
  · rintro (hx | rfl | rfl)
    · exact Or.inr hx
    · exact Or.inr ha
    · exact Or.inl rfl
  · rintro (rfl | hx)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl hx

private theorem rate_range {L : ℕ} {a b : Site} {e : Bond}
    (he : e.1 = s(a, b)) (hr : 0 < bondRate L e) (i : Fin 6) :
    |b i - a i| ≤ (L : ℤ) := by
  rw [bondRate_eq, he, Sym2.lift_mk] at hr
  change 0 < interaction L (b - a) at hr
  rw [interaction_eq_ite] at hr
  split at hr
  · rename_i h
    exact h.2 i
  · exact (lt_irrefl _ hr).elim

private theorem discovered_range (L : ℕ) (U : Finset Site) (u : Site) (k : ℕ)
    (ω : Config) (n : ℕ) :
    ∀ x ∈ discovered u (run (nextBond L U u k) ω n), ∀ i : Fin 6,
      |x i - u i| ≤ ((discovered u (run (nextBond L U u k) ω n)).ncard : ℤ) * L := by
  let next := nextBond L U u k
  change ∀ x ∈ discovered u (run next ω n), ∀ i : Fin 6,
    |x i - u i| ≤ ((discovered u (run next ω n)).ncard : ℤ) * L
  induction n with
  | zero =>
    change ∀ x ∈ discovered u [], ∀ i : Fin 6, |x i - u i| ≤ ((discovered u []).ncard : ℤ) * L
    rw [discovered_nil]
    rintro x hx i
    have hx' : x = u := hx
    subst x
    simp
  | succ n ih =>
    rw [run_succ]
    cases he : next (run next ω n) with
    | none => exact ih
    | some e =>
      rcases (nextBond_some he).2 with ⟨hr, -, -, a, ha, b, hb, heb⟩
      cases ho : ω e with
      | false =>
        simp only [Option.elim_some, discovered_append, Bool.false_eq_true, ite_false, ho]
        exact ih
      | true =>
        simp only [Option.elim_some, ho, discovered_append_frontier heb ha]
        rw [ncard_insert_of_notMem hb (discovered_finite _ _), Int.natCast_add, Int.natCast_one,
          add_mul, one_mul]
        intro x hx i
        rcases mem_insert_iff.1 hx with hx | hx
        · subst x
          have h := abs_add_le (b i - a i) (a i - u i)
          rw [sub_add_sub_cancel] at h
          exact h.trans (add_le_add (rate_range heb hr i) (ih a ha i)) |>.trans_eq (add_comm _ _)
        · exact (ih x hx i).trans (le_add_of_nonneg_right (Int.natCast_nonneg L))

private theorem run_stopped (L : ℕ) (U : Finset Site) (u : Site) (k : ℕ) :
    ∃ N, ∀ ω, nextBond L U u k (run (nextBond L U u k) ω N) = none := by
  classical
  let next := nextBond L U u k
  let rad : ℤ := (k : ℤ) * L
  let B : Set Site := Icc (fun i => u i - rad) (fun i => u i + rad)
  have hF := Auxiliary218.finite_bonds L (Set.finite_Icc (fun i => u i - rad) (fun i => u i + rad))
  let F := hF.toFinset
  have hmem (ω : Config) (n : ℕ) (e : Bond) (he : next (run next ω n) = some e) : e ∈ F := by
    obtain ⟨hk, hr, -, -, a, ha, b, -, heb⟩ := nextBond_some he
    refine hF.mem_toFinset.2 ⟨hr, a, heb ▸ ?_, ?_⟩
    · exact Sym2.mem_mk_left a b
    · change a ∈ B
      have ha' (i : Fin 6) : |a i - u i| ≤ rad :=
        (discovered_range L U u k ω n a ha i).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Int.natCast_nonneg L))
      exact ⟨fun i => by have hi := (abs_le.1 (ha' i)).1; change u i - rad ≤ a i; omega,
        fun i => by have hi := (abs_le.1 (ha' i)).2; change a i ≤ u i + rad; omega⟩
  refine ⟨F.card, fun ω => ?_⟩
  by_contra hcontinue
  have hnone (n : ℕ) (h : next (run next ω n) = none) : ∀ m, n ≤ m →
      next (run next ω m) = none := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => rw [run_succ, ih]; exact ih
  have hprefix (n : ℕ) (hn : n ≤ F.card + 1) :
      let T := (run next ω n).map Prod.fst
      T.length = n ∧ T.Nodup ∧ ∀ e ∈ T, e ∈ F := by
    induction n with
    | zero => simp [run, Auxiliary218.runF]
    | succ n ih =>
      have hn' : n ≤ F.card := by omega
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (fun h => hcontinue (hnone n h _ hn'))
      obtain ⟨hlen, hnodup, hall⟩ := ih (by omega)
      have hfresh := (nextBond_some he).2.2.1
      simp only [run_succ, he, Option.elim_some, List.map_append, List.map_cons, List.map_nil]
      refine ⟨by simp [hlen], ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, by simp, fun b hb c hc => ?_⟩
        obtain rfl := List.mem_singleton.1 hc
        rintro rfl
        exact hfresh hb
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hall _ hb
        · rw [List.mem_singleton.1 hb]
          exact hmem ω n e he
  obtain ⟨hlen, hnodup, hall⟩ := hprefix (F.card + 1) le_rfl
  have hcard := Finset.card_le_card (s := ((run next ω (F.card + 1)).map Prod.fst).toFinset)
    (t := F) (fun _ h => hall _ (List.mem_toFinset.1 h))
  rw [List.toFinset_card_of_nodup hnodup, hlen] at hcard
  omega

private theorem discovered_subset (L : ℕ) (U : Finset Site) (u : Site) (hu : u ∉ U)
    (k : ℕ) (ω : Config) (n : ℕ) :
    discovered u (run (nextBond L U u k) (closeAt U ω) n) ⊆ clusterOff U ω u := by
  rw [clusterOff_of_notMem hu]
  induction n with
  | zero =>
    change discovered u [] ⊆ cluster (closeAt U ω) u
    rw [discovered_nil]
    exact singleton_subset_iff.2 Relation.ReflTransGen.refl
  | succ n ih =>
    rw [run_succ]
    cases he : nextBond L U u k (run (nextBond L U u k) (closeAt U ω) n) with
    | none => exact ih
    | some e =>
      rcases (nextBond_some he).2 with ⟨-, -, -, a, ha, b, -, hab⟩
      cases ho : closeAt U ω e with
      | false =>
        simpa only [Option.elim_some, ho, discovered_append, Bool.false_eq_true, ite_false] using ih
      | true =>
        simp only [Option.elim_some, ho, discovered_append_frontier hab ha]
        exact insert_subset (Auxiliary218.mem_cluster_of_bond e hab (ih ha) ho) ih

private theorem discovered_eq_of_stop {L : ℕ} {U : Finset Site} {u : Site} (hu : u ∉ U)
    {k N : ℕ} {ω : Config} (hsupp : ∀ e, ω e = true → 0 < bondRate L e)
    (hstop : nextBond L U u k (run (nextBond L U u k) (closeAt U ω) N) = none)
    (hk : (discovered u (run (nextBond L U u k) (closeAt U ω) N)).ncard ≤ k) :
    discovered u (run (nextBond L U u k) (closeAt U ω) N) = clusterOff U ω u := by
  apply Subset.antisymm (discovered_subset L U u hu k ω N)
  rw [clusterOff_of_notMem hu]
  intro x hx
  by_contra hxD
  obtain ⟨a, ha, b, hb, hab, ho⟩ := Auxiliary218.exists_exit (mem_insert u _) hx hxD
  let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
  change closeAt U ω e = true at ho
  have hU := avoids_of_closeAt_true ho
  have hr : 0 < bondRate L e := hsupp e ((closeAt_eq_of_avoids ω e hU).symm.trans ho)
  refine no_eligible_of_stop hstop hk (e := e) ⟨hr, ?_, hU, a, ha, b, hb, rfl⟩
  intro heT
  obtain ⟨p, hp, hp'⟩ := List.mem_map.1 heT
  have hbit := Auxiliary218.runF_snd (fun _ => nextBond L U u k) ((fun _ => false), closeAt U ω) N p hp
  change p.1 = e at hp'
  change closeAt U ω p.1 = p.2 at hbit
  rw [hp', ho] at hbit
  exact hb (Or.inr ⟨p, hp, hbit.symm, by rw [hp']; exact Sym2.mem_mk_right a b⟩)

private theorem ae_positive_rate (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L b, ∀ e : Bond, ω e = true → 0 < bondRate L e := by
  apply ae_all_iff.2
  intro e
  by_cases hr : 0 < bondRate L e
  · exact Eventually.of_forall fun _ _ => hr
  · have hm : percolationMeasure L b {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero hr]
      simp
    exact (measure_eq_zero_iff_ae_notMem.1 hm).mono fun _ h ho => (h ho).elim

private theorem measurable_run_apply {V : Type*} [MeasurableSpace V]
    (next : Transcript → Option Bond) (N : ℕ) (f : Transcript → V) :
    Measurable fun ω => f (run next ω N) := by
  intro S _
  have he : (fun ω => f (run next ω N)) ⁻¹' S =
      ⋃ T : {T : Transcript // f T ∈ S}, {ω | run next ω N = T.1} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨T, hT, he⟩ => he.symm ▸ hT⟩
  rw [he]
  refine MeasurableSet.iUnion fun T => ?_
  have hm := Auxiliary218.measurableSet_runF (fun _ => next) (fun _ _ => MeasurableSet.const _) N T.1
  exact (measurable_const.prodMk measurable_id) hm

private theorem finite_range_run (next : Transcript → Option Bond) (N : ℕ) :
    (range fun ω => run next ω N).Finite := by
  induction N with
  | zero =>
    change (range fun _ : Config => ([] : Transcript)).Finite
    rw [range_const]
    exact finite_singleton _
  | succ n ih =>
    let step (b : Bool) (T : Transcript) :=
      (next T).elim T fun e => T ++ [(e, b)]
    refine ((ih.image (step false)).union (ih.image (step true))).subset ?_
    rintro _ ⟨ω, rfl⟩
    change run next ω (n + 1) ∈ _
    rw [run_succ]
    cases h : next (run next ω n) with
    | none =>
      exact Or.inl ⟨run next ω n, mem_range_self ω, by simp [step, h]⟩
    | some e =>
      cases hbit : ω e with
      | false => exact Or.inl ⟨run next ω n, mem_range_self ω, by simp [step, h, hbit]⟩
      | true => exact Or.inr ⟨run next ω n, mem_range_self ω, by simp [step, h, hbit]⟩

private theorem integrable_run_apply (μ : Measure Config) [IsFiniteMeasure μ]
    (next : Transcript → Option Bond) (N : ℕ) (f : Transcript → ℝ) :
    Integrable (fun ω => f (run next ω N)) μ := by
  obtain ⟨C, hC⟩ := ((finite_range_run next N).image fun T => ‖f T‖).bddAbove
  exact (integrable_const C).mono' (measurable_run_apply next N f).aestronglyMeasurable
    (Eventually.of_forall fun ω => hC ⟨run next ω N, mem_range_self ω, rfl⟩)

private noncomputable def transcriptScore (L : ℕ) (b : ℝ) (T : Transcript) : ℝ :=
  (T.map fun p => if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1).sum

private theorem capped_expectation_growth (L : ℕ) (R a b : ℝ) (hR : 0 < R)
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (next : Transcript → Option Bond) (N : ℕ)
    (hstop : ∀ ω, next (run next ω N) = none)
    (hfresh : ∀ ω n e, next (run next ω n) = some e → e ∉ (run next ω n).map Prod.fst)
    (hcross : ∀ ω n e, next (run next ω n) = some e →
      ∃ u v, e.1 = s(u, v) ∧ u ∈ discovered 0 (run next ω n) ∧ v ∉ discovered 0 (run next ω n))
    (hsize : ∀ ω, ((discovered 0 (run next ω N)).ncard : ℝ) ≤ R) :
    let F (t : ℝ) :=
      ∫ ω, ((discovered 0 (run next ω N)).ncard : ℝ) ∂percolationMeasure L t.toNNReal
    F b ≤ Real.exp (2 * Real.sqrt R * (b - a)) * F a := by
  intro F
  let v (T : Transcript) := ((discovered 0 T).ncard : ℝ)
  let Y (T : Transcript) := min (v T) R
  have hY : ∃ C, ∀ T, |Y T| ≤ C := ⟨R, fun T => by
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) hR.le)]
    exact min_le_right _ _⟩
  have hy (ω : Config) : Y (run next ω N) = v (run next ω N) := min_eq_left (hsize ω)
  let k := Real.sqrt R
  have hk : 0 < k := Real.sqrt_pos.2 hR
  have hksq : k ^ 2 = R := Real.sq_sqrt hR.le
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt F (∫ ω, v (run next ω N) * transcriptScore L t (run next ω N)
        ∂percolationMeasure L t.toNNReal) t ∧
      (∫ ω, v (run next ω N) * transcriptScore L t (run next ω N)
        ∂percolationMeasure L t.toNNReal) ≤ (2 * k) * F t := by
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) (ha.trans ht.1)
    have hder' := (exploration_score_derivative L 0 next N Y hstop hfresh hcross hY t htpos).1
    simp only [run_eq_iter] at hy
    refine ⟨?_, ?_⟩
    · simpa only [F, v, run_eq_iter, transcriptScore, hy] using hder'
    let μ := percolationMeasure L t.toNNReal
    let W (ω : Config) := v (run next ω N)
    let S (ω : Config) := transcriptScore L t (run next ω N)
    have hvar := exploration_score_variance_of_inputs exploration_score_derivative
      L 0 next N hstop hfresh hcross t htpos
    have hWint : Integrable W μ := integrable_run_apply μ next N v
    have hWSint : Integrable (fun ω => W ω * S ω) μ :=
      integrable_run_apply μ next N (fun T => v T * transcriptScore L t T)
    have hSint : Integrable (fun ω => S ω ^ 2) μ :=
      integrable_run_apply μ next N (fun T => transcriptScore L t T ^ 2)
    have htinv : 1 / t ≤ 2 := (div_le_iff₀ htpos).2 (by linarith [ht.1])
    rw [one_div] at htinv
    have hvar' : (∫ ω, S ω ^ 2 ∂μ) ≤ 4 * F t := by
      change (∫ ω, S ω ^ 2 ∂μ) ≤ t⁻¹ ^ 2 * ∫ ω, W ω - 1 ∂μ at hvar
      have hmono : (∫ ω, W ω - 1 ∂μ) ≤ F t :=
        integral_mono (hWint.sub (integrable_const _)) hWint (fun _ => sub_le_self _ zero_le_one)
      refine hvar.trans ((mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans ?_)
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => Nat.cast_nonneg _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr htinv) (show 0 ≤ t⁻¹ + 2 by positivity)]
    calc
      _ ≤ ∫ ω, k * W ω + (k / 4) * S ω ^ 2 ∂μ := by
        apply integral_mono hWSint ((hWint.const_mul k).add (hSint.const_mul (k / 4)))
        intro ω
        change W ω * S ω ≤ k * W ω + (k / 4) * S ω ^ 2
        have hw : 0 ≤ W ω := Nat.cast_nonneg _
        have hwr : W ω ≤ R := hsize ω
        have h₁ := mul_nonneg hw (sq_nonneg (S ω - 2 * k))
        have h₂ := mul_nonneg (sub_nonneg.mpr hwr) (sq_nonneg (S ω))
        rw [← hksq] at h₂
        apply le_of_mul_le_mul_left _ hk
        · nlinarith only [h₁, h₂]
      _ = k * F t + (k / 4) * ∫ ω, S ω ^ 2 ∂μ := by
        rw [integral_add (hWint.const_mul k) (hSint.const_mul (k / 4)), integral_const_mul,
          integral_const_mul]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hvar' (show 0 ≤ k / 4 by positivity)]
  let g (t : ℝ) := F t * Real.exp (-(2 * k) * (t - a))
  have hg (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt g
        (((∫ ω, v (run next ω N) * transcriptScore L t (run next ω N)
          ∂percolationMeasure L t.toNNReal) - (2 * k) * F t) *
          Real.exp (-(2 * k) * (t - a))) t := by
    convert (hder t ht).1.mul (((hasDerivAt_id t).sub_const a).const_mul (-(2 * k))).exp using 1
    · funext x
      rfl
    · simp only [id_eq, mul_one]
      ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hder t (interior_subset ht)).2)
      (Real.exp_nonneg _))
  have h := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change _ * Real.exp (-(2 * k) * (b - a)) ≤ _ * Real.exp (-(2 * k) * (a - a)) at h
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at h
  simpa only [mul_comm (F a)] using (div_le_iff₀ (Real.exp_pos _)).mp h

theorem small_middle_cutoff {L : ℕ} {a b : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (ha : 1 / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hgap : ((b : ℝ) - a) * Real.sqrt R ≤ 1)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L b (fun C => if (C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0) ≤
      ENNReal.ofReal (Real.exp 2 * (chiReal L a / chiReal L b)) := by
  let m := max 1 ⌊R⌋₊
  let k := m - 1
  have hm : 1 ≤ m := le_max_left _ _
  have hmk : k + 1 = m := Nat.sub_add_cancel hm
  let next := nextBond L ∅ (0 : Site) k
  obtain ⟨N, hstop⟩ := run_stopped L ∅ (0 : Site) k
  let V (ω : Config) := discovered 0 (run next ω N)
  let F (t : ℝ) := ∫ ω, ((V ω).ncard : ℝ) ∂percolationMeasure L t.toNNReal
  have hVle (ω : Config) : (V ω).ncard ≤ m := by
    have H (n : ℕ) : (discovered 0 (run next ω n)).ncard ≤ m := by
      induction n with
      | zero => simpa [run, Auxiliary218.runF, discovered] using hm
      | succ n ih =>
        rw [run_succ]
        cases h : next (run next ω n) with
        | none => exact ih
        | some e =>
          obtain ⟨hn, -, -, -, u, hu, v, hv, he⟩ := nextBond_some h
          cases ho : ω e with
          | false => simpa only [Option.elim_some, ho, discovered_append, Bool.false_eq_true, ite_false] using ih
          | true =>
            rw [Option.elim_some, ho, discovered_append_frontier he hu,
              Set.ncard_insert_of_notMem hv (discovered_finite _ _)]
            exact hmk ▸ Nat.add_le_add_right hn 1
    exact H N
  have hclose (ω : Config) : closeAt (∅ : Finset Site) ω = ω := by
    funext e
    simp [closeAt]
  have hsub (ω : Config) : V ω ⊆ cluster ω 0 := by
    simpa only [V, next, hclose, Auxiliary83.clusterOff_empty] using
      discovered_subset L ∅ (0 : Site) (by simp) k ω N
  have htest (ω : Config) (hω : ∀ e, ω e = true → 0 < bondRate L e)
      (hsmall : (cluster ω 0).encard ≤ (m : ℕ∞)) :
      ENNReal.ofReal ((V ω).ncard : ℝ) = ((cluster ω 0).encard : ℝ≥0∞) := by
    have hfin := (Set.encard_le_coe_iff_finite_ncard_le.mp hsmall).1
    by_cases hV : (V ω).ncard ≤ k
    · have hs : V ω = cluster ω 0 := by
        simpa only [hclose, Auxiliary83.clusterOff_empty] using
          (discovered_eq_of_stop (U := ∅) (u := (0 : Site)) (by simp) hω
            (by simpa only [hclose] using hstop ω) (by simpa only [hclose] using hV))
      rw [hs, hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin]
      simp
    · have hv := hVle ω
      have heq : (V ω).ncard = m := by omega
      rw [heq, ENNReal.ofReal_natCast]
      exact le_antisymm
        (by
          have hh : (m : ℕ∞) ≤ (cluster ω 0).encard :=
            (heq ▸ Set.ncard_le_encard (V ω)).trans (Set.encard_le_encard (hsub ω))
          exact_mod_cast ENat.toENNReal_le.2 hh)
        (ENat.toENNReal_le.2 hsmall)
  have hEarlier : ENNReal.ofReal (F a) ≤ susceptibility L a := by
    have hInt := integrable_run_apply (percolationMeasure L a) next N
      (fun T => ((discovered 0 T).ncard : ℝ))
    rw [show F a = ∫ ω, ((V ω).ncard : ℝ) ∂percolationMeasure L a from
      by simp only [F, Real.toNNReal_coe],
      ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => Nat.cast_nonneg _),
      susceptibility]
    apply lintegral_mono
    intro ω
    change ENNReal.ofReal ((V ω).ncard : ℝ) ≤ _
    rw [ENNReal.ofReal_natCast]
    exact ENat.toENNReal_le.2
      ((show ((V ω).ncard : ℕ∞) ≤ (V ω).encard from Set.ncard_le_encard (V ω)).trans
        (Set.encard_le_encard (hsub ω)))
  by_cases hR1 : 1 ≤ R
  · have hmR : (m : ℝ) ≤ R := by
      dsimp only [m]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hR1 (Nat.floor_le hR)
    have hFb := capped_expectation_growth L R a b (zero_lt_one.trans_le hR1) ha
      (by exact_mod_cast hab) next N hstop (fun ω n e he => (nextBond_some he).2.2.1)
      (fun ω n e he => by
        obtain ⟨u, hu, v, hv, heq⟩ := (nextBond_some he).2.2.2.2
        exact ⟨u, v, heq, hu, hv⟩) (fun ω =>
        (show ((V ω).ncard : ℝ) ≤ m by exact_mod_cast hVle ω).trans hmR)
    have hgrowth :
        ENNReal.ofReal (F b) ≤ ENNReal.ofReal (Real.exp 2) * susceptibility L a := by
      have hFa : 0 ≤ F a := integral_nonneg fun _ => Nat.cast_nonneg _
      have hExp : Real.exp (2 * Real.sqrt R * ((b : ℝ) - a)) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith only [hgap, show 2 * Real.sqrt R * ((b : ℝ) - a) =
          2 * (((b : ℝ) - a) * Real.sqrt R) by ring])
      exact (ENNReal.ofReal_le_ofReal (hFb.trans (mul_le_mul_of_nonneg_right hExp hFa))).trans
        (by rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; gcongr)
    have hInt := integrable_run_apply (percolationMeasure L b) next N
      (fun T => ((discovered 0 T).ncard : ℝ))
    have hbound : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
          (if ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0)
          ∂percolationMeasure L b) ≤ ENNReal.ofReal (F b) := by
      rw [show F b = ∫ ω, ((V ω).ncard : ℝ) ∂percolationMeasure L b from
        by simp only [F, Real.toNNReal_coe],
        ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
      apply lintegral_mono_ae
      filter_upwards [ae_positive_rate L b] with ω hω
      split_ifs with hs
      · rw [mul_one, htest ω hω]
        have hf : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp
          (ENat.toENNReal_ne_top.mp (hs.trans_lt ENNReal.ofReal_lt_top).ne)
        rw [hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
          ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hR] at hs
        rw [hf.encard_eq_coe_toFinset_card]
        exact_mod_cast (Nat.le_floor hs).trans (le_max_right 1 ⌊R⌋₊)
      · simp
    have ha' := (ENNReal.coe_le_coe.2 hab).trans_lt hb
    have hχa : ENNReal.ofReal (chiReal L a) = susceptibility L a := by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top ha').ne]
    have hχb := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
    rw [volumeBiased, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos hχb,
      hχa, chiReal_coe L b, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne, ← mul_div_assoc]
    exact ENNReal.div_le_div_right (hbound.trans hgrowth) _
  · have hsmall (ω : Config) : ¬ ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R := by
      intro h
      have hc := Set.encard_le_encard (Set.singleton_subset_iff.2 (mem_cluster_self ω 0))
      simp only [Set.encard_singleton] at hc
      have hh : (1 : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) := by exact_mod_cast hc
      exact hR1 ((ENNReal.ofReal_le_ofReal_iff hR).mp (by simpa using hh.trans h))
    unfold volumeBiased
    simp [hsmall]

theorem log_le_power {d q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    Real.log (1 / d) ≤ q⁻¹ * d ^ (-q) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd (-q))
  rw [Real.log_rpow hd] at h
  rw [one_div, Real.log_inv, ← div_eq_inv_mul]
  apply (le_div_iff₀ hq).2
  linarith only [h]

theorem tail_le_power {G d c θ : ℝ} (hd : 0 < d) (hlog : 1 ≤ Real.log (1 / d))
    (hc : 0 < c) (hscale : c * d ^ θ ≤ G)
    (hθ : (3 / 5 : ℝ) < 399 / 400 - 1 / 5 - (2 / 3) * θ) :
    let logd := Real.log (1 / d)
    let q := (399 / 400 - 1 / 5 - (2 / 3) * θ - 3 / 5) / 4
    G ^ (-(2 / 3) : ℝ) * (d ^ (3 / 5 : ℝ)) ^ (-(1 / 3) : ℝ) *
        (d * logd ^ 2) ^ (399 / 400 : ℝ) * logd ^ 2 ≤
      (c ^ (-(2 / 3) : ℝ) * q⁻¹ ^ 4) * d ^ (3 / 5 : ℝ) := by
  intro logd q
  have hq : 0 < q := by dsimp [q]; linarith
  have hlog0 : 0 ≤ logd := zero_le_one.trans hlog
  have hG : 0 < c * d ^ θ := mul_pos hc (Real.rpow_pos_of_pos hd _)
  have hscale' := Real.rpow_le_rpow_of_nonpos hG hscale (by norm_num : (-(2 / 3) : ℝ) ≤ 0)
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le] at hscale'
  have hlogpow : (logd ^ 2) ^ (399 / 400 : ℝ) ≤ logd ^ 2 := by
    have h₁ : 1 ≤ logd ^ 2 := one_le_pow₀ hlog
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (399 / 400 : ℝ) ≤ 1)
  have H := pow_le_pow_left₀ hlog0 (log_le_power hd hq) 4
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le] at H
  rw [Nat.cast_ofNat] at H
  have he : (d ^ (3 / 5 : ℝ)) ^ (-(1 / 3) : ℝ) = d ^ (-(1 / 5) : ℝ) := by
    rw [← Real.rpow_mul hd.le]
    norm_num
  rw [he, Real.mul_rpow hd.le (sq_nonneg logd)]
  calc
    _ ≤ (c ^ (-(2 / 3) : ℝ) * d ^ (θ * -(2 / 3))) * d ^ (-(1 / 5) : ℝ) *
        (d ^ (399 / 400 : ℝ) * logd ^ 2) * logd ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hscale' (Real.rpow_nonneg hd.le _))
          (mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hd.le _))
          (by positivity) (by positivity)) (sq_nonneg _)
    _ = c ^ (-(2 / 3) : ℝ) * (d ^ (θ * -(2 / 3)) * d ^ (-(1 / 5) : ℝ) *
        d ^ (399 / 400 : ℝ)) * logd ^ 4 := by ring
    _ ≤ c ^ (-(2 / 3) : ℝ) * (d ^ (θ * -(2 / 3)) * d ^ (-(1 / 5) : ℝ) *
        d ^ (399 / 400 : ℝ)) * (q⁻¹ ^ 4 * d ^ (-q * 4)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
      rw [show c ^ (-(2 / 3) : ℝ) * (d ^ (θ * -(2 / 3)) * d ^ (-(1 / 5) : ℝ) *
          d ^ (399 / 400 : ℝ)) * (q⁻¹ ^ 4 * d ^ (-q * 4)) =
          (c ^ (-(2 / 3) : ℝ) * q⁻¹ ^ 4) *
            ((d ^ (θ * -(2 / 3)) * d ^ (-(1 / 5) : ℝ)) * d ^ (399 / 400 : ℝ) * d ^ (-q * 4)) by ring,
        ← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_add hd]
      rw [show θ * -(2 / 3) + -(1 / 5) + 399 / 400 + -q * 4 = 3 / 5 by
        dsimp only [q]; ring]

theorem dyadic_indices {d : ℝ} (hd : 0 < d) {j : ℕ}
    (hj : d ^ (3 / 5 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j / 8) :
    (j : ℝ) ≤ 2 * Real.log (1 / d) := by
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hd (3 / 5)) hj
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlog₈ : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  rw [Real.log_rpow hd, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv] at hh
  rw [one_div, Real.log_inv]
  nlinarith only [hh, hlog₈, mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))
    (sub_nonneg.mpr hlog₂)]

theorem dyadic_shell_cover {u ρ v : ℝ} (hu : 0 < u) (hρ : 0 < ρ)
    (hlo : (u * ρ) ^ 2 < v) (hhi : v ≤ (u * (1 / 8)) ^ 2) :
    ∃ j : ℕ, ρ ≤ (2 : ℝ)⁻¹ ^ j / 8 ∧
      (u * ((2 : ℝ)⁻¹ ^ j / 8)) ^ 2 / 4 < v ∧ v ≤ (u * ((2 : ℝ)⁻¹ ^ j / 8)) ^ 2 := by
  let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)).div_const 8
  have hqmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (u * a) ^ 2 ≤ (u * b) ^ 2 :=
    fun ha hab => pow_le_pow_left₀ (mul_nonneg hu.le ha) (mul_le_mul_of_nonneg_left hab hu.le) 2
  have hex : ∃ j, (u * r j) ^ 2 < v := by
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hρ)).exists
    exact ⟨j, (hqmono (hr j).le hj.le).trans_lt hlo⟩
  have hnz : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz] at h
    exact (not_lt_of_ge hhi) (by simpa [r] using h)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  have hupper : v ≤ (u * r j) ^ 2 := le_of_not_gt (Nat.find_min hex (by omega))
  have hlower := Nat.find_spec hex
  rw [hj] at hlower
  have hstep : (u * r (j + 1)) ^ 2 = (u * r j) ^ 2 / 4 := by
    dsimp [r]
    rw [pow_succ]
    ring
  rw [hstep] at hlower
  exact ⟨j, le_of_not_gt (fun h => (hupper.trans (hqmono (hr j).le h.le)).not_gt hlo),
    hlower, hupper⟩

theorem balanced_shell {G d ρ : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hlog : 1 ≤ Real.log (1 / d))
    (hρ : d ^ (3 / 5 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1 / 8) :
    let l := G ^ (1 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ)
    let t := G ^ (-(2 / 3) : ℝ) * (d ^ (3 / 5 : ℝ)) ^ (-(1 / 3) : ℝ) *
      (d * Real.log (1 / d) ^ 2) ^ (399 / 400 : ℝ)
    0 < l ∧ l ≤ ρ ∧
      (ρ / l) ^ 2 * ρ * (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ) ≤ 4 * t ∧
      l / (G * ρ ^ 2) * (6 * d) ≤ 6 * t := by
  intro l t
  have hρ0 := (Real.rpow_pos_of_pos hd (3 / 5)).trans_le hρ
  have hl : 0 < l := by dsimp [l]; positivity
  have hlρ : l ≤ ρ := by
    calc
      _ ≤ (1 : ℝ) * ρ ^ (1 : ℝ) := by
        apply mul_le_mul (Real.rpow_le_one hG.le hG1 (by norm_num))
          (Real.rpow_le_rpow_of_exponent_ge hρ0 (by linarith) (by norm_num)) (by positivity) zero_le_one
      _ = _ := by rw [Real.rpow_one, one_mul]
  let a := G ^ (-(2 / 3) : ℝ) * ρ ^ (-(1 / 3) : ℝ)
  let b := G ^ (-(2 / 3) : ℝ) * (d ^ (3 / 5 : ℝ)) ^ (-(1 / 3) : ℝ)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hρ (by norm_num)) (by positivity)
  have heq : l / (G * ρ ^ 2) = a := by
    dsimp only [l, a]
    rw [mul_div_mul_comm, ← Real.rpow_sub_one hG.ne', ← Real.rpow_sub_natCast hρ0.ne']
    norm_num
  have hcube : l ^ 3 = G * ρ ^ 5 := by
    dsimp only [l]
    rw [mul_pow, ← Real.rpow_mul_natCast hG.le, ← Real.rpow_mul_natCast hρ0.le]
    norm_num [Real.rpow_natCast]
  have hfit : (ρ / l) ^ 2 * ρ = a := by
    rw [← heq]
    field_simp [hl.ne', hG.ne', hρ0.ne']
    nlinarith only [hcube]
  have hdρ : d ≤ ρ := by
    refine le_trans ?_ hρ
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (3 / 5 : ℝ) ≤ 1)
  let logd := Real.log (1 / d)
  have hld : 0 ≤ logd := zero_le_one.trans hlog
  have hlogρ : Real.log (2 / ρ) ≤ 2 * logd := by
    have hh := Real.log_le_log (show 0 < 2 / ρ by positivity)
      (div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ) by norm_num) hd hdρ)
    rw [show 2 / d = 2 * (1 / d) by ring,
      Real.log_mul (by norm_num) (show 1 / d ≠ 0 by positivity)] at hh
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    dsimp only [logd]
    linarith
  have hlogpos : 0 ≤ Real.log (2 / ρ) := Real.log_nonneg ((le_div_iff₀ hρ0).2 (by linarith))
  have hpow : (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ) ≤
      4 * (d * logd ^ 2) ^ (399 / 400 : ℝ) := by
    have hs := pow_le_pow_left₀ hlogpos hlogρ 2
    have hm : d * Real.log (2 / ρ) ^ 2 ≤ 4 * (d * logd ^ 2) := by
      convert mul_le_mul_of_nonneg_left hs hd.le using 1
      ring
    refine (Real.rpow_le_rpow (by positivity) hm (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (399 / 400 : ℝ) ≤ 1)
  have hdp : d ≤ (d * logd ^ 2) ^ (399 / 400 : ℝ) := by
    have hm : d ≤ d * logd ^ 2 := le_mul_of_one_le_right hd.le (one_le_pow₀ hlog)
    refine (show d ≤ d ^ (399 / 400 : ℝ) by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd1
        (by norm_num : (399 / 400 : ℝ) ≤ 1)).trans (Real.rpow_le_rpow hd.le hm (by norm_num))
  refine ⟨hl, hlρ, ?_, ?_⟩
  · rw [hfit]
    exact (mul_le_mul hab hpow (by positivity) (by dsimp [b]; positivity)).trans_eq (by
      dsimp only [b, t, logd]
      ring)
  · rw [heq]
    exact (mul_le_mul hab (mul_le_mul_of_nonneg_left hdp (by norm_num)) (by positivity)
      (by dsimp [b]; positivity)).trans_eq (by dsimp only [b, t, logd]; ring)

theorem dyadic_sum_le {d B t : ℝ} {η : ℝ≥0∞} {m : ℕ → ℝ≥0∞}
    (hd : 0 < d) (_hB : 0 ≤ B) (ht : 0 ≤ t) (hlog : 1 ≤ Real.log (1 / d))
    (hm : ∀ j : ℕ, d ^ (3 / 5 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j / 8 →
      m j ≤ ENNReal.ofReal B * (η + 10 * ENNReal.ofReal t)) :
    let logd := Real.log (1 / d)
    (∑' j : ℕ, if d ^ (3 / 5 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j / 8 then m j else 0) ≤
      ENNReal.ofReal (30 * B) * (η * ENNReal.ofReal logd + ENNReal.ofReal (t * logd ^ 2)) := by
  intro logd
  let N := ⌊2 * logd⌋₊ + 1
  have hN : (N : ℝ) ≤ 3 * logd := by
    dsimp only [N]
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ 2 * logd by linarith), hlog]
  have hN' : (N : ℝ≥0∞) ≤ 3 * ENNReal.ofReal logd := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal hN
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
    apply ite_eq_right
    intro hj'
    exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (dyadic_indices hd hj')))))]
  calc
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal B * (η + 10 * ENNReal.ofReal t) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · exact hm j h
      · exact zero_le
    _ ≤ (3 * ENNReal.ofReal logd) * (ENNReal.ofReal B * (η + 10 * ENNReal.ofReal t)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_left hN' _
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 30), ENNReal.ofReal_ofNat]
      have hh : ENNReal.ofReal t * ENNReal.ofReal logd ≤ ENNReal.ofReal (t * logd ^ 2) := by
        rw [← ENNReal.ofReal_mul ht]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (logd - 1)]) ht)
      calc
        _ = ENNReal.ofReal B * (3 * (η * ENNReal.ofReal logd) +
            30 * (ENNReal.ofReal t * ENNReal.ofReal logd)) := by ring
        _ ≤ ENNReal.ofReal B * (30 * (η * ENNReal.ofReal logd) +
            30 * ENNReal.ofReal (t * logd ^ 2)) := by
          exact mul_le_mul_right (add_le_add (mul_le_mul_left (by norm_num) _) (mul_le_mul_right hh _)) _
        _ = _ := by ring

end Z6.Auxiliary104
