module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Truncated shape-score moments

A size-stopped exploration identifies every shape below the cutoff. The log-likelihood derivative
on a shape of positive probability is the mean transcript score on that shape.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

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

private theorem nextBond_none {L : ℕ} {U : Finset Site} {u : Site} {k : ℕ}
    {T : Transcript} (h : k + 1 ≤ (discovered u T).ncard) : nextBond L U u k T = none := by
  classical
  have hn : ¬ (discovered u T).ncard ≤ k := by omega
  simp [nextBond, hn]

private theorem no_eligible_of_stop {L : ℕ} {U : Finset Site} {u : Site} {k : ℕ}
    {T : Transcript} (h : nextBond L U u k T = none) (hk : (discovered u T).ncard ≤ k)
    {e : Bond} (he : eligible L U (discovered u T) T e) : False := by
  classical
  simp [nextBond, hk, show ∃ e, eligible L U (discovered u T) T e from ⟨e, he⟩] at h

private abbrev run (next : Transcript → Option Bond) (ω : Config) : ℕ → Transcript :=
  Auxiliary218.runF (fun _ => next) ((fun _ => false), ω)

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

private theorem run_closeAt (L : ℕ) (U : Finset Site) (u : Site) (k : ℕ) (ω : Config) (n : ℕ) :
    run (nextBond L U u k) (closeAt U ω) n = run (nextBond L U u k) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ih]
    cases h : nextBond L U u k (run (nextBond L U u k) ω n) with
    | none => rfl
    | some e => rw [Option.elim_some, Option.elim_some, closeAt_eq_of_avoids ω e
        (nextBond_some h).2.2.2.1]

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

/-! ### Shape events and finite transcript integrals -/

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

private def shapeEvent (U : Finset Site) (u : Site) (A : Set Site) : Set Config :=
  {ω | clusterOff U ω u = A}

private theorem shapeEvent_measurable (U : Finset Site) (u : Site) (A : Set Site) :
    MeasurableSet (shapeEvent U u A) := by
  by_cases hu : u ∈ U
  · simp only [shapeEvent, clusterOff_of_mem hu]
    exact MeasurableSet.const _
  · simp only [shapeEvent, clusterOff_of_notMem hu]
    exact measurable_clusterOff U u (measurableSet_singleton A)

private theorem shapeEvent_ae (L : ℕ) (U : Finset Site) (u : Site) (hu : u ∉ U)
    (k N : ℕ) (hstop : ∀ ω, nextBond L U u k (run (nextBond L U u k) ω N) = none)
    (A : Finset Site) (hA : A.card ≤ k) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L b, ω ∈ shapeEvent U u A ↔
      discovered u (run (nextBond L U u k) ω N) = (↑A : Set Site) := by
  filter_upwards [ae_positive_rate L b] with ω hsupp
  rw [← run_closeAt L U u k ω N]
  have hsub := discovered_subset L U u hu k ω N
  have hcomplete (hc : (discovered u (run (nextBond L U u k) (closeAt U ω) N)).ncard ≤ k) :=
    discovered_eq_of_stop hu hsupp (hstop (closeAt U ω)) hc
  change clusterOff U ω u = (↑A : Set Site) ↔ _
  constructor
  · intro he
    rw [he] at hsub
    have hcard := Set.ncard_le_ncard hsub A.finite_toSet
    rw [Set.ncard_coe_finset] at hcard
    rw [hcomplete (hcard.trans hA), he]
  · intro he
    have hc : (discovered u (run (nextBond L U u k) (closeAt U ω) N)).ncard ≤ k := by
      simpa [he] using hA
    exact (hcomplete hc).symm.trans he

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

/-! ### Jensen's inequality on each shape -/

private theorem log_moment_on_event (j : ℕ) (μ : Measure Config) [IsFiniteMeasure μ]
    {E : Set Config} {β : ℝ} {p : ℝ → ℝ} {S : Config → ℝ}
    (hβ : p β = μ.real E)
    (hp : HasDerivAt p (∫ ω in E, S ω ∂μ) β)
    (hS : IntegrableOn S E μ) (hpow : IntegrableOn (fun ω => S ω ^ (2 * j)) E μ) :
    ∫⁻ _ in E, ENNReal.ofReal (|deriv (fun b => Real.log (p b)) β| ^ (2 * j)) ∂μ ≤
      ∫⁻ ω in E, ENNReal.ofReal (|S ω| ^ (2 * j)) ∂μ := by
  by_cases hμ : μ E = 0
  · simp [Measure.restrict_eq_zero.2 hμ]
  have hpos : 0 < μ.real E := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hderiv : deriv (fun b => Real.log (p b)) β = ⨍ ω in E, S ω ∂μ := by
    rw [(hp.log (hβ.trans_ne hpos.ne')).deriv, hβ, setAverage_eq, smul_eq_mul, div_eq_inv_mul]
  have heven : Even (2 * j) := even_two_mul _
  have hJ := (heven.convexOn_pow (𝕜 := ℝ)).map_set_average_le
    ((continuous_id.pow (2 * j)).continuousOn) isClosed_univ hμ (measure_ne_top _ _)
    (Eventually.of_forall fun _ => mem_univ _) hS hpow
  simp only [setAverage_eq, smul_eq_mul] at hJ
  have hJ' : (⨍ ω in E, S ω ∂μ) ^ (2 * j) * μ.real E ≤ ∫ ω in E, S ω ^ (2 * j) ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    apply (le_div_iff₀ hpos).1
    simpa [div_eq_inv_mul, Function.comp_def] using hJ
  simp only [hderiv, heven.pow_abs, setLIntegral_const]
  rw [← ofReal_measureReal (μ := μ) (s := E), ← ENNReal.ofReal_mul (heven.pow_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hpow
      (Eventually.of_forall fun ω => heven.pow_nonneg (S ω))]
  exact ENNReal.ofReal_le_ofReal hJ'

private theorem encard_le_floor {A : Set Site} {R : ℝ} (hR : 0 ≤ R) :
    (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R ↔ A.Finite ∧ A.ncard ≤ ⌊R⌋₊ := by
  have key (hA : A.Finite) :
      (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R ↔ A.ncard ≤ ⌊R⌋₊ := by
    rw [← hA.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff hR).trans (Nat.le_floor_iff hR).symm
  constructor
  · intro h
    have ht : A.encard ≠ ⊤ := ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    have hA := Set.encard_ne_top_iff.1 ht
    exact ⟨hA, (key hA).1 h⟩
  · rintro ⟨hA, h⟩
    exact (key hA).2 h

private noncomputable def shapeLog (L : ℕ) (U : Finset Site) (u : Site) (A : Set Site)
    (b : ℝ) : ℝ :=
  Real.log ((percolationMeasure L b.toNNReal) (shapeEvent U u A)).toReal

private def smallCluster (U : Finset Site) (u : Site) (R : ℝ) : Set Config :=
  {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}

private theorem shape_moment_le (L j : ℕ) (β : ℝ) (U : Finset Site) (u : Site)
    (R : ℝ) (hR : 0 ≤ R) (S : Config → ℝ)
    (hS : Integrable S (percolationMeasure L β.toNNReal))
    (hpow : Integrable (fun ω => S ω ^ (2 * j)) (percolationMeasure L β.toNNReal))
    (hd : ∀ A : Finset Site, A.card ≤ ⌊R⌋₊ →
      HasDerivAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real (shapeEvent U u A))
        (∫ ω in shapeEvent U u A, S ω ∂percolationMeasure L β.toNNReal) β) :
    ∫⁻ ω in smallCluster U u R,
      ENNReal.ofReal (|deriv (shapeLog L U u (clusterOff U ω u)) β| ^ (2 * j))
      ∂percolationMeasure L β.toNNReal ≤
        ∫⁻ ω, ENNReal.ofReal (|S ω| ^ (2 * j)) ∂percolationMeasure L β.toNNReal := by
  let μ := percolationMeasure L β.toNNReal
  let E (A : {A : Finset Site // A.card ≤ ⌊R⌋₊}) := shapeEvent U u A.val
  have hcover : smallCluster U u R = ⋃ A, E A := by
    ext ω
    rw [smallCluster, mem_ofPred_eq, encard_le_floor hR, mem_iUnion]
    constructor
    · rintro ⟨hfin, hcard⟩
      exact ⟨⟨hfin.toFinset, by rwa [← Set.ncard_eq_toFinset_card _ hfin]⟩, hfin.coe_toFinset.symm⟩
    · rintro ⟨⟨A, hA⟩, he⟩
      change clusterOff U ω u = (↑A : Set Site) at he
      rw [he]
      exact ⟨A.finite_toSet, by simpa using hA⟩
  have hmeas (A) : MeasurableSet (E A) := shapeEvent_measurable _ _ _
  have hdisj : Pairwise fun A B => Disjoint (E A) (E B) := by
    intro A B hne
    apply Set.disjoint_left.2
    intro ω (hA : clusterOff U ω u = (↑A.val : Set Site))
      (hB : clusterOff U ω u = (↑B.val : Set Site))
    exact hne (Subtype.ext (Finset.coe_injective (hA.symm.trans hB)))
  rw [hcover, lintegral_iUnion hmeas hdisj]
  calc
    _ ≤ ∑' A, ∫⁻ ω in E A, ENNReal.ofReal (|S ω| ^ (2 * j)) ∂μ := by
      apply tsum_le_tsum
      intro A
      refine (lintegral_congr_ae (μ := μ.restrict (E A)) ?_).le.trans
        (log_moment_on_event j μ rfl (hd A.val A.property) hS.integrableOn hpow.integrableOn)
      filter_upwards [ae_restrict_mem (μ := μ) (hmeas A)] with ω hω
      change clusterOff U ω u = (↑A.val : Set Site) at hω
      rw [hω]
      rfl
    _ ≤ _ := by
      rw [← lintegral_iUnion hmeas hdisj]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem shape_moment_zero (L j : ℕ) (hj : 1 ≤ j) (β : ℝ) (U : Finset Site)
    (u : Site) (R : ℝ) (A : Set Site)
    (hA : ∀ b : ℝ≥0, ∀ᵐ ω ∂percolationMeasure L b, clusterOff U ω u = A) :
    ∫⁻ ω in smallCluster U u R,
      ENNReal.ofReal (|deriv (shapeLog L U u (clusterOff U ω u)) β| ^ (2 * j))
      ∂percolationMeasure L β.toNNReal = 0 := by
  have hmass (b : ℝ) : percolationMeasure L b.toNNReal (shapeEvent U u A) = 1 := by
    have hm := (ae_mem_iff_measure_eq (shapeEvent_measurable U u A).nullMeasurableSet).1
      (hA b.toNNReal)
    simpa using hm
  have hlog : shapeLog L U u A = fun _ => 0 := by
    funext b
    simp [shapeLog, hmass]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (s := smallCluster U u R) (hA β.toNNReal)] with ω hω
  rw [hω, hlog]
  simp [show 2 * j ≠ 0 by omega]

private theorem ae_shape_zero_range (U : Finset Site) (u : Site) (hu : u ∉ U) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure 0 b, clusterOff U ω u = {u} := by
  filter_upwards [ae_positive_rate 0 b] with ω hω
  rw [clusterOff_of_notMem hu]
  apply Subset.antisymm _ (singleton_subset_iff.2 Relation.ReflTransGen.refl)
  intro x hx
  by_contra hx'
  obtain ⟨a, -, d, -, had, ho⟩ := Auxiliary218.exists_exit (mem_singleton u) hx hx'
  let e : Bond := ⟨s(a, d), Sym2.mk_isDiag_iff.not.mpr had⟩
  change closeAt U ω e = true at ho
  have hr := hω e ((closeAt_eq_of_avoids ω e (avoids_of_closeAt_true ho)).symm.trans ho)
  rcases Auxiliary218.bondRate_cases 0 e with h | h
  · exact (lt_irrefl _ (h ▸ hr))
  · rw [h] at hr
    norm_num [entryJ, rangeCount] at hr

private theorem smallCluster_eq_empty {U : Finset Site} {u : Site} (hu : u ∉ U)
    {R : ℝ} (hR : R < 1) : smallCluster U u R = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro ω hω
  have hmem : u ∈ clusterOff U ω u := by
    rw [clusterOff_of_notMem hu]
    exact Relation.ReflTransGen.refl
  have hcard : (1 : ℕ∞) ≤ (clusterOff U ω u).encard :=
    Set.one_le_encard_iff_nonempty.2 ⟨u, hmem⟩
  have hcard' : 1 ≤ ((clusterOff U ω u).encard : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_one] using ENat.toENNReal_le.2 hcard
  have h := hcard'.trans hω
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff'] at h
  exact (not_le_of_gt hR) (h.resolve_right (by norm_num))

private theorem capped_moment_le (L j : ℕ) (hj : 1 ≤ j) (β : ℝ≥0) (U : Finset Site)
    (u : Site) (R : ℝ) (hR : 1 ≤ R) :
    ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
        ∂percolationMeasure L β ≤
      ENNReal.ofReal ((2 * R) ^ (j - 1)) * offMoment L β U 1 u := by
  simp only [offMoment, pow_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  let X := ((clusterOff U ω u).encard : ℝ≥0∞)
  let M := min X (ENNReal.ofReal (R + 1))
  change M ^ j ≤ ENNReal.ofReal ((2 * R) ^ (j - 1)) * X
  have hM : M ≤ ENNReal.ofReal (2 * R) :=
    (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))
  calc
    M ^ j = M ^ (j - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel hj]
    _ ≤ (ENNReal.ofReal (2 * R)) ^ (j - 1) * X :=
      mul_le_mul' (pow_le_pow_left' hM _) (min_le_left _ _)
    _ = _ := by rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]

set_option linter.unusedVariables false in
/-- The finite transcript derivative gives the shape score as an event average. The transcript moment
bound and Jensen's inequality give the truncated shape moment. -/
theorem shape_score_truncated_of_inputs
    (h_transcript_score_moment : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
          ∀ R : ℝ, 0 < R → ∀ next : List (Bond × Bool) → Option Bond,
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
            (T.map fun p => if p.2 = true then
                bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                  (1 - Real.exp (-(b * bondRate L p.1)))
              else -bondRate L p.1).sum
          (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
          (∀ ω m e, next (run ω m) = some e →
            ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
          (∀ ω m e, next (run ω m) = some e → ∀ x, x ∈ (e : Bond).1 → x ∉ U) →
          (∀ ω m, ⌊R⌋₊ + 1 ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
          ∀ N : ℕ,
            ∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
              ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
                ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
                  ∂percolationMeasure L β.toNNReal)
    (h_exploration_score : ∀ (L : ℕ) (hL : 1 ≤ L),
      (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
          (Y : List (Bond × Bool) → ℝ),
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
          ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
          ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
            β⁻¹ ^ 2 *
              ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u := by
  classical
  obtain ⟨C₀, hC₀⟩ := h_transcript_score_moment j hj
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C * 2 ^ (j - 1), fun L β hβ U u R hR => ?_⟩
  let μ := percolationMeasure L β.toNNReal
  change ∫⁻ ω in smallCluster U u R,
      ENNReal.ofReal (|deriv (shapeLog L U u (clusterOff U ω u)) β| ^ (2 * j)) ∂μ ≤ _
  by_cases hu : u ∈ U
  · rw [shape_moment_zero L j hj β U u R ∅
      (fun b => ae_of_all _ (clusterOff_of_mem hu))]
    exact zero_le
  by_cases hL₀ : L = 0
  · subst L
    rw [shape_moment_zero 0 j hj β U u R {u} (ae_shape_zero_range U u hu)]
    exact zero_le
  by_cases hR₀ : R < 1
  · rw [smallCluster_eq_empty hu hR₀]
    simp
  have hL : 1 ≤ L := by omega
  have hR₁ : 1 ≤ R := le_of_not_gt hR₀
  let next := nextBond L U u ⌊R⌋₊
  obtain ⟨N, hstop⟩ := run_stopped L U u ⌊R⌋₊
  have hfresh (ω : Config) (m : ℕ) (e : Bond) (he : next (run next ω m) = some e) :
      e ∉ (run next ω m).map Prod.fst := (nextBond_some he).2.2.1
  have hfrontier (ω : Config) (m : ℕ) (e : Bond) (he : next (run next ω m) = some e) :
      ∃ a b, e.1 = s(a, b) ∧ a ∈ discovered u (run next ω m) ∧
        b ∉ discovered u (run next ω m) := by
    obtain ⟨a, ha, b, hb, hab⟩ := (nextBond_some he).2.2.2.2
    exact ⟨a, b, hab, ha, hb⟩
  let S (ω : Config) := transcriptScore L β (run next ω N)
  have hd (A : Finset Site) (hA : A.card ≤ ⌊R⌋₊) :
      HasDerivAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real (shapeEvent U u A))
        (∫ ω in shapeEvent U u A, S ω ∂μ) β := by
    let E := shapeEvent U u A
    let Y (T : Transcript) : ℝ := if discovered u T = (↑A : Set Site) then 1 else 0
    have hY : ∃ M : ℝ, ∀ T, |Y T| ≤ M := by
      refine ⟨1, fun T => ?_⟩
      dsimp [Y]
      split_ifs <;> simp
    have hy (b : ℝ) : (fun ω => Y (run next ω N)) =ᵐ[percolationMeasure L b.toNNReal]
        E.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [shapeEvent_ae L U u hu ⌊R⌋₊ N hstop A hA b.toNNReal] with ω hω
      by_cases he : ω ∈ E
      · have hh : discovered u (run next ω N) = (↑A : Set Site) := hω.1 he
        simp [Y, hh, indicator_of_mem he]
      · have hne : discovered u (run next ω N) ≠ (↑A : Set Site) := fun h => he (hω.2 h)
        simp [Y, hne, indicator_of_notMem he]
    have hEm : MeasurableSet E := shapeEvent_measurable U u A
    have hfun :
        (fun b : ℝ => ∫ ω, Y (run next ω N) ∂percolationMeasure L b.toNNReal) =
          fun b => (percolationMeasure L b.toNNReal).real E := by
      funext b
      rw [integral_congr_ae (hy b), integral_indicator_const 1 hEm, smul_eq_mul, mul_one]
    have hint : (∫ ω, Y (run next ω N) * S ω ∂μ) = ∫ ω in E, S ω ∂μ := by
      rw [← integral_indicator hEm]
      apply integral_congr_ae
      filter_upwards [hy β] with ω hω
      change Y (run next ω N) = E.indicator (fun _ => (1 : ℝ)) ω at hω
      rw [hω]
      by_cases he : ω ∈ E <;> simp [he]
    have h := ((h_exploration_score L hL).1 u next N Y hstop hfresh hfrontier hY β hβ).1
    change HasDerivAt (fun b : ℝ => ∫ ω, Y (run next ω N) ∂percolationMeasure L b.toNNReal)
      (∫ ω, Y (run next ω N) * S ω ∂μ) β at h
    rwa [hfun, hint] at h
  have hm₀ := hC₀ L β hβ U u hu R hR next
    (fun ω m e h => hfresh (closeAt U ω) m e h)
    (fun ω m e h => hfrontier (closeAt U ω) m e h)
    (fun _ _ _ h => (nextBond_some h).2.2.2.1)
    (fun _ _ h => nextBond_none h) N
  have hm : ∫⁻ ω, ENNReal.ofReal (|S ω| ^ (2 * j)) ∂μ ≤
      ENNReal.ofReal (C₀ * (1 + (β ^ 2)⁻¹) ^ j) *
        ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j ∂μ := by
    change (∫⁻ ω, ENNReal.ofReal
      (|transcriptScore L β (run next (closeAt U ω) N)| ^ (2 * j)) ∂μ) ≤ _ at hm₀
    simpa only [S, next, run_closeAt] using hm₀
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (|S ω| ^ (2 * j)) ∂μ :=
      shape_moment_le L j β U u R hR.le S
        (integrable_run_apply μ next N (transcriptScore L β))
        (integrable_run_apply μ next N (fun T => transcriptScore L β T ^ (2 * j))) hd
    _ ≤ _ := hm
    _ ≤ ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
          (ENNReal.ofReal ((2 * R) ^ (j - 1)) * offMoment L β.toNNReal U 1 u) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (capped_moment_le L j hj β.toNNReal U u R hR₁)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 2
      ring

end Z6
