module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux

/-!
# Ghost pivotal factorial moments

A finite exploration gives the one-pivotal bound in boxes. Finite path witnesses then give the
lattice bound, and the positive recursion controls higher moments.
-/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Marks := Site → Bool
private abbrev Transcript := List (Bond × Bool)
private abbrev Sample := Config × Marks

private def box (n : ℕ) : Set Site := {x | ∀ i, |x i| ≤ (n : ℤ)}

private theorem box_finite (n : ℕ) : (box n).Finite := by
  convert Set.finite_Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ : Fin 6 => (n : ℤ)) using 1
  ext x
  simp only [box, mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def]
  exact forall_and

private def boxBonds (n : ℕ) : Set Bond := {e | ∀ x ∈ e.1, x ∈ box n}

private theorem boxBonds_finite (n : ℕ) : (boxBonds n).Finite := by
  apply ((box_finite n).prod (box_finite n)).image (fun p => s(p.1, p.2))
    |>.preimage Subtype.val_injective.injOn |>.subset
  intro e he
  obtain ⟨⟨v, w⟩, h⟩ := Sym2.mk_surjective e.1
  change s(v, w) = e.1 at h
  exact ⟨(v, w), ⟨he v (h ▸ Sym2.mem_mk_left v w),
    he w (h ▸ Sym2.mem_mk_right v w)⟩, h⟩

private noncomputable def boxConfig (n : ℕ) (ω : Config) (e : Bond) : Bool :=
  if ∀ x ∈ e.1, x ∈ box n then ω e else false

private theorem open_in_box {U : Finset Site} {ω : Config} {n : ℕ} {e : Bond}
    (he : closeAt U (boxConfig n ω) e = true) : ∀ x ∈ e.1, x ∈ box n ∧ x ∉ U := by
  classical
  unfold closeAt boxConfig at he
  split at he
  · contradiction
  · rename_i hU
    split at he
    · rename_i hbox
      exact fun x hx => ⟨hbox x hx, fun hxU => hU ⟨x, hxU, hx⟩⟩
    · contradiction

private def discovered (u : Site) (T : Transcript) : Set Site :=
  insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private theorem discovered_append (u : Site) (T : Transcript) (e : Bond) (b : Bool) :
    discovered u (T ++ [(e, b)]) =
      if b = true then discovered u T ∪ {x | x ∈ e.1} else discovered u T := by
  ext x
  cases b <;> simp [discovered, or_and_right, exists_or, or_assoc]

private def eligible (n : ℕ) (U : Finset Site) (u : Site) (T : Transcript) (e : Bond) :
    Prop :=
  e ∉ T.map Prod.fst ∧ (∀ x ∈ e.1, x ∈ box n ∧ x ∉ U) ∧
    ∃ v w, e.1 = s(v, w) ∧ v ∈ discovered u T ∧ w ∉ discovered u T

-- The rule ignores marks outside the box even on transcripts the exploration cannot reach.
private noncomputable def nextBond (n : ℕ) (U : Finset Site) (u : Site)
    (η : Marks) (T : Transcript) : Option Bond :=
  if ∃ v ∈ discovered u T, v ∈ box n ∧ η v = true then none
  else if he : ∃ e, eligible n U u T e then some (Classical.choose he) else none

private theorem nextBond_some {n : ℕ} {U : Finset Site} {u : Site} {η : Marks}
    {T : Transcript} {e : Bond} (h : nextBond n U u η T = some e) :
    eligible n U u T e := by
  unfold nextBond at h
  split at h
  · contradiction
  · split at h
    · rename_i he
      cases h
      exact Classical.choose_spec he
    · contradiction

private theorem nextBond_congr {n : ℕ} {U : Finset Site} {u : Site} {η η' : Marks}
    {T : Transcript} (h : ∀ v ∈ discovered u T, η v = η' v) :
    nextBond n U u η' T = nextBond n U u η T := by
  have he : (∃ v ∈ discovered u T, v ∈ box n ∧ η' v = true) ↔
      ∃ v ∈ discovered u T, v ∈ box n ∧ η v = true := by
    exact exists_congr fun v => and_congr_right fun hv => by rw [h v hv]
  simp only [nextBond, he]

private theorem nextBond_box_congr {n : ℕ} {U : Finset Site} {u : Site} {η η' : Marks}
    (h : ∀ x ∈ box n, η x = η' x) (T : Transcript) :
    nextBond n U u η' T = nextBond n U u η T := by
  have he : (∃ v ∈ discovered u T, v ∈ box n ∧ η' v = true) ↔
      ∃ v ∈ discovered u T, v ∈ box n ∧ η v = true := by
    exact exists_congr fun v => and_congr_right fun _ => and_congr_right fun hv => by rw [h v hv]
  simp only [nextBond, he]

private noncomputable abbrev run (n : ℕ) (U : Finset Site) (u : Site) (ω : Config) (η : Marks) (m : ℕ) :
    Transcript :=
  (fun T : Transcript =>
    (nextBond n U u η T).elim T fun e => T ++ [(e, closeAt U (boxConfig n ω) e)])^[m] []

private theorem run_succ (n : ℕ) (U : Finset Site) (u : Site) (ω : Config) (η : Marks)
    (m : ℕ) :
    run n U u ω η (m + 1) = (nextBond n U u η (run n U u ω η m)).elim
      (run n U u ω η m) (fun e => run n U u ω η m ++ [(e, closeAt U (boxConfig n ω) e)]) :=
  Function.iterate_succ_apply' ..

private theorem run_stopped (n : ℕ) (U : Finset Site) (u : Site) :
    ∃ N, ∀ ω η, nextBond n U u η (run n U u ω η N) = none := by
  classical
  let F := (boxBonds_finite n).toFinset
  refine ⟨F.card, fun ω η => ?_⟩
  let next := nextBond n U u η
  let R := run n U u ω η
  have hstep (m : ℕ) : R (m + 1) = (next (R m)).elim (R m)
      (fun e => R m ++ [(e, closeAt U (boxConfig n ω) e)]) :=
    run_succ n U u ω η m
  have hR (m : ℕ) : let T := (R m).map Prod.fst
      (next (R m) = none ∨ T.length = m) ∧ T.Nodup ∧ ∀ e ∈ T, e ∈ F := by
    induction m with
    | zero => simp [R, run]
    | succ m ih =>
      obtain ⟨hlen, hnodup, hmem⟩ := ih
      dsimp only
      rw [hstep]
      cases hm : next (R m) with
      | none =>
        simp only [Option.elim_none]
        exact ⟨Or.inl hm, hnodup, hmem⟩
      | some e =>
        obtain ⟨hfresh, hbox, -⟩ := nextBond_some hm
        have hl := hlen.resolve_left (by simp [hm])
        have he : e ∈ F := (boxBonds_finite n).mem_toFinset.2 fun x hx => (hbox x hx).1
        simp only [Option.elim_some, List.map_append, List.map_cons, List.map_nil]
        refine ⟨Or.inr (by simp only [List.length_append, List.length_singleton, hl]), ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup, by simp, fun b hb c hc => ?_⟩
          obtain rfl := List.mem_singleton.1 hc
          rintro rfl
          exact hfresh hb
        · intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact hmem b hb
          · simpa only [List.mem_singleton.1 hb] using he
  change next (R F.card) = none
  by_contra hc
  have hsucc : ((R (F.card + 1)).map Prod.fst).length = F.card + 1 := by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hc
    have hl := (hR F.card).1.resolve_left hc
    rw [hstep, he]
    simp only [Option.elim_some, List.map_append, List.map_cons, List.map_nil,
      List.length_append, List.length_singleton, hl]
  obtain ⟨-, hnodup, hmem⟩ := hR (F.card + 1)
  have hcard := Finset.card_le_card (s := ((R (F.card + 1)).map Prod.fst).toFinset)
    (t := F) (fun _ he => hmem _ (List.mem_toFinset.1 he))
  rw [List.toFinset_card_of_nodup hnodup, hsucc] at hcard
  omega

private theorem run_answer (n : ℕ) (U : Finset Site) (u : Site) (ω : Config) (η : Marks)
    (m : ℕ) (p : Bond × Bool) (hp : p ∈ run n U u ω η m) :
    closeAt U (boxConfig n ω) p.1 = p.2 := by
  induction m with
  | zero => simp [run] at hp
  | succ m ih =>
    rw [run_succ] at hp
    cases he : nextBond n U u η (run n U u ω η m) with
    | none => exact ih (by simpa only [he, Option.elim_none] using hp)
    | some e =>
      simp only [he, Option.elim_some] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact ih hp
      · obtain rfl := List.mem_singleton.1 hp
        rfl

private theorem discovered_in_box {n : ℕ} {U : Finset Site} {u : Site} (hu : u ∈ box n)
    (ω : Config) (η : Marks) (m : ℕ) : discovered u (run n U u ω η m) ⊆ box n := by
  rintro v (rfl | ⟨p, hp, hp', hv⟩)
  · exact hu
  · exact (open_in_box ((run_answer n U u ω η m p hp).trans hp') v hv).1

private theorem discovered_growth (n : ℕ) (U : Finset Site) (u : Site) (ω : Config)
    (η : Marks) (m : ℕ) :
    discovered u (run n U u ω η m) ⊆ discovered u (run n U u ω η (m + 1)) := by
  rw [run_succ]
  cases he : nextBond n U u η (run n U u ω η m) with
  | none => exact Subset.rfl
  | some e =>
    rw [Option.elim_some, discovered_append]
    split
    · exact subset_union_left
    · exact Subset.rfl

private theorem run_congr (n : ℕ) (U : Finset Site) (u : Site) (ω : Config) (η η' : Marks)
    (m : ℕ) (h : ∀ v ∈ discovered u (run n U u ω η m), η v = η' v) :
    run n U u ω η' m = run n U u ω η m ∧
      nextBond n U u η' (run n U u ω η' m) = nextBond n U u η (run n U u ω η m) := by
  induction m with
  | zero => exact ⟨rfl, nextBond_congr h⟩
  | succ m ih =>
    obtain ⟨he, hn⟩ := ih (fun v hv => h v (discovered_growth n U u ω η m hv))
    have hR : run n U u ω η' (m + 1) = run n U u ω η (m + 1) := by
      rw [run_succ, run_succ, hn, he]
    exact ⟨hR, by rw [hR]; exact nextBond_congr h⟩

private theorem discovered_subset_cluster {U : Finset Site} {u : Site} (hu : u ∉ U)
    (n : ℕ) (ω : Config) (η : Marks) (m : ℕ) :
    discovered u (run n U u ω η m) ⊆ clusterOff U (boxConfig n ω) u := by
  rw [clusterOff_of_notMem hu]
  induction m with
  | zero =>
    simpa [discovered, run] using
      (singleton_subset_iff.mpr (Relation.ReflTransGen.refl :
        u ∈ cluster (closeAt U (boxConfig n ω)) u))
  | succ m ih =>
    rw [run_succ]
    cases he : nextBond n U u η (run n U u ω η m) with
    | none => exact ih
    | some e =>
      obtain ⟨-, -, v, w, hvw, hv, -⟩ := nextBond_some he
      rw [Option.elim_some, discovered_append]
      split
      · rename_i ho
        refine union_subset ih (fun x hx => ?_)
        rw [mem_ofPred_eq, hvw, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact ih hv
        · exact Auxiliary218.mem_cluster_of_bond e hvw (ih hv) ho
      · exact ih

private theorem hit_iff_discovered {n N : ℕ} {U : Finset Site} {u : Site}
    (hub : u ∈ box n) (hu : u ∉ U) (ω : Config) (η : Marks)
    (hstop : nextBond n U u η (run n U u ω η N) = none) :
    (u ∈ box n ∧ ∃ v ∈ clusterOff U (boxConfig n ω) u, η v = true) ↔
      ∃ v ∈ discovered u (run n U u ω η N), η v = true := by
  refine ⟨?_, fun ⟨v, hv, hm⟩ => ⟨hub, v, discovered_subset_cluster hu n ω η N hv, hm⟩⟩
  rintro ⟨-, x, hx, hm⟩
  by_contra hmiss
  let T := run n U u ω η N
  change nextBond n U u η T = none at hstop
  rw [clusterOff_of_notMem hu] at hx
  obtain ⟨v, hv, w, hw, hne, hopen⟩ :=
    Auxiliary218.exists_exit (D := discovered u T) (mem_insert u _) hx (fun hxT => hmiss ⟨x, hxT, hm⟩)
  let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
  change closeAt U (boxConfig n ω) e = true at hopen
  have hfresh : e ∉ T.map Prod.fst := by
    intro he
    obtain ⟨p, hp, hp'⟩ := List.mem_map.1 he
    change p.1 = e at hp'
    have hbit := run_answer n U u ω η N p hp
    rw [hp', hopen] at hbit
    exact hw (Or.inr ⟨p, hp, hbit.symm, hp' ▸ Sym2.mem_mk_right v w⟩)
  have hel : ∃ e, eligible n U u T e :=
    ⟨e, hfresh, open_in_box hopen, v, w, rfl, hv, hw⟩
  have hmiss' : ¬ ∃ v ∈ discovered u T, v ∈ box n ∧ η v = true :=
    fun ⟨v, hv, _, hη⟩ => hmiss ⟨v, hv, hη⟩
  simp [nextBond, hmiss', hel] at hstop

private def hit (U : Finset Site) (u : Site) (ω : Config) (η : Marks) : Prop :=
  ∃ v ∈ clusterOff U ω u, η v = true

private def boxHit (n : ℕ) (U : Finset Site) (u : Site) : Set Sample :=
  {p | u ∈ box n ∧ hit U u (boxConfig n p.1) p.2}

private def pivotal (U : Finset Site) (u : Site) (ω : Config) (η : Marks) : Set Bond :=
  {e | closeAt U ω e = true ∧ ¬ hit U u (Function.update ω e false) η}

private theorem measurable_hit {f : Sample → Config} (hf : Measurable f)
    (U : Finset Site) (u : Site) : MeasurableSet {p : Sample | hit U u (f p) p.2} := by
  rw [show {p : Sample | hit U u (f p) p.2} = ⋃ v : Site,
    {p | v ∈ clusterOff U (f p) u} ∩ {p | p.2 v = true} by
      ext p
      simp [hit]]
  refine MeasurableSet.iUnion fun v => MeasurableSet.inter ?_ ?_
  · by_cases hu : u ∈ U
    · simp [clusterOff_of_mem hu]
    · simp only [clusterOff_of_notMem hu]
      exact (measurable_clusterOff U u (measurableSet_mem v)).preimage hf
  · exact (measurableSet_singleton true).preimage ((measurable_pi_apply v).comp measurable_snd)

private theorem measurable_boxConfig (n : ℕ) : Measurable (boxConfig n) := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : ∀ x ∈ e.1, x ∈ box n
  · have heq : (fun ω => boxConfig n ω e) = fun ω : Config => ω e :=
      funext fun _ => ite_eq_left he
    rw [heq]
    exact measurable_pi_apply e
  · have heq : (fun ω => boxConfig n ω e) = fun _ => false :=
      funext fun _ => ite_eq_right he
    rw [heq]
    exact measurable_const

private theorem measurable_boxHit (n : ℕ) (U : Finset Site) (u : Site) :
    MeasurableSet (boxHit n U u) := by
  by_cases hu : u ∈ box n
  · simpa only [boxHit, hu, true_and, Function.comp_apply] using
      measurable_hit ((measurable_boxConfig n).comp measurable_fst) U u
  · simp [boxHit, hu]

private theorem measurable_pivotal_count {f : Sample → Config} (hf : Measurable f)
    (U : Finset Site) (u : Site) :
    Measurable fun p : Sample => ((pivotal U u (f p) p.2).ncard : ℝ≥0∞) := by
  refine Measurable.of_discrete.comp (measurable_ncard.comp (measurable_set_iff.2 fun e => ?_))
  apply measurableSet_setOfPred.1
  change MeasurableSet ({p : Sample | closeAt U (f p) e = true} ∩
    {p : Sample | hit U u (Function.update (f p) e false) p.2}ᶜ)
  refine MeasurableSet.inter ?_ (measurable_hit (f := fun p => Function.update (f p) e false)
    ?_ U u).compl
  · exact (measurableSet_singleton true).preimage
      ((measurable_pi_apply e).comp ((measurable_closeAt U).comp hf))
  · refine measurable_pi_iff.2 fun d => ?_
    by_cases h : d = e
    · subst d
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply d).comp hf

private theorem boxConfig_le (n : ℕ) (ω : Config) : boxConfig n ω ≤ ω := by
  intro e
  unfold boxConfig
  split <;> simp

private theorem clusterOff_mono_config (U : Finset Site) (u : Site)
    {ω ω' : Config} (h : ω ≤ ω') : clusterOff U ω u ⊆ clusterOff U ω' u := by
  intro v hv
  exact ⟨hv.1, cluster_mono (monotone_closeAt U h) u hv.2⟩

private theorem hit_mono_config (U : Finset Site) (u : Site) {ω ω' : Config}
    (h : ω ≤ ω') {η : Marks} (hh : hit U u ω η) : hit U u ω' η := by
  obtain ⟨v, hv, hm⟩ := hh
  exact ⟨v, clusterOff_mono_config U u h hv, hm⟩

private theorem eventually_in_box (x : Site) : ∀ᶠ n : ℕ in atTop, x ∈ box n := by
  refine (eventually_all.2 (fun i : Fin 6 => ?_) : ∀ᶠ n : ℕ in atTop,
    ∀ i : Fin 6, |x i| ≤ (n : ℤ))
  obtain ⟨n, hn⟩ := exists_nat_ge (|x i|)
  exact (eventually_ge_atTop n).mono fun m hm => hn.trans (by exact_mod_cast hm)

private theorem eventually_cluster_in_box {U : Finset Site} {u v : Site} {ω : Config}
    (hv : v ∈ clusterOff U ω u) : ∀ᶠ n in atTop, v ∈ clusterOff U (boxConfig n ω) u := by
  obtain ⟨hu, hv'⟩ := hv
  simp only [clusterOff_of_notMem hu]
  induction hv' with
  | refl => exact Eventually.of_forall fun _ => Relation.ReflTransGen.refl
  | @tail v w _ hvw ih =>
    obtain ⟨hne, hω⟩ := hvw
    let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
    filter_upwards [ih, eventually_in_box v, eventually_in_box w] with n hvn hvbox hwbox
    refine Relation.ReflTransGen.tail hvn ⟨hne, ?_⟩
    have he : ∀ x ∈ e.1, x ∈ box n := by
      intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hvbox
      · exact hwbox
    change closeAt U (boxConfig n ω) e = true
    change closeAt U ω e = true at hω
    have heq : boxConfig n ω e = ω e := ite_eq_left he
    simpa only [closeAt, heq] using hω

-- As soon as the box contains a path to a mark, a lattice pivotal must also block the box hit.
private theorem pivotal_subset_box {n : ℕ} {U : Finset Site} {u : Site} {p : Sample}
    (hp : p ∈ boxHit n U u) :
    pivotal U u p.1 p.2 ⊆ pivotal U u (boxConfig n p.1) p.2 := by
  rintro e ⟨he, hmiss⟩
  have hmiss' : ¬ hit U u (Function.update (boxConfig n p.1) e false) p.2 :=
    fun hh => hmiss (hit_mono_config U u (update_false_le_update_false (boxConfig_le n p.1) e) hh)
  refine ⟨?_, hmiss'⟩
  by_cases hbox : ∀ x ∈ e.1, x ∈ box n
  · have heq : boxConfig n p.1 e = p.1 e := ite_eq_left hbox
    simpa only [closeAt, heq] using he
  · have hup : Function.update (boxConfig n p.1) e false = boxConfig n p.1 := by
      funext d
      by_cases hd : d = e
      · subst d
        simp [boxConfig, hbox]
      · rw [Function.update_of_ne hd]
    exact (hmiss' (hup.symm ▸ hp.2)).elim

private theorem box_pivotal_finite (n : ℕ) (U : Finset Site) (u : Site) (p : Sample) :
    (pivotal U u (boxConfig n p.1) p.2).Finite :=
  (boxBonds_finite n).subset fun _ he x hx => (open_in_box he.1 x hx).1

private theorem box_integral_ne_top (μ : Measure Sample) [IsFiniteMeasure μ]
    (n : ℕ) (U : Finset Site) (u : Site) :
    (∫⁻ p in boxHit n U u, ((pivotal U u (boxConfig n p.1) p.2).ncard : ℝ≥0∞) ∂μ) ≠ ⊤ := by
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ in boxHit n U u, ((boxBonds n).ncard : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro p
      dsimp only
      exact_mod_cast Set.ncard_le_ncard
        (show pivotal U u (boxConfig n p.1) p.2 ⊆ boxBonds n from
          fun _ he x hx => (open_in_box he.1 x hx).1) (boxBonds_finite n)
    _ < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)

private theorem lattice_one_bound (μ : Measure Sample) (U : Finset Site) (u : Site)
    (a c : ℝ≥0∞)
    (hb : ∀ n, a * (∫⁻ p in boxHit n U u,
      ((pivotal U u (boxConfig n p.1) p.2).ncard : ℝ≥0∞) ∂μ) ≤ μ (boxHit n U u) * c) :
    a * (∫⁻ p in {p | hit U u p.1 p.2}, ((pivotal U u p.1 p.2).ncard : ℝ≥0∞) ∂μ) ≤
      μ {p | hit U u p.1 p.2} * c := by
  let H : Set Sample := {p | hit U u p.1 p.2}
  let F (n : ℕ) : Sample → ℝ≥0∞ := fun p => a *
    (boxHit n U u).indicator (fun q => ((pivotal U u (boxConfig n q.1) q.2).ncard : ℝ≥0∞)) p
  let G : Sample → ℝ≥0∞ := fun p => a *
    H.indicator (fun q => ((pivotal U u q.1 q.2).ncard : ℝ≥0∞)) p
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_const.mul ((measurable_pivotal_count ((measurable_boxConfig n).comp
      measurable_fst) U u).indicator (measurable_boxHit n U u))
  have hpoint (p : Sample) : G p ≤ liminf (fun n => F n p) atTop := by
    refine le_liminf_of_le (h := ?_)
    by_cases hp : p ∈ H
    · obtain ⟨v, hv, hm⟩ := (show hit U u p.1 p.2 from hp)
      filter_upwards [eventually_in_box u, eventually_cluster_in_box hv] with n hu hvn
      have hpn : p ∈ boxHit n U u := ⟨hu, v, hvn, hm⟩
      simp only [G, F, indicator_of_mem hp, indicator_of_mem hpn]
      have hcard := Set.ncard_le_ncard (pivotal_subset_box hpn) (box_pivotal_finite n U u p)
      exact mul_le_mul_right (by exact_mod_cast hcard) a
    · exact Eventually.of_forall fun n => by simp [G, hp]
  have hint (n : ℕ) : (∫⁻ p, F n p ∂μ) ≤ μ H * c := by
    dsimp only [F]
    have hcount : Measurable fun p : Sample =>
        ((pivotal U u (boxConfig n p.1) p.2).ncard : ℝ≥0∞) :=
      measurable_pivotal_count ((measurable_boxConfig n).comp measurable_fst) U u
    rw [lintegral_const_mul _ (hcount.indicator (measurable_boxHit n U u)),
      lintegral_indicator (measurable_boxHit n U u)]
    have hsub : boxHit n U u ⊆ H := fun p hp =>
      hit_mono_config U u (boxConfig_le n p.1) hp.2
    exact (hb n).trans (mul_le_mul_left (measure_mono hsub) c)
  calc
    _ = ∫⁻ p, G p ∂μ := by
      dsimp only [G]
      rw [lintegral_const_mul _ ((measurable_pivotal_count measurable_fst U u).indicator
        (measurable_hit measurable_fst U u)), lintegral_indicator
        (measurable_hit measurable_fst U u)]
    _ ≤ ∫⁻ p, liminf (fun n => F n p) atTop ∂μ := lintegral_mono hpoint
    _ ≤ liminf (fun n => ∫⁻ p, F n p ∂μ) atTop := lintegral_liminf_le hFm
    _ ≤ μ H * c := (liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hint))

set_option linter.unusedVariables false in
/-- The positive recursion propagates the bound obtained from the finite-box score inequality. -/
theorem ghost_pivotal_factorial_bound_of_inputs
    (h_ghost_pivotal_factorial_recursion : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : 0 < β)
        (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2),
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let marks : Measure ((Fin 6 → ℤ) → Bool) :=
            Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
        let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
        let mj : ℕ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun j U u =>
            ENNReal.ofReal (a ^ j) *
              (∫⁻ p in {p | hit p.1 p.2 U u},
                (({e : Bond | closeAt U p.1 e = true ∧
                    ¬ ∃ v ∈ clusterOff U (Function.update p.1 e false) u, p.2 v = true} :
                      Set Bond).ncard.choose j : ℝ≥0∞)
                    ∂(percolationMeasure L β).prod marks)
        (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), mj 0 U u = (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u}) ∧
          ∀ (j : ℕ), 1 ≤ j → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
            mj j U u =
              ∑' A : Finset (Fin 6 → ℤ),
                percolationMeasure L β {ω | clusterOff U ω u = (A : Set (Fin 6 → ℤ))} *
                ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) *
                ∑' v : {v : Fin 6 → ℤ // v ∉ U ∪ A},
                  ENNReal.ofReal (attachWeight L A v) * mj (j - 1) (U ∪ A) v)
    (h_ghost_hitting_score_derivative_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : 0 < β)
        (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
        (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (n N : ℕ)
        (next : ((Fin 6 → ℤ) → Bool) → List (Bond × Bool) → Option Bond),
        let marks : Measure ((Fin 6 → ℤ) → Bool) :=
          Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
        let box : ℕ → Set (Fin 6 → ℤ) := fun n => {x | ∀ i, |x i| ≤ (n : ℤ)}
        let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
          if ∀ x ∈ e.1, x ∈ box n then ω e else false
        let hitBox : ℕ → (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Prop :=
          fun n ω η => u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true
        let massBox : ℕ → ℝ≥0 → ℝ := fun n b =>
          ((percolationMeasure L b).prod marks {p | hitBox n p.1 p.2}).toReal
        let run : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → ℕ → List (Bond × Bool) :=
          fun ω η m =>
            (fun T : List (Bond × Bool) =>
              (next η T).elim T fun e => T ++ [(e, closeAt U (cfg n ω) e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : List (Bond × Bool) → ℝ := fun T =>
          (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) /
              (1 - Real.exp (-((β : ℝ) * bondRate L p.1)))
            else -bondRate L p.1).sum
        u ∈ box n → u ∉ U →
        (∀ η η' T, (∀ x ∈ box n, η x = η' x) → next η T = next η' T) →
        (∀ ω η, next η (run ω η N) = none) →
        (∀ ω η m e, next η (run ω η m) = some e →
          e ∉ (run ω η m).map Prod.fst ∧
          (∀ x ∈ e.1, x ∈ box n ∧ x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω η m) ∧ w ∉ disc (run ω η m)) →
        (∀ ω η m, (∃ v ∈ disc (run ω η m), η v = true) → next η (run ω η m) = none) →
        (∀ ω η, hitBox n ω η ↔ ∃ v ∈ disc (run ω η N), η v = true) →
        (∀ ω η η' m, (∀ v ∈ disc (run ω η m), η v = η' v) →
          run ω η' m = run ω η m ∧ next η' (run ω η' m) = next η (run ω η m)) →
        let μ := (percolationMeasure L β).prod marks
        let m := massBox n β
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let m₁ := a * (∫⁻ p in {p | hitBox n p.1 p.2},
            (({e : Bond | closeAt U (cfg n p.1) e = true ∧
                ¬ ∃ v ∈ clusterOff U (Function.update (cfg n p.1) e false) u, p.2 v = true} :
                  Set Bond).ncard : ℝ≥0∞) ∂μ).toReal
        let scoreSq : ((Bond → Bool) × ((Fin 6 → ℤ) → Bool)) → ℝ :=
          fun p => (score (run p.1 p.2 N)) ^ 2
        Integrable scoreSq μ ∧
          HasDerivAt (fun b : ℝ => massBox n b.toNNReal) m₁ (β : ℝ) ∧
          m₁ ≤ Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ∧
          Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ≤
            m / ((β : ℝ) * Real.sqrt (h : ℝ)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
        Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
    let mj : ℕ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun j U u =>
        ENNReal.ofReal (a ^ j) *
          (∫⁻ p in {p | hit p.1 p.2 U u},
            (({e : Bond | closeAt U p.1 e = true ∧
                ¬ ∃ v ∈ clusterOff U (Function.update p.1 e false) u, p.2 v = true} :
                  Set Bond).ncard.choose j : ℝ≥0∞)
                ∂(percolationMeasure L β).prod marks)
    ∀ (j : ℕ) (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        mj j U u ≤ (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u} *
          ENNReal.ofReal (((β : ℝ) * Real.sqrt (h : ℝ))⁻¹ ^ j) := by
  classical
  intro a marks latticeHit mj
  let μ := (percolationMeasure L β).prod marks
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure
    infer_instance
  have : IsProbabilityMeasure marks := by
    dsimp only [marks]
    infer_instance
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let c := ((β : ℝ) * Real.sqrt (h : ℝ))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have ha : 0 ≤ a := by
    have hJ := entryJ_pos hL
    have hden : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ) hJ))
    exact div_nonneg hJ.le hden.le
  let M (U : Finset Site) (u : Site) := μ {p | hit U u p.1 p.2}
  change ∀ j U u, mj j U u ≤ M U u * ENNReal.ofReal (c ^ j)
  obtain ⟨hzero, hrec⟩ := h_ghost_pivotal_factorial_recursion L hL β hβ h hh hhalf
  let w (U : Finset Site) (u : Site) (A : Finset Site) :=
    percolationMeasure L β {ω | clusterOff U ω u = (A : Set Site)} *
      ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card)
  change ∀ j : ℕ, 1 ≤ j → ∀ U u, mj j U u =
      ∑' A : Finset Site, w U u A * ∑' v : {v : Site // v ∉ U ∪ A},
        ENNReal.ofReal (attachWeight L A v) * mj (j - 1) (U ∪ A) v at hrec
  have hbase (U : Finset Site) (u : Site) : mj 1 U u ≤ M U u * ENNReal.ofReal c := by
    have hb (n : ℕ) : ENNReal.ofReal a * (∫⁻ p in boxHit n U u,
        ((pivotal U u (boxConfig n p.1) p.2).ncard : ℝ≥0∞) ∂μ) ≤
          μ (boxHit n U u) * ENNReal.ofReal c := by
      by_cases hout : u ∉ box n
      · simp [boxHit, hout]
      have hub : u ∈ box n := not_not.mp hout
      by_cases hu : u ∈ U
      · simp [boxHit, hit, clusterOff_of_mem hu]
      obtain ⟨N, hN⟩ := run_stopped n U u
      have hd := h_ghost_hitting_score_derivative_bound L hL β hβ h hh hhalf U u n N
        (nextBond n U u) hub hu (fun _ _ T hη => (nextBond_box_congr hη T).symm) hN
        (fun _ _ _ _ he => nextBond_some he)
        (fun ω η m ⟨v, hv, hm⟩ => by
          change nextBond n U u η (run n U u ω η m) = none
          have hmark : ∃ x ∈ discovered u (run n U u ω η m), x ∈ box n ∧ η x = true :=
            ⟨v, hv, discovered_in_box hub ω η m hv, hm⟩
          simp only [nextBond, hmark, ite_true])
        (fun ω η => hit_iff_discovered hub hu ω η (hN ω η))
        (run_congr n U u)
      have hr : a * (∫⁻ p in boxHit n U u,
          ((pivotal U u (boxConfig n p.1) p.2).ncard : ℝ≥0∞) ∂μ).toReal ≤
            (μ (boxHit n U u)).toReal * c := by
        rw [← div_eq_mul_inv]
        exact hd.2.2.1.trans hd.2.2.2
      have he := ENNReal.ofReal_le_ofReal hr
      rwa [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal (box_integral_ne_top μ n U u),
        ENNReal.ofReal_mul' hc, ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
    change ENNReal.ofReal (a ^ 1) * (∫⁻ p in {p | hit U u p.1 p.2},
      ((pivotal U u p.1 p.2).ncard.choose 1 : ℝ≥0∞) ∂μ) ≤ M U u * ENNReal.ofReal c
    simp only [pow_one, Nat.choose_one_right]
    exact lattice_one_bound μ U u (ENNReal.ofReal a) (ENNReal.ofReal c) hb
  have hzero' (U : Finset Site) (u : Site) : mj 0 U u = M U u := hzero U u
  intro j
  induction j with
  | zero =>
    intro U u
    rw [hzero', pow_zero, ENNReal.ofReal_one, mul_one]
  | succ j ih =>
    intro U u
    let C := ENNReal.ofReal c
    rw [ENNReal.ofReal_pow hc]
    have hstep : mj (j + 1) U u ≤ mj 1 U u * C ^ j := by
      have hj := hrec (j + 1) (by omega) U u
      have h1 := hrec 1 le_rfl U u
      simp only [Nat.add_sub_cancel, Nat.sub_self] at hj h1
      rw [hj, h1, ← ENNReal.tsum_mul_right]
      apply tsum_le_tsum
      intro A
      dsimp only
      rw [mul_assoc (w U u A), ← ENNReal.tsum_mul_right]
      apply mul_le_mul_right
      apply tsum_le_tsum
      intro v
      dsimp only
      rw [mul_assoc (ENNReal.ofReal (attachWeight L A v)), hzero']
      exact mul_le_mul_right (by simpa only [C, ENNReal.ofReal_pow hc] using ih (U ∪ A) v) _
    calc
      _ ≤ mj 1 U u * C ^ j := hstep
      _ ≤ (M U u * C) * C ^ j := mul_le_mul_left (hbase U u) _
      _ = _ := by rw [mul_assoc, ← pow_succ']

end Z6

end
