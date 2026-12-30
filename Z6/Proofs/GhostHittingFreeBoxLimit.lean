module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux

/-!
# Ghost hitting in free boxes

A bounded exploration supplies the transcript for the score bound. An integrating factor gives the
finite-box comparison, and finite path witnesses give the limit of the hit events.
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

private theorem finite_internal_bonds {S : Set Site} (hS : S.Finite) :
    {e : Bond | ∀ x ∈ e.1, x ∈ S}.Finite := by
  refine ((hS.prod hS).image (fun p => s(p.1, p.2))).preimage
    Subtype.val_injective.injOn |>.subset ?_
  intro e he
  obtain ⟨⟨v, w⟩, hvw⟩ := Sym2.mk_surjective e.1
  change s(v, w) = e.1 at hvw
  exact ⟨(v, w), ⟨he v (hvw ▸ Sym2.mem_mk_left v w),
    he w (hvw ▸ Sym2.mem_mk_right v w)⟩, hvw⟩

private theorem finite_exploration {S : Set Site} (hS : S.Finite) (U : Finset Site)
    (u : Site) (hu : u ∈ S) (answer : Config → Config)
    (hopen : ∀ ω e, answer ω e = true → ∀ x ∈ e.1, x ∈ S ∧ x ∉ U) :
    ∃ (N : ℕ) (next : Marks → Transcript → Option Bond),
      let run : Config → Marks → ℕ → Transcript := fun ω η m =>
        (fun T : Transcript => (next η T).elim T fun e => T ++ [(e, answer ω e)])^[m] []
      let disc : Transcript → Set Site := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      (∀ η η' T, (∀ x ∈ S, η x = η' x) → next η T = next η' T) ∧
      (∀ ω η, next η (run ω η N) = none) ∧
      (∀ ω η m e, next η (run ω η m) = some e →
        e ∉ (run ω η m).map Prod.fst ∧ (∀ x ∈ e.1, x ∈ S ∧ x ∉ U) ∧
        ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω η m) ∧ w ∉ disc (run ω η m)) ∧
      (∀ ω η m, (∃ v ∈ disc (run ω η m), η v = true) → next η (run ω η m) = none) ∧
      (∀ ω η, (∃ v ∈ cluster (answer ω) u, η v = true) ↔
        ∃ v ∈ disc (run ω η N), η v = true) ∧
      (∀ ω η η' m, (∀ v ∈ disc (run ω η m), η v = η' v) →
        run ω η' m = run ω η m ∧ next η' (run ω η' m) = next η (run ω η m)) := by
  classical
  let allowed : Set Bond := {e | ∀ x ∈ e.1, x ∈ S ∧ x ∉ U}
  have hallowed : allowed.Finite :=
    (finite_internal_bonds hS).subset fun e he x hx => (he x hx).1
  let F := hallowed.toFinset
  let disc : Transcript → Set Site := fun T =>
    insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
  let marked (η : Marks) (T : Transcript) := ∃ v ∈ disc T ∩ S, η v = true
  let candidates (T : Transcript) := F.filter fun e => e ∉ T.map Prod.fst ∧
    ∃ v w, e.1 = s(v, w) ∧ v ∈ disc T ∧ w ∉ disc T
  -- Restrict mark queries to S even on transcripts that cannot occur in a run.
  let next (η : Marks) (T : Transcript) : Option Bond :=
    if marked η T then none
    else if h : (candidates T).Nonempty then some h.choose else none
  let run (ω : Config) (η : Marks) (m : ℕ) : Transcript :=
    (fun T : Transcript => (next η T).elim T fun e => T ++ [(e, answer ω e)])^[m] []
  have hnext {η T e} (he : next η T = some e) : e ∈ candidates T := by
    dsimp only [next] at he
    split at he
    · contradiction
    · split at he
      · rename_i h
        cases he
        exact h.choose_spec
      · contradiction
  have hstep (ω η m) : run ω η (m + 1) =
      (next η (run ω η m)).elim (run ω η m)
        (fun e => run ω η m ++ [(e, answer ω e)]) :=
    Function.iterate_succ_apply' ..
  have hle {T T' : Transcript} (h : ∀ p ∈ T, p ∈ T') : disc T ⊆ disc T' := by
    rintro v (hv | ⟨p, hp, hbit, hmem⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨p, h p hp, hbit, hmem⟩
  have hdisc (T : Transcript) (e : Bond) (b : Bool) :
      disc (T ++ [(e, b)]) = if b = true then disc T ∪ {x | x ∈ e.1} else disc T := by
    ext x
    have hp : x ∈ disc (T ++ [(e, b)]) ↔ x ∈ disc T ∨ (b = true ∧ x ∈ e.1) := by
      constructor
      · rintro (hr | ⟨p, hm, hbit, hx⟩)
        · exact Or.inl (Or.inl hr)
        · rcases List.mem_append.1 hm with hm | hm
          · exact Or.inl (Or.inr ⟨p, hm, hbit, hx⟩)
          · obtain rfl := List.mem_singleton.1 hm
            exact Or.inr ⟨hbit, hx⟩
      · rintro (hr | ⟨hbit, hx⟩)
        · exact hle (fun _ hm => List.mem_append_left _ hm) hr
        · exact Or.inr ⟨(e, b), List.mem_append_right _ (List.mem_singleton_self _), hbit, hx⟩
    rw [hp]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      simp only [hb, true_and, mem_union, mem_ofPred_eq]
    · rw [ite_eq_right hb]
      simp [hb]
  have hinv (ω η m) :
      let T := run ω η m
      let E := T.map Prod.fst
      (next η T = none ∨ E.length = m) ∧ E.Nodup ∧
        (∀ e ∈ E, e ∈ F) ∧ (∀ p ∈ T, answer ω p.1 = p.2) ∧
        disc T ⊆ cluster (answer ω) u := by
    induction m with
    | zero =>
      simp only [run, Function.iterate_zero, id_eq, List.map_nil, List.length_nil,
        or_true, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
        true_and]
      intro v hv
      have : v = u := by simpa [disc] using hv
      subst v
      exact Relation.ReflTransGen.refl
    | succ m ih =>
      obtain ⟨hlen, hnodup, hF, hanswer, hcluster⟩ := ih
      dsimp only
      rw [hstep]
      cases hquery : next η (run ω η m) with
      | none =>
        simp only [Option.elim_none]
        exact ⟨Or.inl hquery, hnodup, hF, hanswer, hcluster⟩
      | some e =>
        obtain ⟨heF, hfresh, v, w, he, hv, -⟩ := Finset.mem_filter.1 (hnext hquery)
        simp only [Option.elim_some, List.map_append, List.map_cons, List.map_nil]
        refine ⟨Or.inr ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_singleton, hlen.resolve_left (by simp [hquery])]
        · refine List.nodup_append.2 ⟨hnodup, by simp, ?_⟩
          intro b hb c hc hab
          obtain rfl := List.mem_singleton.1 hc
          exact hfresh (hab ▸ hb)
        · intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact hF b hb
          · simpa only [List.mem_singleton.1 hb] using heF
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hanswer p hp
          · obtain rfl := List.mem_singleton.1 hp
            rfl
        · rw [hdisc]
          split
          · rename_i hbit
            refine union_subset hcluster ?_
            intro x hx
            change x ∈ e.1 at hx
            rw [he, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hcluster hv
            · exact Auxiliary218.mem_cluster_of_bond e he (hcluster hv) hbit
          · exact hcluster
  have hstop (ω η) : next η (run ω η F.card) = none := by
    by_contra h
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h
    have hlen := (hinv ω η F.card).1.resolve_left h
    have hmore : ((run ω η (F.card + 1)).map Prod.fst).length = F.card + 1 := by
      rw [hstep, he, Option.elim_some]
      simp [hlen]
    obtain ⟨-, hn, hsub, -, -⟩ := hinv ω η (F.card + 1)
    have hcard := Finset.card_le_card
      (s := ((run ω η (F.card + 1)).map Prod.fst).toFinset) (t := F)
      (fun _ he' => hsub _ (List.mem_toFinset.1 he'))
    rw [List.toFinset_card_of_nodup hn, hmore] at hcard
    omega
  refine ⟨F.card, next, ?_, hstop, ?_, ?_, ?_, ?_⟩
  · intro η η' T h
    have heq : marked η T ↔ marked η' T :=
      exists_congr fun v => and_congr_right fun hv => by rw [h v hv.2]
    simp only [next, heq]
  · intro ω η m e he
    obtain ⟨heF, hfresh, hcross⟩ := Finset.mem_filter.1 (hnext he)
    exact ⟨hfresh, hallowed.mem_toFinset.1 heF, hcross⟩
  · rintro ω η m ⟨v, hv, hm⟩
    have hvS : v ∈ S := by
      rcases hv with rfl | ⟨p, hp, hbit, hmem⟩
      · exact hu
      · exact (hopen ω p.1 (((hinv ω η m).2.2.2.1 p hp).trans hbit) v hmem).1
    exact ite_eq_left (show marked η (run ω η m) from ⟨v, ⟨hv, hvS⟩, hm⟩)
  · intro ω η
    let T := run ω η F.card
    obtain ⟨-, -, -, hanswer, hcluster⟩ := hinv ω η F.card
    refine ⟨?_, fun ⟨v, hv, hm⟩ => ⟨v, hcluster hv, hm⟩⟩
    rintro ⟨x, hx, hm⟩
    by_contra hmiss
    have hxD : x ∉ disc T := fun hxD => hmiss ⟨x, hxD, hm⟩
    obtain ⟨v, hv, w, hw, hne, he⟩ := Auxiliary218.exists_exit (D := disc T) (mem_insert u _) hx hxD
    let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
    change answer ω e = true at he
    have hfresh : e ∉ T.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, hp'⟩ := List.mem_map.1 hmem
      change p.1 = e at hp'
      have hbit := hanswer p hp
      rw [hp', he] at hbit
      exact hw (Or.inr ⟨p, hp, hbit.symm, hp' ▸ Sym2.mem_mk_right v w⟩)
    have hcan : (candidates T).Nonempty :=
      ⟨e, Finset.mem_filter.2
        ⟨hallowed.mem_toFinset.2 (hopen ω e he), hfresh, v, w, rfl, hv, hw⟩⟩
    have hmarked : ¬ marked η T := fun ⟨v, hv, hm⟩ => hmiss ⟨v, hv.1, hm⟩
    have hs : next η T = none := hstop ω η
    simp [next, hmarked, hcan] at hs
  · intro ω η η' m hagree
    change run ω η' m = run ω η m ∧ next η' (run ω η' m) = next η (run ω η m)
    have hsame {T : Transcript} (h : ∀ v ∈ disc T, η v = η' v) : next η' T = next η T := by
      have heq : marked η T ↔ marked η' T :=
        exists_congr fun v => and_congr_right fun hv => by rw [h v hv.1]
      simp only [next, heq]
    induction m with
    | zero => exact ⟨rfl, hsame hagree⟩
    | succ m ih =>
      have hgrow : disc (run ω η m) ⊆ disc (run ω η (m + 1)) := by
        rw [hstep]
        cases next η (run ω η m)
        · exact Subset.rfl
        · exact hle (fun _ hp => List.mem_append_left _ hp)
      obtain ⟨hrun, hquery⟩ := ih (fun x hx => hagree x (hgrow hx))
      have hrun' : run ω η' (m + 1) = run ω η (m + 1) := by
        rw [hstep, hstep, hquery, hrun]
      exact ⟨hrun', by rw [hrun']; exact hsame hagree⟩

private theorem eventually_clusterOff {U : Finset Site} {u v : Site} {ω : Config}
    {configs : ℕ → Config} (hcfg : ∀ e, ∀ᶠ n in atTop, configs n e = ω e)
    (hv : v ∈ clusterOff U ω u) :
    ∀ᶠ n in atTop, v ∈ clusterOff U (configs n) u := by
  obtain ⟨hu, hpath⟩ := hv
  simp only [clusterOff_of_notMem hu]
  induction hpath with
  | refl => exact Eventually.of_forall fun _ => Relation.ReflTransGen.refl
  | @tail v w _ hvw ih =>
    obtain ⟨hne, hω⟩ := hvw
    let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
    filter_upwards [ih, hcfg e] with n hvn he
    refine Relation.ReflTransGen.tail hvn ⟨hne, ?_⟩
    change closeAt U (configs n) e = true
    change closeAt U ω e = true at hω
    simpa only [closeAt, he] using hω

private theorem integrating_factor_bound {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ≥ a, ∃ d, HasDerivAt f d x ∧ d ≤ f x / c) :
    f b ≤ f a * Real.exp ((b - a) / c) := by
  let g (x : ℝ) := f x * Real.exp (-((x - a) / c))
  have hg (x : ℝ) (hx : a ≤ x) :
      ∃ d, HasDerivAt g d x ∧ d ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := hf x hx
    have hex := ((((hasDerivAt_id x).sub_const a).div_const c).neg).exp
    have hprod := hd.mul hex
    refine ⟨_, hprod, ?_⟩
    change d * Real.exp (-((x - a) / c)) +
      f x * (Real.exp (-((x - a) / c)) * -(1 / c)) ≤ 0
    calc
      _ = (d - f x / c) * Real.exp (-((x - a) / c)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (Real.exp_pos _).le
  have hanti : AntitoneOn g (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun x hx => (hg x hx).choose_spec.1.continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hg x hx.le).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      obtain ⟨d, hd, hle⟩ := hg x hx.le
      rwa [hd.deriv]
  have hle := hanti (show a ∈ Ici a from le_rfl) (show b ∈ Ici a from hab) hab
  dsimp only [g] at hle
  rw [sub_self, zero_div, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at hle
  exact (div_le_iff₀ (Real.exp_pos _)).1 (by simpa only [div_eq_mul_inv] using hle)

private theorem percolationMeasure_zero_range (β γ : ℝ≥0) :
    percolationMeasure 0 β = percolationMeasure 0 γ := by
  unfold percolationMeasure
  congr 1
  funext e
  congr 1
  apply Subtype.ext
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ v w => simp [interaction]

set_option linter.unusedVariables false in
/-- The hit event is empty when the root lies outside the box. A hit admits a finite path to a mark,
so the box hit events increase to the lattice event, also above the susceptibility threshold. -/
theorem ghost_hitting_free_box_limit_of_inputs
    (h_ghost_hitting_score_derivative_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : 0 < β)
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
    (L : ℕ) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) :
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
        Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
    let mass : ℝ≥0 → ℝ := fun b =>
        ((percolationMeasure L b).prod marks {p | hit p.1 p.2 U u}).toReal
    let box : ℕ → Set (Fin 6 → ℤ) := fun n => {x | ∀ i, |x i| ≤ (n : ℤ)}
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        if ∀ x ∈ e.1, x ∈ box n then ω e else false
      let hitBox : ℕ → (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Prop :=
        fun n ω η => u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true
      let massBox : ℕ → ℝ≥0 → ℝ := fun n b =>
        ((percolationMeasure L b).prod marks {p | hitBox n p.1 p.2}).toReal
    let factor := Real.exp (((β₂ : ℝ) - β₁) / ((β₁ : ℝ) * Real.sqrt (h : ℝ)))
    (∀ n, massBox n β₂ ≤ massBox n β₁ * factor) ∧
      (∀ b : ℝ≥0, Tendsto (fun n => massBox n b) atTop (𝓝 (mass b))) ∧
      mass β₂ ≤ mass β₁ * factor := by
  classical
  intro marks hit mass box cfg hitBox massBox factor
  have hbox_mono : Monotone box := by
    intro n m hnm x hx i
    exact (hx i).trans (by exact_mod_cast hnm)
  have hbox_eventually (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (|x i|)
    exact (eventually_ge_atTop n).mono fun m hm => hn.trans (by exact_mod_cast hm)
  have hcfg_le (n : ℕ) (ω : Config) : cfg n ω ≤ ω := by
    intro e
    dsimp only [cfg]
    split <;> simp
  have hcfg_mono {n m : ℕ} (hnm : n ≤ m) (ω : Config) : cfg n ω ≤ cfg m ω := by
    intro e
    dsimp only [cfg]
    by_cases he : ∀ x ∈ e.1, x ∈ box n
    · have he' : ∀ x ∈ e.1, x ∈ box m := fun x hx => hbox_mono hnm (he x hx)
      rw [ite_eq_left he, ite_eq_left he']
    · rw [ite_eq_right he]
      exact Bool.false_le _
  have hhit_mono {ω τ : Config} (hωτ : ω ≤ τ) {η : Marks} :
      hit ω η U u → hit τ η U u := by
    rintro ⟨v, ⟨hu, hv⟩, hm⟩
    exact ⟨v, ⟨hu, monotone_clusterOff U u hωτ hv⟩, hm⟩
  let events (n : ℕ) : Set (Config × Marks) := {p | hitBox n p.1 p.2}
  have hevents : Monotone events := by
    intro n m hnm p hp
    exact ⟨hbox_mono hnm hp.1, hhit_mono (hcfg_mono hnm p.1) hp.2⟩
  have hUnion : (⋃ n, events n) = {p | hit p.1 p.2 U u} := by
    ext p
    rw [mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ => hhit_mono (hcfg_le n p.1) hn.2, ?_⟩
    rintro ⟨v, hv, hm⟩
    have hevent (e : Bond) : ∀ᶠ n in atTop, cfg n p.1 e = p.1 e := by
      obtain ⟨⟨a, b⟩, he⟩ := Sym2.mk_surjective e.1
      change s(a, b) = e.1 at he
      filter_upwards [hbox_eventually a, hbox_eventually b] with n ha hb
      have hin : ∀ x ∈ e.1, x ∈ box n := by
        intro x hx
        rw [← he, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      exact ite_eq_left hin
    have hhit : ∀ᶠ n in atTop, p ∈ events n := by
      filter_upwards [hbox_eventually u, eventually_clusterOff hevent hv] with n hu hvn
      exact ⟨hu, v, hvn, hm⟩
    exact hhit.exists
  have hlimit (b : ℝ≥0) : Tendsto (fun n => massBox n b) atTop (𝓝 (mass b)) := by
    let μ := (percolationMeasure L b).prod marks
    let _ : IsProbabilityMeasure marks := by dsimp only [marks]; infer_instance
    have hlim : Tendsto (μ ∘ events) atTop (𝓝 (μ {p | hit p.1 p.2 U u})) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hevents
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim
  have hden : 0 < (β₁ : ℝ) * Real.sqrt (h : ℝ) :=
    mul_pos (by exact_mod_cast hβ₁) (Real.sqrt_pos.2 hh)
  have hfactor : 1 ≤ factor := by
    apply Real.one_le_exp_iff.2
    exact div_nonneg (sub_nonneg.2 (by exact_mod_cast hβ₂.le)) hden.le
  have hfinite (n : ℕ) : massBox n β₂ ≤ massBox n β₁ * factor := by
    by_cases hL : 1 ≤ L
    · by_cases hu : u ∈ box n ∧ u ∉ U
      · have hS : (box n).Finite := by
          convert Set.finite_Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ : Fin 6 => (n : ℤ)) using 1
          ext x
          simp only [box, mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def]
          exact forall_and
        obtain ⟨N, next, hmark, hstop, hquery, hfirst, hdetect, hlocal⟩ :=
          finite_exploration hS U u hu.1 (fun ω => closeAt U (cfg n ω)) (by
            intro ω e he
            by_cases hU : ∃ x ∈ U, x ∈ e.1
            · simp [closeAt, hU] at he
            have hE : ∀ x ∈ e.1, x ∈ box n := by
              by_contra hE
              simp [closeAt, hU, cfg, hE] at he
            exact fun x hx => ⟨hE x hx, fun hxU => hU ⟨x, hxU, hx⟩⟩)
        let f (b : ℝ) := massBox n b.toNNReal
        have hdiff (b : ℝ) (hb : (β₁ : ℝ) ≤ b) :
            ∃ d, HasDerivAt f d b ∧ d ≤ f b / ((β₁ : ℝ) * Real.sqrt (h : ℝ)) := by
          have hbpos : 0 < b := (by exact_mod_cast hβ₁ : 0 < (β₁ : ℝ)).trans_le hb
          have hbcoe : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ hbpos.le
          have hbn : 0 < b.toNNReal := by exact_mod_cast (hbcoe.symm ▸ hbpos)
          have hd := h_ghost_hitting_score_derivative_bound L hL b.toNNReal hbn h hh hhalf
            U u n N next hu.1 hu.2 hmark hstop hquery hfirst (by
              intro ω η
              change (u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true) ↔ _
              rw [clusterOff_of_notMem hu.2, and_iff_right hu.1]
              exact hdetect ω η) hlocal
          obtain ⟨-, hderiv, hle, hbound⟩ := hd
          refine ⟨_, ?_, (hle.trans hbound).trans ?_⟩
          · exact Eq.mp (congrArg (HasDerivAt f _) hbcoe) hderiv
          · change massBox n b.toNNReal / ((b.toNNReal : ℝ) * Real.sqrt (h : ℝ)) ≤ _
            rw [hbcoe]
            exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden
              (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
        have hc := integrating_factor_bound (f := f)
          (a := (β₁ : ℝ)) (b := (β₂ : ℝ)) (by exact_mod_cast hβ₂.le) hdiff
        simpa only [f, Real.toNNReal_coe] using hc
      · have hempty : events n = ∅ := by
          apply eq_empty_iff_forall_notMem.2
          rintro p ⟨hub, v, hv, -⟩
          exact hu ⟨hub, hv.1⟩
        change ((percolationMeasure L β₂).prod marks (events n)).toReal ≤
          ((percolationMeasure L β₁).prod marks (events n)).toReal * factor
        simp [hempty]
    · have hL0 : L = 0 := by omega
      have heq : massBox n β₂ = massBox n β₁ := by
        dsimp only [massBox]
        rw [hL0, percolationMeasure_zero_range β₂ β₁]
      rw [heq]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg hfactor
  exact ⟨hfinite, hlimit, le_of_tendsto_of_tendsto (hlimit β₂)
    ((hlimit β₁).mul_const factor) (Eventually.of_forall hfinite)⟩

end Z6
