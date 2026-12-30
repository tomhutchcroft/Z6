module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Brackets

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary218

abbrev Site := Fin 6 → ℤ
abbrev Tr := List (Bond × Bool)
abbrev Om := (Bond → Bool) × (Bond → Bool)

/-- A fixed bond, used as a default. -/
def b0 : Bond := ⟨s((0 : Site), fun _ => 1), by
  rw [Sym2.mk_isDiag_iff]
  intro h
  simpa using congrFun h 0⟩

/-- The bond joining two sites, with a default value on the diagonal. -/
noncomputable def mkBond (u v : Site) : Bond :=
  open Classical in if h : u = v then b0 else ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

theorem mkBond_val {u v : Site} (h : u ≠ v) : (mkBond u v).1 = s(u, v) := by
  classical
  simp [mkBond, h]

/-- Sites discovered after the transcript `T`. -/
def disc (w : Site) (ω : Bond → Bool) (T : Tr) : Set Site :=
  cluster ω w ∪ {v : Site | ∃ p ∈ T, p.2 = true ∧ ∃ u ∈ p.1.1, v ∈ cluster ω u}

theorem measurableSet_mem_cluster' (x u : Site) :
    MeasurableSet {ω : Bond → Bool | x ∈ cluster ω u} :=
  Bridge.measurable_cluster u (measurableSet_mem x)

theorem measurableSet_mem_disc (w : Site) (T : Tr) (x : Site) :
    MeasurableSet {ω : Bond → Bool | x ∈ disc w ω T} := by
  have : {ω : Bond → Bool | x ∈ disc w ω T} = {ω | x ∈ cluster ω w} ∪
      ⋃ p : Bond × Bool, ⋃ (_ : p ∈ T ∧ p.2 = true), ⋃ u : Site, ⋃ (_ : u ∈ p.1.1),
        {ω | x ∈ cluster ω u} := by
    ext ω
    simp only [disc, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro (h | ⟨p, hp, hp2, u, hu, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, ⟨hp, hp2⟩, u, hu, hx⟩
    · rintro (h | ⟨p, ⟨hp, hp2⟩, u, hu, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, hp2, u, hu, hx⟩
  rw [this]
  exact (measurableSet_mem_cluster' x w).union (MeasurableSet.iUnion fun p =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
      measurableSet_mem_cluster' x u)

/-- Candidate oriented bonds for the next test. -/
def Cand (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) (q : Site × Site) : Prop :=
  q.1 ≠ q.2 ∧ 0 < bondRate L (mkBond q.1 q.2) ∧ mkBond q.1 q.2 ∉ T.map Prod.fst ∧
    q.1 ∈ disc w ω T ∧ q.2 ∉ disc w ω T

theorem measurableSet_cand (L : ℕ) (w : Site) (T : Tr) (q : Site × Site) :
    MeasurableSet {ω : Bond → Bool | Cand L w ω T q} := by
  have : {ω : Bond → Bool | Cand L w ω T q} =
      {ω | q.1 ∈ disc w ω T} ∩ {ω | q.2 ∈ disc w ω T}ᶜ ∩
        {_ω | q.1 ≠ q.2 ∧ 0 < bondRate L (mkBond q.1 q.2) ∧ mkBond q.1 q.2 ∉ T.map Prod.fst} := by
    ext ω
    simp only [Cand, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    tauto
  rw [this]
  exact ((measurableSet_mem_disc w T _).inter (measurableSet_mem_disc w T _).compl).inter
    (MeasurableSet.const _)

noncomputable def enc : Site × Site → ℕ := Classical.choose (Countable.exists_injective_nat _)

theorem enc_inj : Function.Injective enc := Classical.choose_spec (Countable.exists_injective_nat _)

theorem exists_min_cand {P : Site × Site → Prop} (h : ∃ q, P q) :
    ∃ q, P q ∧ ∀ r, P r → enc q ≤ enc r := by
  classical
  have hex : ∃ n, ∃ q, P q ∧ enc q = n := by
    obtain ⟨q, hq⟩ := h
    exact ⟨_, q, hq, rfl⟩
  obtain ⟨q, hq, hqn⟩ := Nat.find_spec hex
  refine ⟨q, hq, fun r hr => ?_⟩
  rw [hqn]
  exact Nat.find_min' hex ⟨r, hr, rfl⟩

/-- The oriented bond chosen next. -/
noncomputable def pick (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) : Option (Site × Site) :=
  open Classical in
  if h : ∃ q, Cand L w ω T q then some (Classical.choose (exists_min_cand h)) else none

theorem pick_eq_some_iff (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) (q : Site × Site) :
    pick L w ω T = some q ↔ Cand L w ω T q ∧ ∀ r, Cand L w ω T r → enc q ≤ enc r := by
  classical
  unfold pick
  constructor
  · intro h
    by_cases hc : ∃ q, Cand L w ω T q
    · simp only [hc, ↓reduceDIte] at h
      have := Classical.choose_spec (exists_min_cand hc)
      rw [Option.some.injEq] at h
      rw [← h]
      exact this
    · simp only [hc, ↓reduceDIte] at h
      simp at h
  · rintro ⟨hq, hmin⟩
    have hc : ∃ q, Cand L w ω T q := ⟨q, hq⟩
    simp only [hc, ↓reduceDIte]
    have hs := Classical.choose_spec (exists_min_cand hc)
    congr 1
    apply enc_inj
    exact le_antisymm (hs.2 q hq) (hmin _ hs.1)

theorem pick_eq_none_iff (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) :
    pick L w ω T = none ↔ ∀ q, ¬ Cand L w ω T q := by
  classical
  unfold pick
  by_cases hc : ∃ q, Cand L w ω T q
  · simp only [hc, ↓reduceDIte]
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact hc
  · simp only [hc, ↓reduceDIte]
    simpa using hc

theorem measurableSet_pick_eq_some (L : ℕ) (w : Site) (T : Tr) (q : Site × Site) :
    MeasurableSet {ω : Bond → Bool | pick L w ω T = some q} := by
  have : {ω : Bond → Bool | pick L w ω T = some q} =
      {ω | Cand L w ω T q} ∩ ⋂ r : Site × Site,
        ({ω | Cand L w ω T r}ᶜ ∪ {_ω | enc q ≤ enc r}) := by
    ext ω
    simp only [pick_eq_some_iff, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff]
    refine and_congr_right fun _ => forall_congr' fun r => ?_
    tauto
  rw [this]
  exact (measurableSet_cand L w T q).inter (MeasurableSet.iInter fun r =>
    (measurableSet_cand L w T r).compl.union (MeasurableSet.const _))

/-! ### Generic transcript runs -/

/-- One exploration step. -/
def stp (nx : (Bond → Bool) → Tr → Option Bond) (ω : Om) (T : Tr) : Tr :=
  (nx ω.1 T).elim T (fun e => T ++ [(e, ω.2 e)])

/-- The transcript after `n` steps. -/
def runF (nx : (Bond → Bool) → Tr → Option Bond) (ω : Om) (n : ℕ) : Tr :=
  (stp nx ω)^[n] []

variable (nx : (Bond → Bool) → Tr → Option Bond)

theorem runF_succ (ω : Om) (n : ℕ) : runF nx ω (n + 1) = stp nx ω (runF nx ω n) :=
  Function.iterate_succ_apply' _ _ _

theorem stp_prefix (ω : Om) (T : Tr) : T <+: stp nx ω T := by
  unfold stp
  cases nx ω.1 T with
  | none => exact List.prefix_refl _
  | some e => exact List.prefix_append _ _

theorem runF_prefix (ω : Om) {i j : ℕ} (h : i ≤ j) : runF nx ω i <+: runF nx ω j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [runF_succ]; exact ih.trans (stp_prefix nx ω _)

theorem runF_snd (ω : Om) (n : ℕ) : ∀ p ∈ runF nx ω n, ω.2 p.1 = p.2 := by
  induction n with
  | zero => intro p hp; simp [runF] at hp
  | succ n ih =>
    rw [runF_succ]
    intro p hp
    unfold stp at hp
    cases hn : nx ω.1 (runF nx ω n) with
    | none => rw [hn] at hp; exact ih p hp
    | some e =>
      rw [hn] at hp
      simp only [Option.elim_some, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih p hp
      · rfl

theorem runF_congr (ω ω' : Om) (h1 : ω.1 = ω'.1) (n : ℕ)
    (h2 : ∀ b ∈ (runF nx ω n).map Prod.fst, ω.2 b = ω'.2 b) :
    runF nx ω' n = runF nx ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsub : ∀ b ∈ (runF nx ω n).map Prod.fst, ω.2 b = ω'.2 b := fun b hb =>
      h2 b (((runF_prefix nx ω (Nat.le_succ n)).map Prod.fst).subset hb)
    have ih' := ih hsub
    rw [runF_succ, runF_succ, ih']
    unfold stp
    rw [← h1]
    cases hn : nx ω.1 (runF nx ω n) with
    | none => rfl
    | some e =>
      simp only [Option.elim_some]
      have := h2 e (by
        rw [runF_succ]
        unfold stp
        rw [hn]
        simp)
      rw [this]

theorem measurableSet_runF (hnx : ∀ T e, MeasurableSet {ω : Bond → Bool | nx ω T = some e})
    (n : ℕ) (T : Tr) : MeasurableSet {ω : Om | runF nx ω n = T} := by
  have hm1 : ∀ T e, MeasurableSet {ω : Om | nx ω.1 T = some e} := fun T e =>
    measurable_fst (hnx T e)
  have hstp : ∀ T' T, MeasurableSet {ω : Om | stp nx ω T' = T} := by
    intro T' T
    have : {ω : Om | stp nx ω T' = T} =
        ({ω : Om | ∀ e, nx ω.1 T' ≠ some e} ∩ {_ω | T' = T}) ∪
          ⋃ e : Bond, ({ω : Om | nx ω.1 T' = some e} ∩
            {ω | T' ++ [(e, ω.2 e)] = T}) := by
      ext ω
      simp only [stp, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
      cases hn : nx ω.1 T' with
      | none => simp
      | some e =>
        simp only [Option.elim_some, Option.some.injEq]
        constructor
        · intro h; exact Or.inr ⟨e, rfl, h⟩
        · rintro (⟨h, _⟩ | ⟨e', he', h⟩)
          · exact absurd rfl (h e)
          · rw [← he'] at *; exact h
    rw [this]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun e => (hm1 T' e).inter ?_)
    · refine MeasurableSet.inter ?_ (MeasurableSet.const _)
      have : {ω : Om | ∀ e, nx ω.1 T' ≠ some e} = (⋃ e, {ω : Om | nx ω.1 T' = some e})ᶜ := by
        ext ω; simp
      rw [this]
      exact (MeasurableSet.iUnion fun e => hm1 T' e).compl
    · have : {ω : Om | T' ++ [(e, ω.2 e)] = T} =
          (fun ω : Om => ω.2 e) ⁻¹' {b : Bool | T' ++ [(e, b)] = T} := rfl
      rw [this]
      exact (measurable_pi_apply e |>.comp measurable_snd) (MeasurableSet.of_discrete)
  induction n generalizing T with
  | zero =>
    show MeasurableSet {_ω : Om | ([] : Tr) = T}
    exact MeasurableSet.const _
  | succ n ih =>
    have : {ω : Om | runF nx ω (n + 1) = T} =
        ⋃ T' : Tr, {ω : Om | runF nx ω n = T'} ∩ {ω | stp nx ω T' = T} := by
      ext ω
      simp only [runF_succ, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨T', h1, h2⟩; rw [h1]; exact h2
    rw [this]
    exact MeasurableSet.iUnion fun T' => (ih T').inter (hstp T' T)

/-! ### The exploration rule -/

noncomputable def nextF (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) : Option Bond :=
  (pick L w ω T).map fun q => mkBond q.1 q.2

noncomputable def farF (L : ℕ) (w : Site) (ω : Bond → Bool) (T : Tr) : Site :=
  (pick L w ω T).elim 0 Prod.snd

theorem measurableSet_pick_eq (L : ℕ) (w : Site) (T : Tr) (o : Option (Site × Site)) :
    MeasurableSet {ω : Bond → Bool | pick L w ω T = o} := by
  cases o with
  | some q => exact measurableSet_pick_eq_some L w T q
  | none =>
    have : {ω : Bond → Bool | pick L w ω T = none} =
        (⋃ q : Site × Site, {ω : Bond → Bool | pick L w ω T = some q})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h q; rw [h]; simp
      · intro h
        cases hp : pick L w ω T with
        | none => rfl
        | some q => exact absurd hp (h q)
    rw [this]
    exact (MeasurableSet.iUnion fun q => measurableSet_pick_eq_some L w T q).compl

theorem measurableSet_pick_fun {α : Type*} (L : ℕ) (w : Site) (T : Tr)
    (f : Option (Site × Site) → α) (a : α) :
    MeasurableSet {ω : Bond → Bool | f (pick L w ω T) = a} := by
  have : {ω : Bond → Bool | f (pick L w ω T) = a} =
      ⋃ o : Option (Site × Site), {ω : Bond → Bool | pick L w ω T = o} ∩ {_ω | f o = a} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨o, ho, h⟩; rw [ho]; exact h
  rw [this]
  exact MeasurableSet.iUnion fun o => (measurableSet_pick_eq L w T o).inter (MeasurableSet.const _)

theorem measurableSet_nextF (L : ℕ) (w : Site) (T : Tr) (e : Bond) :
    MeasurableSet {ω : Bond → Bool | nextF L w ω T = some e} :=
  measurableSet_pick_fun L w T
    (fun o : Option (Site × Site) => o.map fun q : Site × Site => mkBond q.1 q.2) (some e)

theorem measurableSet_farF (L : ℕ) (w : Site) (T : Tr) (z : Site) :
    MeasurableSet {ω : Bond → Bool | farF L w ω T = z} :=
  measurableSet_pick_fun L w T (fun o => o.elim 0 Prod.snd) z

theorem mkBond_eq {u v : Site} (h : u ≠ v) :
    mkBond u v = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
  Subtype.ext (mkBond_val h)

theorem nextF_eq_some {L : ℕ} {w : Site} {ω : Bond → Bool} {T : Tr} {e : Bond}
    (h : nextF L w ω T = some e) :
    ∃ q, pick L w ω T = some q ∧ Cand L w ω T q ∧ mkBond q.1 q.2 = e ∧ farF L w ω T = q.2 := by
  unfold nextF at h
  cases hp : pick L w ω T with
  | none => rw [hp] at h; simp at h
  | some q =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨q, rfl, ((pick_eq_some_iff _ _ _ _ _).1 hp).1, h, ?_⟩
    simp [farF, hp]

theorem nextF_spec {L : ℕ} {w : Site} {ω : Bond → Bool} {T : Tr} {e : Bond}
    (h : nextF L w ω T = some e) :
    0 < bondRate L e ∧ e ∉ T.map Prod.fst ∧ ∃ u ∈ disc w ω T,
      farF L w ω T ∉ disc w ω T ∧ e.1 = s(u, farF L w ω T) := by
  obtain ⟨q, -, hc, rfl, hf⟩ := nextF_eq_some h
  obtain ⟨hne, hr, hn, hu, hv⟩ := hc
  refine ⟨hr, hn, q.1, hu, hf ▸ hv, ?_⟩
  rw [mkBond_val hne, hf]

theorem nextF_eq_none {L : ℕ} {w : Site} {ω : Bond → Bool} {T : Tr}
    (h : nextF L w ω T = none) : ∀ q, ¬ Cand L w ω T q := by
  rw [← pick_eq_none_iff]
  unfold nextF at h
  cases hp : pick L w ω T with
  | none => rfl
  | some q => rw [hp] at h; simp at h

theorem nextF_ne_none_of_cand {L : ℕ} {w : Site} {ω : Bond → Bool} {T : Tr} {q : Site × Site}
    (h : Cand L w ω T q) : nextF L w ω T ≠ none := fun h' => nextF_eq_none h' q h

/-! ### Cluster facts -/

theorem mem_cluster_of_bond {ω : Bond → Bool} {x u v : Site} (e : Bond) (he : e.1 = s(u, v))
    (hu : u ∈ cluster ω x) (hopen : ω e = true) : v ∈ cluster ω x := by
  have hne : u ≠ v := by
    intro h
    apply e.2
    rw [he, Sym2.mk_isDiag_iff]
    exact h
  have : e = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext he
  subst this
  exact Relation.ReflTransGen.tail hu ⟨hne, hopen⟩

theorem exists_exit {η : Bond → Bool} {D : Set Site} {x y : Site} (hx : x ∈ D)
    (hy : y ∈ cluster η x) (hyD : y ∉ D) :
    ∃ u ∈ D, ∃ v ∉ D, ∃ h : u ≠ v, η ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
  induction hy with
  | refl => exact absurd hx hyD
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ D
    · exact ⟨b, hb, c, hyD, hbc.1, hbc.2⟩
    · exact ih hb

theorem mem_disc_of_mem {w : Site} {ω : Bond → Bool} {T : Tr} {p : Bond × Bool} (hp : p ∈ T)
    (h2 : p.2 = true) {u : Site} (hu : u ∈ p.1.1) : cluster ω u ⊆ disc w ω T :=
  fun _ hx => Or.inr ⟨p, hp, h2, u, hu, hx⟩

theorem disc_mono {w : Site} {ω : Bond → Bool} {T T' : Tr} (h : T <+: T') :
    disc w ω T ⊆ disc w ω T' := by
  rintro x (hx | ⟨p, hp, h2, u, hu, hx⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨p, h.subset hp, h2, u, hu, hx⟩

theorem cluster_subset_disc {w : Site} {ω : Bond → Bool} {T : Tr} {x : Site}
    (hx : x ∈ disc w ω T) : cluster ω x ⊆ disc w ω T := by
  rcases hx with hx | ⟨p, hp, h2, u, hu, hx⟩
  · intro y hy
    rw [cluster_eq_of_mem hx] at hy
    exact Or.inl hy
  · intro y hy
    rw [cluster_eq_of_mem hx] at hy
    exact Or.inr ⟨p, hp, h2, u, hu, hy⟩

/-- The terminal configuration. -/
def supC (ω : Om) : Bond → Bool := fun e => ω.1 e || ω.2 e

theorem cluster_le_supC (ω : Om) (x : Site) : cluster ω.1 x ⊆ cluster (supC ω) x :=
  cluster_mono (fun e => Bool.le_iff_imp.2 fun h => by simp [supC, h]) x

/-! ### Invariants of the run -/

section Run

variable (L : ℕ) (w : Site) (ω : Om)

theorem stp_eq_of_some {T : Tr} {e : Bond} (h : nextF L w ω.1 T = some e) :
    stp (nextF L w) ω T = T ++ [(e, ω.2 e)] := by
  unfold stp
  rw [h]
  rfl

theorem stp_eq_of_none {T : Tr} (h : nextF L w ω.1 T = none) :
    stp (nextF L w) ω T = T := by
  unfold stp
  rw [h]
  rfl

theorem disc_sub_terminal {T : Tr}
    (hinv : ∀ p ∈ T, p.2 = true → ∀ u ∈ p.1.1, u ∈ cluster (supC ω) w) :
    disc w ω.1 T ⊆ cluster (supC ω) w := by
  rintro x (hx | ⟨p, hp, h2, u, hu, hx⟩)
  · exact cluster_le_supC ω w hx
  · have hu' := hinv p hp h2 u hu
    have := cluster_le_supC ω u hx
    rwa [cluster_eq_of_mem hu'] at this

theorem supC_open {e : Bond} (h : ω.2 e = true) : supC ω e = true := by
  simp [supC, h]

theorem endpoint_mem_terminal {T : Tr} {e : Bond} {q : Site × Site}
    (hinv : ∀ p ∈ T, p.2 = true → ∀ u ∈ p.1.1, u ∈ cluster (supC ω) w)
    (hc : Cand L w ω.1 T q) (hq : mkBond q.1 q.2 = e) (ho : ω.2 e = true) :
    q.1 ∈ cluster (supC ω) w ∧ q.2 ∈ cluster (supC ω) w := by
  have h1 : q.1 ∈ cluster (supC ω) w := disc_sub_terminal w ω hinv hc.2.2.2.1
  refine ⟨h1, mem_cluster_of_bond e ?_ h1 (supC_open ω ho)⟩
  rw [← hq, mkBond_val hc.1]

theorem inv_term (n : ℕ) :
    ∀ p ∈ runF (nextF L w) ω n, p.2 = true → ∀ u ∈ p.1.1, u ∈ cluster (supC ω) w := by
  induction n with
  | zero => intro p hp; simp [runF] at hp
  | succ n ih =>
    rw [runF_succ]
    cases hn : nextF L w ω.1 (runF (nextF L w) ω n) with
    | none => rw [stp_eq_of_none L w ω hn]; exact ih
    | some e =>
      rw [stp_eq_of_some L w ω hn]
      intro p hp h2 u hu
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih p hp h2 u hu
      · obtain ⟨q, -, hc, hq, -⟩ := nextF_eq_some hn
        obtain ⟨h1, h2'⟩ := endpoint_mem_terminal L w ω ih hc hq h2
        rw [← hq, mkBond_val hc.1] at hu
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        · exact h1
        · exact h2'

theorem disc_run_sub (n : ℕ) : disc w ω.1 (runF (nextF L w) ω n) ⊆ cluster (supC ω) w :=
  disc_sub_terminal w ω (inv_term L w ω n)

theorem earlier_sub {n : ℕ} {e : Bond} (hn : nextF L w ω.1 (runF (nextF L w) ω n) = some e)
    (ho : ω.2 e = true) :
    cluster ω.1 (farF L w ω.1 (runF (nextF L w) ω n)) ⊆ cluster (supC ω) w := by
  obtain ⟨q, -, hc, hq, hf⟩ := nextF_eq_some hn
  obtain ⟨-, h2⟩ := endpoint_mem_terminal L w ω (inv_term L w ω n) hc hq ho
  rw [hf]
  intro y hy
  have := cluster_le_supC ω _ hy
  rwa [cluster_eq_of_mem h2] at this

theorem earlier_disjoint {i j : ℕ} (hij : i < j) {e e' : Bond}
    (hi : nextF L w ω.1 (runF (nextF L w) ω i) = some e) (ho : ω.2 e = true)
    (hj : nextF L w ω.1 (runF (nextF L w) ω j) = some e') :
    Disjoint (cluster ω.1 (farF L w ω.1 (runF (nextF L w) ω i)))
      (cluster ω.1 (farF L w ω.1 (runF (nextF L w) ω j))) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  obtain ⟨-, -, u, -, hfi, he⟩ := nextF_spec hi
  obtain ⟨-, -, u', -, hfj, -⟩ := nextF_spec hj
  have hsucc : runF (nextF L w) ω (i + 1) = runF (nextF L w) ω i ++ [(e, ω.2 e)] := by
    rw [runF_succ, stp_eq_of_some L w ω hi]
  have hpre := runF_prefix (nextF L w) ω (Nat.succ_le_of_lt hij)
  have hmem : (e, ω.2 e) ∈ runF (nextF L w) ω j := by
    apply hpre.subset
    rw [hsucc]
    simp
  have hfar : farF L w ω.1 (runF (nextF L w) ω i) ∈ e.1 := by
    rw [he]; exact Sym2.mem_mk_right _ _
  have hsub := mem_disc_of_mem (w := w) (ω := ω.1) hmem ho hfar hzi
  apply hfj
  have hzj' : farF L w ω.1 (runF (nextF L w) ω j) ∈ cluster ω.1 z := by
    rw [mem_cluster_comm]; exact hzj
  exact cluster_subset_disc hsub hzj'

end Run

/-! ### Finiteness and termination -/

theorem bondRate_mk (L : ℕ) (a b : Site) (h : ¬ (s(a, b)).IsDiag) :
    bondRate L ⟨s(a, b), h⟩ = interaction L (b - a) := rfl

theorem finite_bonds (L : ℕ) {F : Set Site} (hF : F.Finite) :
    {e : Bond | 0 < bondRate L e ∧ ∃ u ∈ e.1, u ∈ F}.Finite := by
  have hB : (Set.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))).Finite := Set.finite_Icc _ _
  refine ((hF.prod hB).image (fun p : Site × Site => mkBond p.1 (p.1 + p.2))).subset ?_
  rintro ⟨e, he⟩ ⟨hr, u, hu, huF⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
    rw [bondRate_mk, interaction_eq_ite] at hr
    have hc : b - a ≠ 0 ∧ ∀ i, |(b - a) i| ≤ (L : ℤ) := by
      by_contra hcon
      simp only [hcon, ↓reduceIte] at hr
      exact lt_irrefl _ hr
    have hb1 : b - a ∈ Set.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · exact (abs_le.1 (hc.2 i)).1
      · exact (abs_le.1 (hc.2 i)).2
    have hb2 : a - b ∈ Set.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := abs_le.1 (hc.2 i)
        simp only [Pi.sub_apply] at this ⊢
        linarith [this.2]
      · have := abs_le.1 (hc.2 i)
        simp only [Pi.sub_apply] at this ⊢
        linarith [this.1]
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · refine ⟨(u, b - u), ⟨huF, hb1⟩, ?_⟩
      simp only [add_sub_cancel]
      exact (mkBond_eq hab).trans rfl
    · refine ⟨(u, a - u), ⟨huF, hb2⟩, ?_⟩
      simp only [add_sub_cancel]
      rw [mkBond_eq hab.symm]
      exact Subtype.ext Sym2.eq_swap

theorem exists_stop (L : ℕ) (w : Site) (ω : Om) (hfin : (cluster (supC ω) w).Finite) :
    ∃ N, nextF L w ω.1 (runF (nextF L w) ω N) = none := by
  by_contra hcon
  push Not at hcon
  have hS := finite_bonds L hfin
  have key : ∀ n, (runF (nextF L w) ω n).length = n ∧
      ((runF (nextF L w) ω n).map Prod.fst).Nodup ∧
      ∀ p ∈ runF (nextF L w) ω n, p.1 ∈ {e : Bond | 0 < bondRate L e ∧
        ∃ u ∈ e.1, u ∈ cluster (supC ω) w} := by
    intro n
    induction n with
    | zero => simp [runF]
    | succ n ih =>
      obtain ⟨hl, hnd, hmem⟩ := ih
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (hcon n)
      obtain ⟨hr, hnot, u, hu, hfar, hue⟩ := nextF_spec he
      rw [runF_succ, stp_eq_of_some L w ω he]
      refine ⟨by simp [hl], ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rw [hb] at *
        rintro rfl
        exact hnot ha
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hmem p hp
        · exact ⟨hr, u, by rw [hue]; exact Sym2.mem_mk_left _ _,
            disc_run_sub L w ω n hu⟩
  obtain ⟨hl, hnd, hmem⟩ := key (hS.toFinset.card + 1)
  have hsub : ((runF (nextF L w) ω (hS.toFinset.card + 1)).map Prod.fst).toFinset ⊆ hS.toFinset := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact hS.mem_toFinset.2 (hmem p hp)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hl] at this
  omega

theorem disc_eq_terminal (L : ℕ) (w : Site) (ω : Om) {N : ℕ}
    (hN : nextF L w ω.1 (runF (nextF L w) ω N) = none)
    (hpos : ∀ e, ω.2 e = true → 0 < bondRate L e) :
    disc w ω.1 (runF (nextF L w) ω N) = cluster (supC ω) w := by
  apply Set.Subset.antisymm (disc_run_sub L w ω N)
  intro z hz
  by_contra hzD
  have hw : w ∈ disc w ω.1 (runF (nextF L w) ω N) := Or.inl (mem_cluster_self _ _)
  obtain ⟨u, hu, v, hv, h, hopen⟩ := exists_exit hw hz hzD
  set b : Bond := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ with hb
  have hopen' : ω.1 b = true ∨ ω.2 b = true := by
    have : supC ω b = true := hopen
    simpa [supC] using this
  rcases hopen' with h1 | h2
  · have : v ∈ cluster ω.1 u := mem_cluster_of_bond b rfl (mem_cluster_self _ _) h1
    exact hv (cluster_subset_disc hu this)
  · have hrate := hpos b h2
    have hmk : mkBond u v = b := mkBond_eq h
    refine nextF_ne_none_of_cand (q := (u, v)) ⟨h, by rw [hmk]; exact hrate, ?_, hu, hv⟩ hN
    rw [hmk]
    intro hmem
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
    have hp2 := runF_snd (nextF L w) ω N p hp
    rw [hpe, h2] at hp2
    have hvp : v ∈ p.1.1 := by rw [hpe]; exact Sym2.mem_mk_right _ _
    exact hv (mem_disc_of_mem hp hp2.symm hvp (mem_cluster_self _ _))

theorem tested_false (L : ℕ) (w : Site) (ω : Om) {N : ℕ}
    (hN : nextF L w ω.1 (runF (nextF L w) ω N) = none)
    (hpos : ∀ e, ω.2 e = true → 0 < bondRate L e)
    (e : Bond) (u v : Site) (he : e.1 = s(u, v)) (hr : 0 < bondRate L e)
    (hu : u ∈ cluster (supC ω) w) (hv : v ∉ cluster (supC ω) w) :
    (e, false) ∈ runF (nextF L w) ω N := by
  have hD := disc_eq_terminal L w ω hN hpos
  have hne : u ≠ v := by
    intro h; apply e.2; rw [he, Sym2.mk_isDiag_iff]; exact h
  have hmk : mkBond u v = e := (mkBond_eq hne).trans (Subtype.ext he.symm)
  have hnot : e ∈ (runF (nextF L w) ω N).map Prod.fst := by
    by_contra hcon
    exact nextF_ne_none_of_cand (q := (u, v))
      ⟨hne, by rw [hmk]; exact hr, by rw [hmk]; exact hcon, by rw [hD]; exact hu,
        by rw [hD]; exact hv⟩ hN
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hnot
  have hp2 := runF_snd (nextF L w) ω N p hp
  cases hb : p.2 with
  | false => rw [hb] at hp2; convert hp using 1; exact Prod.ext rfl hb.symm
  | true =>
    exfalso
    rw [hb] at hp2
    have hvp : v ∈ p.1.1 := by rw [he]; exact Sym2.mem_mk_right _ _
    apply hv
    rw [← hD]
    exact mem_disc_of_mem hp hb hvp (mem_cluster_self _ _)

/-! ### The weighted sum bound -/

theorem tsum_subtype_finite (f : Site → ℝ) (Tf : Finset Site) (C : Set Site)
    (hC : C ⊆ (Tf : Set Site)) : ∑' v : C, f v = ∑ v ∈ Tf, C.indicator f v := by
  rw [tsum_subtype]
  exact tsum_eq_sum fun v hv => Set.indicator_of_notMem (fun h => hv (Finset.mem_coe.1 (hC h))) _

theorem sum_Hg_le (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (Cs : ℕ → Set Site) (I : Finset ℕ)
    (Tm : Set Site) (hTm : Tm.Finite) (hsub : ∀ i ∈ I, Cs i ⊆ Tm)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Cs i) (Cs j)) :
    ∑ i ∈ I, ∑' v : Cs i, f v ≤ ∑' v : Tm, f v := by
  have hTf : Tm ⊆ (hTm.toFinset : Set Site) := by
    intro x hx; simpa using hx
  rw [tsum_subtype_finite f hTm.toFinset Tm hTf]
  calc ∑ i ∈ I, ∑' v : Cs i, f v
      = ∑ i ∈ I, ∑ v ∈ hTm.toFinset, (Cs i).indicator f v :=
        Finset.sum_congr rfl fun i hi =>
          tsum_subtype_finite f hTm.toFinset (Cs i) ((hsub i hi).trans hTf)
    _ = ∑ v ∈ hTm.toFinset, ∑ i ∈ I, (Cs i).indicator f v := Finset.sum_comm
    _ ≤ ∑ v ∈ hTm.toFinset, Tm.indicator f v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvT : v ∈ Tm := by simpa using hv
        rw [Set.indicator_of_mem hvT]
        by_cases h : ∃ i ∈ I, v ∈ Cs i
        · obtain ⟨i0, hi0, hv0⟩ := h
          rw [Finset.sum_eq_single i0]
          · rw [Set.indicator_of_mem hv0]
          · intro j hj hji
            apply Set.indicator_of_notMem
            intro hvj
            exact (Set.disjoint_left.1 (hdisj j hj i0 hi0 hji)) hvj hv0
          · intro h; exact absurd hi0 h
        · push Not at h
          rw [Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i hi) _]
          exact hf v

theorem sum_bound (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 < a) (N : ℕ)
    (X : ℕ → ℝ) (E : ℕ → Set Site) (T : Set Site) (hT : T.Finite)
    (hX : ∀ i, X i = 0 ∨ X i = 1)
    (hsub : ∀ i < N, X i = 1 → E i ⊆ T)
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → X i = 1 → X j = 1 → Disjoint (E i) (E j)) :
    a * ∑ i ∈ Finset.range N, X i * min ((∑' v : E i, f v) / a) 1 ≤ ∑' v : T, f v := by
  classical
  set I := (Finset.range N).filter (fun i => X i = 1) with hI
  have h1 : a * ∑ i ∈ Finset.range N, X i * min ((∑' v : E i, f v) / a) 1 ≤
      ∑ i ∈ I, ∑' v : E i, f v := by
    rw [Finset.mul_sum, hI, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hX i with h | h
    · rw [h]; simp
    · rw [h]
      simp only [ite_true, one_mul]
      calc a * min ((∑' v : E i, f v) / a) 1 ≤ a * ((∑' v : E i, f v) / a) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
        _ = ∑' v : E i, f v := by field_simp
  refine h1.trans (sum_Hg_le f hf E I T hT ?_ ?_)
  · intro i hi
    rw [hI, Finset.mem_filter, Finset.mem_range] at hi
    exact hsub i hi.1 hi.2
  · intro i hi j hj hij
    rw [hI, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hdisj i hi.1 j hj.1 hij hi.2 hj.2

end Auxiliary218

end Z6

end
