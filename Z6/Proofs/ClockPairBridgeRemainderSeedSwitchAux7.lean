module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux2
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux4
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux6
import all Z6.Proofs.PathSwitchingCollapseIdentityAux

/-! # Clusters of the switched configuration -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

/-- Closing a set of bonds that avoids the cluster of `a` does not change it. -/
theorem cluster_close_avoid (ω : Bond → Bool) (T : Set Bond) (a : Site)
    (h : ∀ e ∈ T, ∀ s ∈ e.val, s ∉ cluster ω a) :
    cluster (fun e => if e ∈ T then false else ω e) a = cluster ω a := by
  apply Set.Subset.antisymm
  · exact cluster_mono (fun e => by simp only; split <;> simp) a
  · intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w hu hab ih =>
      obtain ⟨hne, ho⟩ := hab
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      have hn : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∉ T := by
        intro hT
        exact h _ hT u (by simp) hu
      simp only [hn, ite_false]
      exact ho

/-- If the closed cluster is disjoint from the closed bonds, it is the open cluster. -/
theorem cluster_close_avoid' (ω : Bond → Bool) (T : Set Bond) (a : Site)
    (h : ∀ e ∈ T, ∀ s ∈ e.val, s ∉ cluster (fun e => if e ∈ T then false else ω e) a) :
    cluster ω a = cluster (fun e => if e ∈ T then false else ω e) a := by
  apply Set.Subset.antisymm
  · refine cluster_subset _ (Relation.ReflTransGen.refl) ?_
    intro u w hu hne ho
    have hn : (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∉ T := by
      intro hT
      exact h _ hT u (by simp) hu
    have : (fun e => if e ∈ T then false else ω e) ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
      simp only [hn, ite_false]; exact ho
    exact Relation.ReflTransGen.tail hu ⟨hne, this⟩
  · exact cluster_mono (fun e => by simp only; split <;> simp) a

theorem finRotate_val (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (finRotate N i).val = if i.val + 1 = N then 0 else i.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · simp [h]
  · have : i.val + 1 ≠ m + 1 := fun h' => h (Fin.ext (by simpa using h'))
    have h2 : i.val ≠ m := fun h' => this (by omega)
    simp [h, h2]

theorem ends_snd_val (k : ℕ) (hk : 0 < k) (e : Fin (ContactGraph.cycle k).m) :
    ((ContactGraph.cycle k).ends e).2.val = if e.val + 1 = 2 * k then 0 else e.val + 1 :=
  finRotate_val (2 * k) (by omega) e

/-- The next position of an interior contact. -/
@[expose] def nxt (k : ℕ) (e : Inside k) : Fin (ContactGraph.cycle k).n := ⟨e.1.val + 1, e.2.2⟩

theorem ends_inside (k : ℕ) (e : Inside k) :
    (ContactGraph.cycle k).ends e.1 = (⟨e.1.val, e.1.isLt⟩, nxt k e) := by
  refine Prod.ext rfl ?_
  refine Fin.ext ?_
  have hk : 0 < k := by have := e.2.2; have := e.1.isLt; simp only [ContactGraph.cycle] at *; omega
  rw [ends_snd_val k hk]
  have : e.1.val + 1 ≠ 2 * k := by have := e.2.2; simp only [ContactGraph.cycle] at this; omega
  simp [this, nxt]

theorem tcond_valid {L k : ℕ} {r : Fin (ContactGraph.cycle k).n}
    {a : Fin (ContactGraph.cycle k).n → ℕ} {cfg : Bond → Bool}
    {A : Fin (ContactGraph.cycle k).n → Finset Site}
    {ℓ : Fin (ContactGraph.cycle k).m → Site × Site}
    {v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site} {R : Inside k ↪ Bond}
    (h : Tcond L k r a cfg A ℓ v R) : closedBy k cfg R ∈ Auxiliary556.valid A :=
  ⟨h.1.2, h.2.1⟩

theorem tcond_left {L k : ℕ} {r : Fin (ContactGraph.cycle k).n}
    {a : Fin (ContactGraph.cycle k).n → ℕ} {cfg : Bond → Bool}
    {A : Fin (ContactGraph.cycle k).n → Finset Site}
    {ℓ : Fin (ContactGraph.cycle k).m → Site × Site}
    {v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site} {R : Inside k ↪ Bond}
    (h : Tcond L k r a cfg A ℓ v R) (e : Inside k) :
    (ℓ e.1).1 ∈ A ⟨e.1.val, e.1.isLt⟩ := by
  have := (h.2.2.2.1 e.1).1
  rwa [ends_inside] at this

theorem tcond_right {L k : ℕ} {r : Fin (ContactGraph.cycle k).n}
    {a : Fin (ContactGraph.cycle k).n → ℕ} {cfg : Bond → Bool}
    {A : Fin (ContactGraph.cycle k).n → Finset Site}
    {ℓ : Fin (ContactGraph.cycle k).m → Site × Site}
    {v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site} {R : Inside k ↪ Bond}
    (h : Tcond L k r a cfg A ℓ v R) (e : Inside k) :
    (ℓ e.1).2 ∈ A (nxt k e) := by
  have := (h.2.2.2.1 e.1).2
  rwa [ends_inside] at this

/-- The seed piece is the cluster of the origin in the original configuration. -/
theorem tcond_seed {L k : ℕ} {r : Fin (ContactGraph.cycle k).n}
    {a : Fin (ContactGraph.cycle k).n → ℕ} {cfg : Bond → Bool}
    {A : Fin (ContactGraph.cycle k).n → Finset Site}
    {ℓ : Fin (ContactGraph.cycle k).m → Site × Site}
    {v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site} {R : Inside k ↪ Bond}
    (h : Tcond L k r a cfg A ℓ v R) (hr : r.val = 0) :
    cluster cfg 0 = (A r : Set Site) := by
  have hv := tcond_valid h
  have hc : (A r : Set Site) = cluster (closedBy k cfg R) 0 := Auxiliary556.component (hv.2 r) h.1.1
  have key : cluster cfg 0 = cluster (closedBy k cfg R) 0 := by
    unfold closedBy
    refine cluster_close_avoid' cfg (Set.range R) 0 ?_
    rintro _ ⟨e, rfl⟩ t ht hcl
    change t ∈ cluster (closedBy k cfg R) 0 at hcl
    rw [← hc] at hcl
    have hRe := (h.2.2.1 e).2.2
    rw [hRe, Sym2.mem_iff] at ht
    rcases ht with rfl | rfl
    · have := Auxiliary556.same hv (tcond_left h e) (Finset.mem_coe.mp hcl)
      have := congrArg Fin.val this
      simp only [hr] at this
      have := e.2.1
      omega
    · have := Auxiliary556.same hv (tcond_right h e) (Finset.mem_coe.mp hcl)
      have := congrArg Fin.val this
      simp only [nxt, hr] at this
      omega
  rw [key, hc]

/-- The tuples of the switched integrand. -/
abbrev TT (k : ℕ) (a : Fin (ContactGraph.cycle k).n → ℕ) : Type :=
  (Fin (ContactGraph.cycle k).n → Finset Site) ×
    ((Fin (ContactGraph.cycle k).m → Site × Site) ×
      (((i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site) × (Inside k ↪ Bond)))

/-- The tuples of the labelled count. -/
abbrev Psi (q : ℕ) : Type :=
  Site × Site × Site × Site × Site × Site × Auxiliary556.Tuple (q + 1) × (Fin q → Bond)

/-- The conditions of the labelled count summand. -/
@[expose] def PsiCond (ω : Bond → Bool) (U : Finset Site) (q : ℕ) : Psi q → Prop
  | (b, c, x, y, x', y', A', p) =>
    b ∈ U ∧ c ∈ U ∧ x ∉ U ∧ y ∉ U ∧ x' ∈ A' 0 ∧ y' ∈ A' (Fin.last q) ∧
    (∀ e ∈ Finset.univ.image p, ω e = true) ∧
    (∀ i : Fin q, ∃ a ∈ A' i.castSucc, ∃ b ∈ A' i.succ, (p i).val = s(a, b)) ∧
    Auxiliary107.setBonds (Finset.univ.image p) false ω ∈ Auxiliary556.before (pathUnion A') x y A'

/-- The interior contact of index `j + 1`. -/
@[expose] def insd (k q : ℕ) (hk : 2 * k = q + 2) (j : Fin q) : Inside k :=
  ⟨⟨j.val + 1, by have := j.isLt; show _ < 2 * k; omega⟩,
    by have := j.isLt; show 0 < j.val + 1 ∧ j.val + 1 + 1 < 2 * k; omega⟩

/-- Decoding a tuple of the switched integrand. -/
@[expose] def decode {k q : ℕ} (hk : 2 * k = q + 2) (a : Fin (ContactGraph.cycle k).n → ℕ)
    (z : TT k a) : Psi q :=
  ((z.2.1 ⟨0, by show 0 < 2 * k; omega⟩).1, (z.2.1 ⟨q + 1, by show _ < 2 * k; omega⟩).2,
    (z.2.1 ⟨0, by show 0 < 2 * k; omega⟩).2, (z.2.1 ⟨q + 1, by show _ < 2 * k; omega⟩).1,
    if h : 0 < a ⟨1, by show 1 < 2 * k; omega⟩ then
      z.2.2.1 ⟨1, by show 1 < 2 * k; omega⟩ ⟨0, h⟩ else 0,
    if h : 0 < a ⟨q + 1, by show _ < 2 * k; omega⟩ then
      z.2.2.1 ⟨q + 1, by show _ < 2 * k; omega⟩ ⟨0, h⟩ else 0,
    fun j => z.1 ⟨j.val + 1, by have := j.isLt; show _ < 2 * k; omega⟩,
    fun j => z.2.2.2 (insd k q hk j))

/-- The marks of the clock cycle: one mark at positions `1` and `q + 1`. -/
structure Marks (k q : ℕ) (hk : 2 * k = q + 2) (a : Fin (ContactGraph.cycle k).n → ℕ) : Prop where
  at1 : a ⟨1, by show 1 < 2 * k; omega⟩ = 1
  atq : a ⟨q + 1, by show _ < 2 * k; omega⟩ = 1
  other : ∀ i : Fin (ContactGraph.cycle k).n, i.val ≠ 1 → i.val ≠ q + 1 → a i = 0

theorem insd_val (k q : ℕ) (hk : 2 * k = q + 2) (j : Fin q) : (insd k q hk j).1.val = j.val + 1 :=
  rfl

theorem insd_surj (k q : ℕ) (hk : 2 * k = q + 2) (e : Inside k) : ∃ j, insd k q hk j = e := by
  obtain ⟨⟨e, he⟩, h1, h2⟩ := e
  have h2' : e + 1 < 2 * k := h2
  have h1' : 0 < e := h1
  refine ⟨⟨e - 1, by omega⟩, ?_⟩
  refine Subtype.ext (Fin.ext ?_)
  show e - 1 + 1 = e
  omega

theorem closedBy_eq {k q : ℕ} (hk : 2 * k = q + 2) (cfg : Bond → Bool) (R : Inside k ↪ Bond) :
    closedBy k cfg R = Auxiliary107.setBonds (Finset.univ.image fun j => R (insd k q hk j)) false cfg := by
  funext e
  unfold closedBy Auxiliary107.setBonds
  have : e ∈ Set.range R ↔ e ∈ Finset.univ.image fun j => R (insd k q hk j) := by
    constructor
    · rintro ⟨e', rfl⟩
      obtain ⟨j, rfl⟩ := insd_surj k q hk e'
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · intro h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨_, rfl⟩
  simp only [this]

section tc
variable {L k : ℕ} {r : Fin (ContactGraph.cycle k).n}
    {a : Fin (ContactGraph.cycle k).n → ℕ} {cfg : Bond → Bool}
    {A : Fin (ContactGraph.cycle k).n → Finset Site}
    {ℓ : Fin (ContactGraph.cycle k).m → Site × Site}
    {v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site} {R : Inside k ↪ Bond}

theorem tcond_fst (h : Tcond L k r a cfg A ℓ v R) (e : Fin (ContactGraph.cycle k).m)
    (i : Fin (ContactGraph.cycle k).n) (hi : i.val = e.val) : (ℓ e).1 ∈ A i := by
  have := (h.2.2.2.1 e).1
  have hh : ((ContactGraph.cycle k).ends e).1 = i := Fin.ext hi.symm
  rwa [hh] at this

theorem tcond_snd (h : Tcond L k r a cfg A ℓ v R) (e : Fin (ContactGraph.cycle k).m)
    (i : Fin (ContactGraph.cycle k).n) (hk : 0 < k)
    (hi : i.val = if e.val + 1 = 2 * k then 0 else e.val + 1) : (ℓ e).2 ∈ A i := by
  have := (h.2.2.2.1 e).2
  have hh : ((ContactGraph.cycle k).ends e).2 = i := Fin.ext (by rw [ends_snd_val k hk, hi])
  rwa [hh] at this

theorem tcond_same (h : Tcond L k r a cfg A ℓ v R) {i j : Fin (ContactGraph.cycle k).n}
    {t : Site} (hi : t ∈ A i) (hj : t ∈ A j) : i = j :=
  Auxiliary556.same (tcond_valid h) hi hj

end tc

theorem psiCond_decode {L k q : ℕ} (hk : 2 * k = q + 2) {a : Fin (ContactGraph.cycle k).n → ℕ}
    (hm : Marks k q hk a) {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {cfg : Bond → Bool}
    {U : Finset Site} (hU : cluster cfg 0 = (U : Set Site)) {z : TT k a}
    (h : Tcond L k r a cfg z.1 z.2.1 z.2.2.1 z.2.2.2) : PsiCond cfg U q (decode hk a z) := by
  obtain ⟨A, ℓ, v, R⟩ := z
  change Tcond L k r a cfg A ℓ v R at h
  have hk0 : 0 < k := by omega
  have hAr : A r = U := by
    have := tcond_seed h hr
    rw [hU] at this
    exact (Finset.coe_inj.mp this).symm
  have hne1 : (⟨1, by show 1 < 2 * k; omega⟩ : Fin (ContactGraph.cycle k).n) ≠ r :=
    fun e => by have := congrArg Fin.val e; simp [hr] at this
  have hneq : (⟨q + 1, by show _ < 2 * k; omega⟩ : Fin (ContactGraph.cycle k).n) ≠ r :=
    fun e => by have := congrArg Fin.val e; simp [hr] at this
  have hr0 : r = ⟨0, by show 0 < 2 * k; omega⟩ := Fin.ext hr
  have hb : (ℓ ⟨0, by show 0 < 2 * k; omega⟩).1 ∈ U := by
    rw [← hAr, hr0]; exact tcond_fst h _ _ rfl
  have hx1 : (ℓ ⟨0, by show 0 < 2 * k; omega⟩).2 ∈ A ⟨1, by show 1 < 2 * k; omega⟩ :=
    tcond_snd h _ _ hk0 (by simp; omega)
  have hc : (ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).2 ∈ U := by
    rw [← hAr]
    exact tcond_snd h _ _ hk0 (by simp [hr]; omega)
  have hy1 : (ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).1 ∈ A ⟨q + 1, by show _ < 2 * k; omega⟩ :=
    tcond_fst h _ _ rfl
  have hv1 : (if h : 0 < a ⟨1, by show 1 < 2 * k; omega⟩ then
      v ⟨1, by show 1 < 2 * k; omega⟩ ⟨0, h⟩ else 0) ∈ A ⟨1, by show 1 < 2 * k; omega⟩ := by
    have hp : 0 < a ⟨1, by show 1 < 2 * k; omega⟩ := by rw [hm.at1]; omega
    simp only [hp, ↓reduceDIte]
    exact h.2.2.2.2 _ _
  have hvq : (if h : 0 < a ⟨q + 1, by show _ < 2 * k; omega⟩ then
      v ⟨q + 1, by show _ < 2 * k; omega⟩ ⟨0, h⟩ else 0) ∈ A ⟨q + 1, by show _ < 2 * k; omega⟩ := by
    have hp : 0 < a ⟨q + 1, by show _ < 2 * k; omega⟩ := by rw [hm.atq]; omega
    simp only [hp, ↓reduceDIte]
    exact h.2.2.2.2 _ _
  have hclosed := closedBy_eq (q := q) hk cfg R
  have hvalid : Auxiliary107.setBonds (Finset.univ.image fun j => R (insd k q hk j)) false cfg ∈
      Auxiliary556.valid (fun j : Fin (q + 1) => A ⟨j.val + 1, by have := j.isLt; show _ < 2 * k; omega⟩) := by
    rw [← hclosed]
    refine ⟨?_, fun j => (tcond_valid h).2 _⟩
    intro i j hij
    have := (tcond_valid h).1 hij
    exact Fin.ext (by have := congrArg Fin.val this; simpa using this)
  refine ⟨hb, hc, ?_, ?_, hv1, hvq, ?_, ?_, ?_⟩
  · intro hx
    rw [← hAr] at hx
    exact hne1 (tcond_same h hx1 hx)
  · intro hy
    rw [← hAr] at hy
    exact hneq (tcond_same h hy1 hy)
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact (h.2.2.1 (insd k q hk j)).1
  · intro j
    refine ⟨(ℓ (insd k q hk j).1).1, tcond_left h (insd k q hk j), (ℓ (insd k q hk j).1).2,
      tcond_right h (insd k q hk j), (h.2.2.1 (insd k q hk j)).2.2⟩
  · refine ⟨hvalid, rfl, ?_, ?_⟩
    · have := hx1
      exact this
    · exact hy1

section chain
variable {d : ℕ} {η : Bond → Bool} {A : Auxiliary556.Tuple (d + 1)} {p : Fin d → Bond}

/-- The chain bonds are bridges of the marked roots. -/
theorem chain_mem_pairsW (c : Chain η A p) {x y x' y' : Site} (hx : x ∈ A 0)
    (hy : y ∈ A (Fin.last d)) (hx' : x' ∈ A 0) (hy' : y' ∈ A (Fin.last d)) (j : Fin d) :
    p j ∈ pairsW η x x' y y' := by
  have hcl : cluster η x = (pathUnion A : Set Site) := Auxiliary556.joined c.valid hx c.fits c.open_
  have hside := side_chain c.valid c.fits c.open_ hx j
  refine ⟨⟨c.open_ _ (Finset.mem_image_of_mem p (Finset.mem_univ j)), ?_, ?_⟩, ?_, ?_⟩
  · rw [hcl]; exact Finset.mem_coe.mpr (Auxiliary556.included A _ hy)
  · rw [hside]
    rintro ⟨i, hij, hi⟩
    have := congrArg Fin.val (Auxiliary556.same c.valid hi hy)
    simp only [Fin.val_last] at this
    have := j.isLt
    omega
  · rw [hside]
    exact ⟨0, by simp, hx'⟩
  · have hle := closed_le_update (η := η) (p := p) j
    have : (A (Fin.last d) : Set Site) = cluster (Auxiliary107.setBonds (Finset.univ.image p) false η) y :=
      Auxiliary556.component (c.valid.2 _) hy
    exact cluster_mono hle y (this ▸ Finset.mem_coe.mpr hy')

end chain

/-- The value of a labelled count summand. -/
@[expose] def PsiVal (ω : Bond → Bool) (U : Finset Site) (L : ℕ) (n zz : ℝ) (q : ℕ) :
    Psi q → ℝ≥0∞
  | (b, c, x, y, x', y', _, p) =>
    ENNReal.ofReal (interaction L (x - b) * interaction L (y - c)) *
      wfun n zz ω x x' y y' (Finset.univ.image p) * (U.card : ℝ≥0∞)⁻¹

theorem finRotate_symm_val (N : ℕ) (hN : 0 < N) (j : Fin N) (hj : 0 < j.val) :
    ((finRotate N).symm j).val = j.val - 1 := by
  have : (finRotate N).symm j = ⟨j.val - 1, by omega⟩ := by
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    rw [finRotate_val N hN]
    have : ¬ (j.val - 1 + 1 = N) := by have := j.isLt; omega
    simp only [this, ite_false]
    omega
  rw [this]

theorem value_eq {L k q : ℕ} (hk : 2 * k = q + 2) (h16 : 16 ≤ q)
    {a : Fin (ContactGraph.cycle k).n → ℕ}
    (hm : Marks k q hk a) {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {cfg : Bond → Bool}
    (hfin : ∀ x, (cluster cfg x).Finite)
    {U : Finset Site} (hU : cluster cfg 0 = (U : Set Site)) {z : TT k a}
    (h : Tcond L k r a cfg z.1 z.2.1 z.2.2.1 z.2.2.2)
    {n zz : ℝ} {F : LabelledTest (ContactGraph.cycle k) a} {j₀ : Fin (ContactGraph.cycle k).n}
    (hj₀ : j₀.val = 4)
    (hF : ∀ η A ℓ v, F η A ℓ v = ENNReal.ofReal (clockTest n zz
      (pivotalDist (η j₀) (ℓ ((finRotate (2 * k)).symm j₀)).2 (ℓ j₀).1))) :
    Tval L k r a F cfg z.1 z.2.1 z.2.2.1 z.2.2.2 = PsiVal cfg U L n zz q (decode hk a z) := by
  have hpc := psiCond_decode hk hm hr hU h
  obtain ⟨A, ℓ, v, R⟩ := z
  change Tcond L k r a cfg A ℓ v R at h
  have hk0 : 0 < k := by omega
  have hAr : A r = U := by
    have := tcond_seed h hr
    rw [hU] at this
    exact (Finset.coe_inj.mp this).symm
  dsimp only [decode, PsiCond] at hpc
  obtain ⟨hb, hc, hx, hy, hx', hy', hopen, hfit, hbef⟩ := hpc
  have hchain : Chain cfg (fun j : Fin (q + 1) => A ⟨j.val + 1, by have := j.isLt; show _ < 2 * k; omega⟩)
      (fun j => R (insd k q hk j)) := ⟨hbef.1, hfit, hopen⟩
  obtain ⟨-, -, hx0, hy0⟩ := hbef
  set x := (ℓ ⟨0, by show 0 < 2 * k; omega⟩).2 with hxdef
  set y := (ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).1 with hydef
  set x' := (if h : 0 < a ⟨1, by show 1 < 2 * k; omega⟩ then
      v ⟨1, by show 1 < 2 * k; omega⟩ ⟨0, h⟩ else 0) with hx'def
  set y' := (if h : 0 < a ⟨q + 1, by show _ < 2 * k; omega⟩ then
      v ⟨q + 1, by show _ < 2 * k; omega⟩ ⟨0, h⟩ else 0) with hy'def
  let j2 : Fin q := ⟨2, by omega⟩
  let k3 : Fin q := ⟨3, by omega⟩
  have hB : ∀ e, e ∈ bset cfg x x' y y' ↔ e ∈ pivotalBonds cfg x y ∧
      x' ∈ cluster (Function.update cfg e false) x ∧ y' ∈ cluster (Function.update cfg e false) y := by
    intro e
    simp only [bset, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hEB : ∀ e ∈ Finset.univ.image (fun j => R (insd k q hk j)), e ∈ bset cfg x x' y y' := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    simp only [bset, Set.Finite.mem_toFinset]
    exact chain_mem_pairsW hchain hx0 hy0 hx' hy' j
  have hK : ∀ e ∈ bset cfg x x' y y', bnum e ≤ kbound cfg x x' y y' :=
    fun e he => Finset.le_sup (f := bnum) he
  have hcp := count_pivotal hchain hx0 hy0 hx' hy' (hfin x) (bset cfg x x' y y') hB hEB hK
    (k := k3) (j := j2) (Fin.ext rfl) rfl
    (tcond_left h (insd k q hk j2)) (tcond_right h (insd k q hk j2))
    (h.2.2.1 (insd k q hk j2)).2.2
    (tcond_left h (insd k q hk k3)) (tcond_right h (insd k q hk k3))
    (h.2.2.1 (insd k q hk k3)).2.2
  rw [← closedBy_eq hk] at hcp
  have e1 : (finRotate (2 * k)).symm j₀ = (insd k q hk j2).1 := by
    refine Fin.ext ?_
    rw [finRotate_symm_val (2 * k) (by omega) j₀ (by omega), hj₀]
    rfl
  have e2 : j₀ = (insd k q hk k3).1 := Fin.ext (by rw [hj₀]; rfl)
  have hprod : (∏ e : Fin (ContactGraph.cycle k).m,
      if 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m then 1
      else ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) =
      ENNReal.ofReal (interaction L (x - (ℓ ⟨0, by show 0 < 2 * k; omega⟩).1)) *
        ENNReal.ofReal (interaction L ((ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).2 - y)) := by
    rw [Finset.prod_eq_mul (⟨0, by show 0 < 2 * k; omega⟩ : Fin (ContactGraph.cycle k).m)
      ⟨q + 1, by show _ < 2 * k; omega⟩ (by simp)]
    · simp only [lt_self_iff_false, false_and, ite_false]
      have : ¬ (q + 1 + 1 < (ContactGraph.cycle k).m) := by
        show ¬ (q + 1 + 1 < 2 * k); omega
      simp only [this, and_false, ite_false]
      rfl
    · intro e _ he
      have hlt : e.val < 2 * k := e.isLt
      have h1 : e.val ≠ 0 := fun h0 => he.1 (Fin.ext h0)
      have h2 : e.val ≠ q + 1 := fun h0 => he.2 (Fin.ext h0)
      have : 0 < e.val ∧ e.val + 1 < (ContactGraph.cycle k).m := by
        show _ ∧ _ < 2 * k
        omega
      simp only [this, and_self, ite_true]
    · simp
    · simp
  unfold Tval
  dsimp only
  rw [hF, hprod, e1, e2, hAr, div_eq_mul_inv]
  dsimp only [decode, PsiVal]
  have hint : interaction L ((ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).2 - y) =
      interaction L (y - (ℓ ⟨q + 1, by show _ < 2 * k; omega⟩).2) := by
    rw [← Bridge.interaction_neg, neg_sub]
  rw [hint, ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _)]
  unfold wfun
  congr 2
  unfold cnt
  rw [hcp]

theorem decode_inj {L k q : ℕ} (hk : 2 * k = q + 2) {a : Fin (ContactGraph.cycle k).n → ℕ}
    (hm : Marks k q hk a) {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {cfg : Bond → Bool}
    {z z' : TT k a} (h : Tcond L k r a cfg z.1 z.2.1 z.2.2.1 z.2.2.2)
    (h' : Tcond L k r a cfg z'.1 z'.2.1 z'.2.2.1 z'.2.2.2)
    (e : decode hk a z = decode hk a z') : z = z' := by
  obtain ⟨A, ℓ, v, R⟩ := z
  obtain ⟨A', ℓ', v', R'⟩ := z'
  change Tcond L k r a cfg A ℓ v R at h
  change Tcond L k r a cfg A' ℓ' v' R' at h'
  have hk0 : 0 < k := by omega
  have hlt0 : 0 < 2 * k := by omega
  have hlt1 : 1 < 2 * k := by omega
  have hltq : q + 1 < 2 * k := by omega
  simp only [decode, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  have hA : A = A' := by
    funext i
    by_cases hi : i.val = 0
    · have hir : i = r := Fin.ext (by rw [hi, hr])
      subst hir
      exact Finset.coe_inj.mp ((tcond_seed h hr).symm.trans (tcond_seed h' hr))
    · have hlt : i.val < 2 * k := i.isLt
      have := congrFun e7 ⟨i.val - 1, by show _ < q + 1; omega⟩
      have hi' : i = ⟨(⟨i.val - 1, by show _ < q + 1; omega⟩ : Fin (q + 1)).val + 1,
          by show _ < 2 * k; omega⟩ := Fin.ext (by simp only; omega)
      rw [hi']
      exact this
  subst hA
  have hR : R = R' := by
    refine Function.Embedding.ext fun e => ?_
    obtain ⟨j, rfl⟩ := insd_surj k q hk e
    exact congrFun e8 j
  subst hR
  have hl : ℓ = ℓ' := by
    funext e
    by_cases h0 : e.val = 0
    · have : e = ⟨0, hlt0⟩ := Fin.ext h0
      rw [this]
      exact Prod.ext e1 e3
    by_cases hq : e.val = q + 1
    · have : e = ⟨q + 1, hltq⟩ := Fin.ext hq
      rw [this]
      exact Prod.ext e4 e2
    · have hlt : e.val < 2 * k := e.isLt
      let eI : Inside k := ⟨e, by omega, by show _ < 2 * k; omega⟩
      have h1 := (h.2.2.1 eI).2.2
      have h2 := (h'.2.2.1 eI).2.2
      rw [h1, Sym2.eq_iff] at h2
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Prod.ext h3 h4
      · exfalso
        have m1 := tcond_left h eI
        have m2 := tcond_right h' eI
        rw [← h3] at m2
        have := congrArg Fin.val (tcond_same h m1 m2)
        simp only [nxt] at this
        omega
  subst hl
  have hv : v = v' := by
    funext i s
    by_cases h1 : i.val = 1
    · have hi : i = ⟨1, hlt1⟩ := Fin.ext h1
      subst hi
      have hp : 0 < a ⟨1, by show 1 < 2 * k; omega⟩ := by rw [hm.at1]; omega
      have hs : s = ⟨0, hp⟩ := Fin.ext (by have h0 := hm.at1; have := s.isLt; show s.val = 0; omega)
      subst hs
      simpa only [hp, ↓reduceDIte] using e5
    by_cases h2 : i.val = q + 1
    · have hi : i = ⟨q + 1, hltq⟩ := Fin.ext h2
      subst hi
      have hp : 0 < a ⟨q + 1, by show _ < 2 * k; omega⟩ := by rw [hm.atq]; omega
      have hs : s = ⟨0, hp⟩ := Fin.ext (by have h0 := hm.atq; have := s.isLt; show s.val = 0; omega)
      subst hs
      simpa only [hp, ↓reduceDIte] using e6
    · exfalso
      have h0 := hm.other i h1 h2
      have := s.isLt
      omega
  subst hv
  rfl

theorem exists_tcond {L k q : ℕ} (hk : 2 * k = q + 2) (hq0 : 0 < q) {a : Fin (ContactGraph.cycle k).n → ℕ}
    (hm : Marks k q hk a) {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {cfg : Bond → Bool}
    (hrate : ∀ e, cfg e = true → bondRate L e = entryJ L)
    {U : Finset Site} (hU : cluster cfg 0 = (U : Set Site)) {ψ : Psi q}
    (hψ : PsiCond cfg U q ψ) :
    ∃ z : TT k a, Tcond L k r a cfg z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ decode hk a z = ψ := by
  obtain ⟨b, c, x, y, x', y', A', p⟩ := ψ
  dsimp only [PsiCond] at hψ
  obtain ⟨hb, hc, hx, hy, hx', hy', hopen, hfit, hbef⟩ := hψ
  obtain ⟨hvalid, -, hx0, hy0⟩ := hbef
  have hch : Chain cfg A' p := ⟨hvalid, hfit, hopen⟩
  have hrig : Function.Injective p := Auxiliary556.rigid hvalid hfit
  choose a_ ha_ b_ hb_ hab_ using hfit
  have hlt0 : 0 < 2 * k := by omega
  have hlt1 : 1 < 2 * k := by omega
  have hltq : q + 1 < 2 * k := by omega
  have hU0 : (0 : Site) ∈ U := by
    have : (0 : Site) ∈ cluster cfg 0 := Relation.ReflTransGen.refl
    rw [hU] at this
    exact Finset.mem_coe.mp this
  have hcl : cluster cfg x = (pathUnion A' : Set Site) := Auxiliary556.joined hvalid hx0 hch.fits hopen
  have hdisj : ∀ t ∈ pathUnion A', t ∉ U := by
    intro t ht htU
    have h1 : t ∈ cluster cfg x := by rw [hcl]; exact Finset.mem_coe.mpr ht
    have h2 : t ∈ cluster cfg 0 := by rw [hU]; exact Finset.mem_coe.mpr htU
    have h3 : cluster cfg t = cluster cfg x := cluster_eq_of_mem h1
    have h4 : cluster cfg t = cluster cfg 0 := cluster_eq_of_mem h2
    apply hx
    have : x ∈ cluster cfg 0 := by
      rw [← h4, h3]; exact Relation.ReflTransGen.refl
    rw [hU] at this
    exact Finset.mem_coe.mp this
  have hdisj' : ∀ j, ∀ t ∈ A' j, t ∉ U := fun j t ht => hdisj t (Auxiliary556.included A' j ht)
  obtain ⟨A, hA0, hAs⟩ : ∃ A : Fin (ContactGraph.cycle k).n → Finset Site,
      (∀ i, i.val = 0 → A i = U) ∧ (∀ i (j : Fin (q + 1)), i.val = j.val + 1 → A i = A' j) := by
    refine ⟨fun i => if h : i.val = 0 then U else
      A' ⟨i.val - 1, by have : i.val < 2 * k := i.isLt; show _ < q + 1; omega⟩, ?_, ?_⟩
    · intro i hi
      simp only [hi, ↓reduceDIte]
    · intro i j hij
      have : i.val ≠ 0 := by omega
      simp only [this, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp only; omega)
  obtain ⟨ℓ, hℓ0, hℓq, hℓi⟩ : ∃ ℓ : Fin (ContactGraph.cycle k).m → Site × Site,
      (∀ e, e.val = 0 → ℓ e = (b, x)) ∧ (∀ e, e.val = q + 1 → ℓ e = (y, c)) ∧
      (∀ e (j : Fin q), e.val = j.val + 1 → ℓ e = (a_ j, b_ j)) := by
    refine ⟨fun e => if h0 : e.val = 0 then (b, x) else if hq : e.val = q + 1 then (y, c) else
      (a_ ⟨e.val - 1, by have : e.val < 2 * k := e.isLt; omega⟩,
        b_ ⟨e.val - 1, by have : e.val < 2 * k := e.isLt; omega⟩), ?_, ?_, ?_⟩
    · intro e he
      simp only [he, ↓reduceDIte]
    · intro e he
      have : e.val ≠ 0 := by omega
      have hq0' : q + 1 ≠ 0 := by omega
      simp only [he, hq0', ↓reduceDIte]
    · intro e j hej
      have h1 : e.val ≠ 0 := by omega
      have h2 : e.val ≠ q + 1 := by have := j.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      have : (⟨e.val - 1, by have : e.val < 2 * k := e.isLt; omega⟩ : Fin q) = j :=
        Fin.ext (by simp only; omega)
      rw [this]
  obtain ⟨R, hR⟩ : ∃ R : Inside k ↪ Bond, ∀ e (j : Fin q), e.1.val = j.val + 1 → R e = p j := by
    refine ⟨⟨fun e => p ⟨e.1.val - 1, by
      have h1 : 0 < e.1.val := e.2.1
      have h2 : e.1.val + 1 < 2 * k := e.2.2
      show e.1.val - 1 < q; omega⟩, ?_⟩, ?_⟩
    · intro e e' hee
      have := hrig hee
      have h1 := congrArg Fin.val this
      simp only at h1
      have := e.2.1
      have := e'.2.1
      exact Subtype.ext (Fin.ext (by omega))
    · intro e j hej
      show p _ = p j
      congr 1
      exact Fin.ext (by simp only; omega)
  obtain ⟨v, hv1, hvq⟩ : ∃ v : (i : Fin (ContactGraph.cycle k).n) → Fin (a i) → Site,
      (∀ i s, i.val = 1 → v i s = x') ∧ (∀ i s, i.val = q + 1 → v i s = y') := by
    refine ⟨fun i _ => if i.val = 1 then x' else if i.val = q + 1 then y' else 0, ?_, ?_⟩
    · intro i s hi
      simp only [hi, ↓reduceIte]
    · intro i s hi
      have hq1 : q + 1 ≠ 1 := by omega
      simp only [hi, hq1, ↓reduceIte]
  have hRj : ∀ j, R (insd k q hk j) = p j := fun j => hR _ j (insd_val k q hk j)
  have hrange : closedBy k cfg R = Auxiliary107.setBonds (Finset.univ.image p) false cfg := by
    rw [closedBy_eq hk]
    congr 2
    funext j
    exact hRj j
  have hRmem : ∀ e : Inside k, ∃ j : Fin q, e.1.val = j.val + 1 ∧ R e = p j := by
    intro e
    obtain ⟨j, rfl⟩ := insd_surj k q hk e
    exact ⟨j, insd_val k q hk j, hRj j⟩
  have hAmid : ∀ i : Fin (ContactGraph.cycle k).n, i.val ≠ 0 → ∃ j : Fin (q + 1),
      i.val = j.val + 1 ∧ A i = A' j := by
    intro i hi
    have : i.val < 2 * k := i.isLt
    exact ⟨⟨i.val - 1, by show _ < q + 1; omega⟩, by simp only; omega,
      hAs i _ (by simp only; omega)⟩
  have hAv : ∀ (i : Fin (ContactGraph.cycle k).n) (j : Fin (q + 1)), i.val = j.val + 1 →
      ∀ t ∈ A' j, t ∈ A i := fun i j hij t ht => by rw [hAs i j hij]; exact ht
  have hAU : ∀ (i : Fin (ContactGraph.cycle k).n), i.val = 0 → ∀ t ∈ U, t ∈ A i :=
    fun i hi t ht => by rw [hA0 i hi]; exact ht
  refine ⟨(A, ℓ, v, R), ?_, ?_⟩
  · change Tcond L k r a cfg A ℓ v R
    have hk0 : 0 < k := by omega
    have hAr : A r = U := hA0 r hr
    refine ⟨⟨by rw [hAr]; exact hU0, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · exact Fin.ext (by omega)
        · obtain ⟨j', _, hj'⟩ := hAmid j hj
          rw [hA0 i hi, hj'] at hij
          exact (hdisj' j' 0 (by rw [← hij]; exact hU0) hU0).elim
      · obtain ⟨i', hi1, hi'⟩ := hAmid i hi
        by_cases hj : j.val = 0
        · rw [hA0 j hj, hi'] at hij
          exact (hdisj' i' 0 (by rw [hij]; exact hU0) hU0).elim
        · obtain ⟨j', hj1, hj'⟩ := hAmid j hj
          rw [hi', hj'] at hij
          have := congrArg Fin.val (hvalid.1 hij)
          exact Fin.ext (by omega)
    · intro l
      by_cases hl : l.val = 0
      · rw [hA0 l hl]
        have hav : ∀ e ∈ Set.range R, ∀ t ∈ e.val, t ∉ cluster cfg 0 := by
          rintro _ ⟨e', rfl⟩ t ht hcl
          obtain ⟨j, hj1, hRj'⟩ := hRmem e'
          rw [hRj', hab_ j, Sym2.mem_iff] at ht
          rw [hU] at hcl
          rcases ht with rfl | rfl
          · exact hdisj' j.castSucc _ (ha_ j) (Finset.mem_coe.mp hcl)
          · exact hdisj' j.succ _ (hb_ j) (Finset.mem_coe.mp hcl)
        exact ⟨0, (cluster_close_avoid cfg (Set.range R) 0 hav).trans hU⟩
      · obtain ⟨j, _, hj⟩ := hAmid l hl
        rw [hj, hrange]
        exact hvalid.2 j
    · intro e
      obtain ⟨j, hj1, hRj'⟩ := hRmem e
      have hop : cfg (p j) = true := hopen _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
      rw [hRj']
      refine ⟨hop, hrate _ hop, ?_⟩
      rw [hℓi e.1 j hj1]
      exact hab_ j
    · intro e
      have hlt : e.val < 2 * k := e.isLt
      have hfst : ((ContactGraph.cycle k).ends e).1.val = e.val := rfl
      have hsnd := ends_snd_val k hk0 e
      by_cases h0 : e.val = 0
      · rw [hℓ0 e h0]
        refine ⟨hAU _ (by rw [hfst, h0]) _ hb, hAv _ 0 ?_ _ hx0⟩
        rw [hsnd]
        have : e.val + 1 ≠ 2 * k := by omega
        simp only [this, ite_false]
        simp [h0]
      by_cases h1 : e.val = q + 1
      · rw [hℓq e h1]
        refine ⟨hAv _ (Fin.last q) (by rw [hfst, h1]; simp) _ hy0, hAU _ ?_ _ hc⟩
        rw [hsnd]
        have : e.val + 1 = 2 * k := by omega
        simp only [this, ite_true]
      · have hj : e.val - 1 < q := by omega
        rw [hℓi e ⟨e.val - 1, hj⟩ (by simp only; omega)]
        refine ⟨hAv _ (⟨e.val - 1, hj⟩ : Fin q).castSucc (by rw [hfst]; simp only [Fin.val_castSucc]; omega) _ (ha_ _),
          hAv _ (⟨e.val - 1, hj⟩ : Fin q).succ ?_ _ (hb_ _)⟩
        rw [hsnd]
        have : e.val + 1 ≠ 2 * k := by omega
        simp only [this, ite_false, Fin.val_succ]
        omega
    · intro l s
      by_cases h1 : l.val = 1
      · rw [hv1 l s h1]
        exact hAv l 0 (by simp [h1]) _ hx'
      by_cases h2 : l.val = q + 1
      · rw [hvq l s h2]
        exact hAv l (Fin.last q) (by simp [h2]) _ hy'
      · exfalso
        have h0 := hm.other l h1 h2
        have := s.isLt
        omega
  · have ha1 : 0 < a ⟨1, hlt1⟩ := by rw [hm.at1]; omega
    have haq : 0 < a ⟨q + 1, hltq⟩ := by rw [hm.atq]; omega
    simp only [decode, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst (hℓ0 _ rfl)
    · exact congrArg Prod.snd (hℓq _ rfl)
    · exact congrArg Prod.snd (hℓ0 _ rfl)
    · exact congrArg Prod.fst (hℓq _ rfl)
    · simp only [ha1, ↓reduceDIte]
      exact hv1 _ _ rfl
    · simp only [haq, ↓reduceDIte]
      exact hvq _ _ rfl
    · funext j
      exact hAs _ j rfl
    · funext j
      exact hRj j

end
end SeedSwitch
end Auxiliary2986
end Z6
