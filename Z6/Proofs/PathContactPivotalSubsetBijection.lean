module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec7
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Combinatorics.TreeWitnesses

/-!
# Split paths and subsets of pivotal bonds

Conditional version: the pivotal path order input is a premise. The proof fixes one simple open
path from `b` to `c`, orders the selected pivotal bonds along it, and cuts it there; uniqueness is
by induction along the chain.
-/

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

public section

namespace Z6
namespace Auxiliary557

/-- Sites of the lattice. -/
abbrev Site : Type := Fin 6 → ℤ

theorem cl_trans {ω : Bond → Bool} {x y z : Site} (h1 : y ∈ cluster ω x)
    (h2 : z ∈ cluster ω y) : z ∈ cluster ω x :=
  Relation.ReflTransGen.trans h1 h2

theorem cl_step {ω : Bond → Bool} {x y z : Site} (h1 : y ∈ cluster ω x)
    (hyz : ∃ h : y ≠ z, ω ⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) :
    z ∈ cluster ω x :=
  Relation.ReflTransGen.tail h1 hyz

theorem coe_eq_cluster {σ : Bond → Bool} {S : Set Site} (hS : S ∈ clusters σ) {z : Site}
    (hz : z ∈ S) : S = cluster σ z := by
  obtain ⟨x0, rfl⟩ := hS
  exact (cluster_eq_of_mem hz).symm

theorem chain_mem (v : ℕ → Site) (σ : Bond → Bool) {a a' : ℕ} (hle : a ≤ a')
    (h : ∀ n, a ≤ n → n < a' →
      ∃ hh : v n ≠ v (n + 1), σ ⟨s(v n, v (n + 1)), Sym2.mk_isDiag_iff.not.mpr hh⟩ = true) :
    v a' ∈ cluster σ (v a) := by
  induction a', hle using Nat.le_induction with
  | base => exact mem_cluster_self _ _
  | succ k hk ih => exact cl_step (ih fun n hn hn' => h n hn (by omega)) (h k hk (by omega))

/-- A simple open path as a sequence of sites. -/
structure PathData (η : Bond → Bool) (b c : Site) where
  v : ℕ → Site
  m : ℕ
  v0 : v 0 = b
  vm : v m = c
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j
  adj : ∀ n, n < m →
    ∃ h : v n ≠ v (n + 1), η ⟨s(v n, v (n + 1)), Sym2.mk_isDiag_iff.not.mpr h⟩ = true

theorem exists_pathData {η : Bond → Bool} {b c : Site} (h : c ∈ cluster η b) :
    Nonempty (PathData η b c) := by
  have hr : (TreeWitnesses.openGraph η).Reachable b c :=
    (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) b c).2 h
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine ⟨⟨p.getVert, p.length, p.getVert_zero, p.getVert_length, ?_, ?_⟩⟩
  · intro i j hi hj hij
    exact hp.getVert_injOn (by simpa using hi) (by simpa using hj) hij
  · intro n hn
    exact p.adj_getVert_succ hn

namespace PathData

variable {η : Bond → Bool} {b c : Site} (P : PathData η b c)

theorem step_inj {n n' : ℕ} (hn : n < P.m) (hn' : n' < P.m)
    (h : s(P.v n, P.v (n + 1)) = s(P.v n', P.v (n' + 1))) : n = n' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact P.inj _ _ (by omega) (by omega) h1
  · have h1' := P.inj _ _ (by omega) (by omega) h1
    have h2' := P.inj _ _ (by omega) (by omega) h2
    omega

theorem chain_update {e : Bond} {a a' : ℕ} (hle : a ≤ a') (ha' : a' ≤ P.m)
    (h : ∀ n, a ≤ n → n < a' → e.val ≠ s(P.v n, P.v (n + 1))) :
    P.v a' ∈ cluster (Function.update η e false) (P.v a) := by
  refine chain_mem P.v _ hle fun n hn hn' => ?_
  obtain ⟨hh, hopen⟩ := P.adj n (by omega)
  refine ⟨hh, ?_⟩
  have hne : (⟨s(P.v n, P.v (n + 1)), Sym2.mk_isDiag_iff.not.mpr hh⟩ : Bond) ≠ e :=
    fun hh' => h n hn hn' (by rw [← hh'])
  rw [Function.update_of_ne hne]
  exact hopen

theorem v_mem {F : Finset Site} (hF : cluster η b = (F : Set Site)) {n : ℕ} (hn : n ≤ P.m) :
    P.v n ∈ F := by
  have h : P.v n ∈ cluster η b := by
    have := chain_mem P.v η (a := 0) (a' := n) (Nat.zero_le _) fun k _ hk => P.adj k (by omega)
    rwa [P.v0] at this
  rw [hF] at h
  exact_mod_cast h

end PathData

/-- Bounds-tracking data for the segments of the path cut at the selected steps. -/
structure SegData (m d : ℕ) (K : Finset ℕ) where
  kk : ℕ → ℕ
  strict : ∀ i j, i < j → j ≤ d → kk i < kk j
  lt_m : ∀ j, j < d → kk j < m
  last : kk d = m
  mem : ∀ n, n ∈ K ↔ ∃ i, i < d ∧ kk i = n

theorem exists_segData (m d : ℕ) (K : Finset ℕ) (hK : ∀ n ∈ K, n < m) (hcard : K.card = d) :
    Nonempty (SegData m d K) := by
  refine ⟨{ kk := fun j => if h : j < d then K.orderEmbOfFin hcard ⟨j, h⟩ else m
            strict := ?_, lt_m := ?_, last := ?_, mem := ?_ }⟩
  · intro i j hij hj
    have hi : i < d := by omega
    by_cases hjd : j < d
    · simp only [hi, hjd, dite_true]
      exact (K.orderEmbOfFin hcard).strictMono (by simpa [Fin.lt_def] using hij)
    · simp only [hi, hjd, dite_true, dite_false]
      exact hK _ (K.orderEmbOfFin_mem hcard _)
  · intro j hj
    simp only [hj, dite_true]
    exact hK _ (K.orderEmbOfFin_mem hcard _)
  · simp
  · intro n
    constructor
    · intro hn
      have : n ∈ Set.range (K.orderEmbOfFin hcard) := by
        rw [K.range_orderEmbOfFin hcard]; exact_mod_cast hn
      obtain ⟨i, hi⟩ := this
      exact ⟨i.val, i.2, by simp [i.2, hi]⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [hi, dite_true]
      exact K.orderEmbOfFin_mem hcard _

namespace SegData

variable {m d : ℕ} {K : Finset ℕ} (S : SegData m d K)

/-- Start position of segment `j`. -/
def st (j : ℕ) : ℕ := if j = 0 then 0 else S.kk (j - 1) + 1

theorem st_zero : S.st 0 = 0 := by simp [st]

theorem st_succ (j : ℕ) : S.st (j + 1) = S.kk j + 1 := by simp [st]

theorem le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) : S.kk i ≤ S.kk j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S.strict i j h hj).le

theorem kk_le_m {j : ℕ} (hj : j ≤ d) : S.kk j ≤ m := by
  rcases hj.eq_or_lt with rfl | h
  · rw [S.last]
  · exact (S.lt_m j h).le

theorem st_le_kk {j : ℕ} (hj : j ≤ d) : S.st j ≤ S.kk j := by
  cases j with
  | zero => simp [st]
  | succ j => rw [st_succ]; exact S.strict j (j + 1) (by omega) hj

theorem gap {j : ℕ} (hj : j ≤ d) {n : ℕ} (h1 : S.st j ≤ n) (h2 : n < S.kk j) : n ∉ K := by
  intro hn
  obtain ⟨i, hi, rfl⟩ := (S.mem _).1 hn
  by_cases hij : i < j
  · cases j with
    | zero => omega
    | succ j =>
      rw [st_succ] at h1
      have := S.le_of_le (show i ≤ j by omega) (by omega)
      omega
  · have := S.le_of_le (show j ≤ i by omega) hi.le
    omega

theorem exists_seg {n : ℕ} (hn : n ≤ m) : ∃ j, j ≤ d ∧ S.st j ≤ n ∧ n ≤ S.kk j := by
  induction n with
  | zero => exact ⟨0, by omega, by simp [st], Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j, hjd, h1, h2⟩ := ih (by omega)
    rcases h2.eq_or_lt with h | h
    · have hjd' : j < d := by
        by_contra hcon
        obtain rfl : j = d := by omega
        rw [S.last] at h
        omega
      refine ⟨j + 1, hjd', ?_, ?_⟩
      · rw [st_succ]; omega
      · have := S.strict j (j + 1) (by omega) hjd'
        omega
    · exact ⟨j, hjd, by omega, by omega⟩

end SegData

/-- The configuration with the selected bonds closed. -/
def sig (η : Bond → Bool) (E : Finset Bond) : Bond → Bool := fun e => if e ∈ E then false else η e

/-- The split configurations of the statement. -/
def Split (η : Bond → Bool) (F : Finset Site) (b c : Site) (d : ℕ) (E : Finset Bond)
    (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond) : Prop :=
  pathUnion A = F ∧ Function.Injective A ∧
  (∀ j, (A j : Set Site) ∈ clusters (sig η E)) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
  E = Finset.univ.image edge ∧ Function.Injective edge ∧
  ∀ j : Fin d, η (edge j) = true ∧
    ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (edge j).val = s(x, y)

theorem sig_le (η : Bond → Bool) (E : Finset Bond) : sig η E ≤ η := fun e => by
  unfold sig
  by_cases h : e ∈ E <;> simp [h]

theorem sig_le_update (η : Bond → Bool) (E : Finset Bond) {e : Bond} (he : e ∈ E) :
    sig η E ≤ Function.update η e false := fun g => by
  by_cases hg : g = e
  · subst hg; simp [sig, he]
  · rw [Function.update_of_ne hg]; exact sig_le η E g

theorem sig_true {η : Bond → Bool} {E : Finset Bond} {g : Bond} (hg : g ∉ E) :
    sig η E g = η g := by simp [sig, hg]

theorem exists_split {η : Bond → Bool} {F : Finset Site} {b c : Site}
    (hF : cluster η b = (F : Set Site)) (hc : c ∈ F) (d : ℕ) (E : Finset Bond)
    (hcard : E.card = d) (hE : (E : Set Bond) ⊆ pivotalBonds η b c) :
    ∃ (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond), Split η F b c d E A edge := by
  have hcb : c ∈ cluster η b := by rw [hF]; exact_mod_cast hc
  obtain ⟨P⟩ := exists_pathData hcb
  have hpiv : ∀ e ∈ E, η e = true ∧ c ∈ cluster η b ∧
      c ∉ cluster (Function.update η e false) b := fun e he => hE he
  have hstep : ∀ e ∈ E, ∃ n, n < P.m ∧ e.val = s(P.v n, P.v (n + 1)) := by
    intro e he
    by_contra hcon
    push Not at hcon
    have := P.chain_update (e := e) (Nat.zero_le P.m) le_rfl
      (fun n _ hn => hcon n hn)
    rw [P.v0, P.vm] at this
    exact (hpiv e he).2.2 this
  choose! ix hixlt hixeq using hstep
  have hixinj : Set.InjOn ix (E : Set Bond) := by
    intro e he e' he' h
    apply Subtype.ext
    rw [hixeq e he, hixeq e' he', h]
  have hKm : ∀ n ∈ E.image ix, n < P.m := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hn
    exact hixlt e he
  have hKcard : (E.image ix).card = d := by
    rw [Finset.card_image_of_injOn hixinj, hcard]
  obtain ⟨S⟩ := exists_segData P.m d (E.image ix) hKm hKcard
  have hstepE : ∀ n, n < P.m → n ∉ E.image ix → ∀ hh : P.v n ≠ P.v (n + 1),
      (⟨s(P.v n, P.v (n + 1)), Sym2.mk_isDiag_iff.not.mpr hh⟩ : Bond) ∉ E := by
    intro n hn hnK hh hg
    have := hixeq _ hg
    have h2 := P.step_inj hn (hixlt _ hg) this
    exact hnK (h2 ▸ Finset.mem_image_of_mem ix hg)
  have hst_le_m : ∀ j, j ≤ d → S.st j ≤ P.m := fun j hj =>
    (S.st_le_kk hj).trans (S.kk_le_m hj)
  have clF : ∀ x, x ∈ F → cluster (sig η E) x ⊆ (F : Set Site) := by
    intro x hx y hy
    rw [← hF]
    have hx' : x ∈ cluster η b := by rw [hF]; exact_mod_cast hx
    exact cl_trans hx' (cluster_mono (sig_le η E) x hy)
  have seg_mem : ∀ j, j ≤ d → ∀ n, S.st j ≤ n → n ≤ S.kk j →
      P.v n ∈ cluster (sig η E) (P.v (S.st j)) := by
    intro j hj n h1 h2
    refine chain_mem P.v _ h1 fun n' hn1 hn2 => ?_
    have hnm : n' < P.m := by have := S.kk_le_m hj; omega
    obtain ⟨hh, _⟩ := P.adj n' hnm
    refine ⟨hh, ?_⟩
    have hK : n' ∉ E.image ix := S.gap hj hn1 (by omega)
    rw [sig_true (hstepE n' hnm hK hh)]
    exact (P.adj n' hnm).2
  let A : Fin (d + 1) → Finset Site := fun j =>
    F.filter (fun z => z ∈ cluster (sig η E) (P.v (S.st j)))
  have coeA : ∀ j : Fin (d + 1), (A j : Set Site) = cluster (sig η E) (P.v (S.st j)) := by
    intro j
    ext y
    simp only [A, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h =>
      ⟨by exact_mod_cast clF _ (P.v_mem hF (hst_le_m j (by omega))) h, h⟩⟩
  have mem_A : ∀ j : Fin (d + 1), ∀ n, S.st j ≤ n → n ≤ S.kk j → P.v n ∈ A j := by
    intro j n h1 h2
    have := seg_mem j (by omega) n h1 h2
    rw [← coeA j] at this
    exact_mod_cast this
  have posA : ∀ n, n ≤ P.m → ∃ j : Fin (d + 1), P.v n ∈ A j := by
    intro n hn
    obtain ⟨j, hj, h1, h2⟩ := S.exists_seg hn
    exact ⟨⟨j, by omega⟩, mem_A ⟨j, by omega⟩ n h1 h2⟩
  have hedge : ∀ i : Fin d, ∃ e ∈ E, ix e = S.kk i := fun i =>
    Finset.mem_image.1 ((S.mem _).2 ⟨i, i.2, rfl⟩)
  choose edge hedgeE hedgeix using hedge
  have hedgeval : ∀ i : Fin d, (edge i).val = s(P.v (S.kk i), P.v (S.kk i + 1)) := by
    intro i
    have := hixeq _ (hedgeE i)
    rwa [hedgeix i] at this
  have hb0 : b ∈ A 0 := by
    have := mem_A 0 0 (by simp [S.st_zero]) (Nat.zero_le _)
    rwa [P.v0] at this
  have hlt : ∀ i j : Fin (d + 1), i < j → A i ≠ A j := by
    intro i j hij hA
    have hid : i.val < d := by have := j.2; have := Fin.lt_def.1 hij; omega
    have hKi : S.kk i ∈ E.image ix := (S.mem _).2 ⟨i.val, hid, rfl⟩
    obtain ⟨e, he, hee⟩ := Finset.mem_image.1 hKi
    have hev := hixeq e he
    rw [hee] at hev
    have hkm : S.kk i < P.m := S.lt_m i hid
    have h1 : P.v (S.kk i) ∈ cluster (Function.update η e false) (P.v 0) :=
      P.chain_update (Nat.zero_le _) hkm.le (fun n _ hn h => by
        rw [hev] at h
        have := P.step_inj hkm (by omega) h
        omega)
    have hi1 : P.v (S.kk i) ∈ A i := mem_A i _ (S.st_le_kk (by omega)) le_rfl
    have hj1 : P.v (S.st j) ∈ A j := mem_A j _ le_rfl (S.st_le_kk (by omega))
    rw [← hA] at hj1
    have hc1 : P.v (S.kk i) ∈ cluster (sig η E) (P.v (S.st i)) := (Finset.mem_filter.1 hi1).2
    have hj2 : P.v (S.st j) ∈ cluster (sig η E) (P.v (S.st i)) := (Finset.mem_filter.1 hj1).2
    have h2 : P.v (S.st j) ∈ cluster (sig η E) (P.v (S.kk i)) := by
      rw [cluster_eq_of_mem hc1]; exact hj2
    have h2' := cluster_mono (sig_le_update η E he) _ h2
    obtain ⟨jv, hjv⟩ : ∃ jv, j.val = jv + 1 := ⟨j.val - 1, by have := Fin.lt_def.1 hij; omega⟩
    have hst : S.st j = S.kk jv + 1 := by rw [hjv, S.st_succ]
    have hle : S.kk i ≤ S.kk jv := S.le_of_le (by have := Fin.lt_def.1 hij; omega) (by omega)
    have h3 : P.v P.m ∈ cluster (Function.update η e false) (P.v (S.st j)) :=
      P.chain_update (hst_le_m j (by omega)) le_rfl (fun n hn _ h => by
        rw [hev] at h
        have := P.step_inj hkm (by omega) h
        omega)
    have h4 := cl_trans (cl_trans h1 h2') h3
    rw [P.v0, P.vm] at h4
    exact (hpiv e he).2.2 h4
  have hlast : c ∈ A (Fin.last d) := by
    have := mem_A (Fin.last d) P.m (by rw [Fin.val_last]; exact hst_le_m d le_rfl)
      (by rw [Fin.val_last, S.last])
    rwa [P.vm] at this
  have hEimg : E = Finset.univ.image edge := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨i, hi, hik⟩ := (S.mem _).1 (Finset.mem_image_of_mem ix he)
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      rw [hedgeval, hik, hixeq e he]
    · rintro ⟨i, rfl⟩
      exact hedgeE i
  refine ⟨A, edge, ?_, ?_, fun j => ⟨_, (coeA j).symm⟩, hb0, hlast, hEimg, ?_, ?_⟩
  · -- union
    ext z
    simp only [pathUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (Finset.mem_filter.1 hj).1
    · intro hz
      have hz' : z ∈ cluster η b := by rw [hF]; exact_mod_cast hz
      clear hz
      induction hz' with
      | refl => exact ⟨0, hb0⟩
      | @tail w z hw hwz ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨hne, hopen⟩ := hwz
        by_cases hf : (⟨s(w, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∈ E
        · obtain ⟨n, hn, h1'⟩ : ∃ n, n < P.m ∧ s(w, z) = s(P.v n, P.v (n + 1)) :=
            ⟨_, hixlt _ hf, hixeq _ hf⟩
          rcases Sym2.eq_iff.1 h1' with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact posA _ (by omega)
          · rw [h]; exact posA _ hn.le
        · have hz : z ∈ cluster η b := cl_step hw ⟨hne, hopen⟩
          have hzF : z ∈ F := by rw [hF] at hz; exact_mod_cast hz
          have hwc : w ∈ cluster (sig η E) (P.v (S.st j)) := (Finset.mem_filter.1 hj).2
          exact ⟨j, Finset.mem_filter.2 ⟨hzF, cl_step hwc ⟨hne, by rw [sig_true hf]; exact hopen⟩⟩⟩
  · intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hlt _ _ hl h
    · exact hlt _ _ hl h.symm
  · intro i i' h
    by_contra hne
    have key : ∀ i i' : Fin d, i < i' → edge i ≠ edge i' := by
      intro i i' hl hh
      have := hedgeix i
      rw [hh, hedgeix i'] at this
      have := S.strict i i' (Fin.lt_def.1 hl) i'.2.le
      omega
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact key _ _ hl h
    · exact key _ _ hl h.symm
  · intro j
    refine ⟨(hpiv _ (hedgeE j)).1, P.v (S.kk j), ?_, P.v (S.kk j + 1), ?_, hedgeval j⟩
    · exact mem_A j.castSucc _ (by simpa using S.st_le_kk (by omega)) (by simp)
    · refine mem_A j.succ _ ?_ ?_
      · simp [S.st_succ]
      · have := S.strict j (j + 1) (by omega) (by omega)
        simp only [Fin.val_succ]
        omega

theorem split_eq_of_mem {η : Bond → Bool} {F : Finset Site} {b c : Site} {d : ℕ}
    {E : Finset Bond} {A : Fin (d + 1) → Finset Site} {edge : Fin d → Bond}
    (h : Split η F b c d E A edge) {i j : Fin (d + 1)} {z : Site} (hi : z ∈ A i)
    (hj : z ∈ A j) : i = j := by
  obtain ⟨_, hinj, hcl, _⟩ := h
  apply hinj
  apply Finset.coe_injective
  rw [coe_eq_cluster (hcl i) (Finset.mem_coe.2 hi), coe_eq_cluster (hcl j) (Finset.mem_coe.2 hj)]

theorem split_forward {η : Bond → Bool} {F : Finset Site} {b c : Site} {d : ℕ}
    {E : Finset Bond} {A : Fin (d + 1) → Finset Site} {edge : Fin d → Bond}
    (hF : cluster η b = (F : Set Site)) (hc : c ∈ F) (h : Split η F b c d E A edge) :
    E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c := by
  have h0 := h
  obtain ⟨_, _, hcl, hb, hcl', hE, hei, hs⟩ := h
  have hcb : c ∈ cluster η b := by rw [hF]; exact_mod_cast hc
  refine ⟨by rw [hE, Finset.card_image_of_injective _ hei]; simp, ?_⟩
  intro e he
  rw [Finset.mem_coe, hE] at he
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
  refine ⟨(hs j).1, hcb, ?_⟩
  intro hcU
  have claim : ∀ z, z ∈ cluster (Function.update η (edge j) false) b →
      ∃ i : Fin (d + 1), i.val ≤ j.val ∧ z ∈ A i := by
    intro z hz
    induction hz with
    | refl => exact ⟨0, Nat.zero_le _, hb⟩
    | @tail w z hw hwz ih =>
      obtain ⟨i, hi, hwi⟩ := ih
      obtain ⟨hne, hopen⟩ := hwz
      set g : Bond := ⟨s(w, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ with hg
      have hgj : g ≠ edge j := fun hh => by rw [hh] at hopen; simp at hopen
      have hη : η g = true := by rw [Function.update_of_ne hgj] at hopen; exact hopen
      by_cases hgE : g ∈ E
      · rw [hE] at hgE
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hgE
        obtain ⟨-, x, hx, y, hy, hxy⟩ := hs k
        have hs2 : s(w, z) = s(x, y) := by rw [← hxy, hk]
        have hkj : k.val ≠ j.val := fun hh => hgj (by rw [← hk, Fin.ext hh])
        rcases Sym2.eq_iff.1 hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := split_eq_of_mem h0 hwi (show w ∈ A k.castSucc by rw [h1]; exact hx)
          have h4 := congrArg Fin.val h3
          simp only [Fin.val_castSucc] at h4
          exact ⟨k.succ, by simp only [Fin.val_succ]; omega, by rw [h2]; exact hy⟩
        · have h3 := split_eq_of_mem h0 hwi (show w ∈ A k.succ by rw [h1]; exact hy)
          have h4 := congrArg Fin.val h3
          simp only [Fin.val_succ] at h4
          exact ⟨k.castSucc, by simp only [Fin.val_castSucc]; omega, by rw [h2]; exact hx⟩
      · have hzc : z ∈ cluster (sig η E) w :=
          cl_step (mem_cluster_self _ _) ⟨hne, by rw [sig_true hgE]; exact hη⟩
        refine ⟨i, hi, Finset.mem_coe.1 ?_⟩
        rw [coe_eq_cluster (hcl i) (Finset.mem_coe.2 hwi)]
        exact hzc
  obtain ⟨i, hi, hci⟩ := claim c hcU
  have := split_eq_of_mem h0 hci hcl'
  subst this
  have := j.2
  simp only [Fin.val_last] at hi
  omega

theorem split_unique {η : Bond → Bool} {F : Finset Site} {b c : Site} {d : ℕ}
    {E : Finset Bond} {A A' : Fin (d + 1) → Finset Site} {edge edge' : Fin d → Bond}
    (h : Split η F b c d E A edge) (h' : Split η F b c d E A' edge') :
    A = A' ∧ edge = edge' := by
  have h0 := h
  have h0' := h'
  obtain ⟨_, _, hcl, hb, _, hE, hei, hs⟩ := h
  obtain ⟨_, _, hcl', hb', _, hE', hei', hs'⟩ := h'
  have key : ∀ j : Fin (d + 1), A j = A' j ∧ ∀ i : Fin d, i.val < j.val → edge i = edge' i := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨?_, fun i hi => by simp at hi⟩
      apply Finset.coe_injective
      rw [coe_eq_cluster (hcl 0) (Finset.mem_coe.2 hb),
        coe_eq_cluster (hcl' 0) (Finset.mem_coe.2 hb')]
    | succ i ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨-, x, hx, y, hy, hxy⟩ := hs i
      obtain ⟨-, x', hx', y', hy', hxy'⟩ := hs' i
      have hx'' : x' ∈ A i.castSucc := by rw [ih1]; exact hx'
      have hedge : edge i = edge' i := by
        have hmem : edge' i ∈ E := by rw [hE']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [hE] at hmem
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
        obtain ⟨-, xk, hxk, yk, hyk, hxyk⟩ := hs k
        have hs2 : s(x', y') = s(xk, yk) := by rw [← hxy', ← hk, hxyk]
        rcases Sym2.eq_iff.1 hs2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h3 := split_eq_of_mem h0 hx'' (show x' ∈ A k.castSucc by rw [h1]; exact hxk)
          have : i = k := Fin.castSucc_injective _ h3
          rw [← hk, this]
        · have h3 := split_eq_of_mem h0 hx'' (show x' ∈ A k.succ by rw [h1]; exact hyk)
          have h4 := congrArg Fin.val h3
          simp only [Fin.val_succ, Fin.val_castSucc] at h4
          have h5 := ih2 k (by simp only [Fin.val_castSucc]; omega)
          have h6 : edge' i = edge' k := by rw [← hk, h5]
          have := congrArg Fin.val (hei' h6)
          omega
      refine ⟨?_, ?_⟩
      · have hs2 : s(x, y) = s(x', y') := by rw [← hxy, ← hxy', hedge]
        rcases Sym2.eq_iff.1 hs2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · apply Finset.coe_injective
          rw [coe_eq_cluster (hcl i.succ) (Finset.mem_coe.2 hy),
            coe_eq_cluster (hcl' i.succ) (Finset.mem_coe.2 hy'), h2]
        · exfalso
          have h3 := split_eq_of_mem h0 hy (show y ∈ A i.castSucc by rw [h2]; exact hx'')
          exact (Fin.castSucc_lt_succ (i := i)).ne h3.symm
      · intro k hk
        by_cases hki : k.val < i.val
        · exact ih2 k hki
        · have : k = i := Fin.ext (by simp only [Fin.val_succ] at hk; omega)
          rw [this]; exact hedge
  exact ⟨funext fun j => (key j).1, funext fun i => (key (Fin.last d)).2 i (by simp)⟩

end Auxiliary557

/-- Conditional form of `path_contact_pivotal_subset_bijection`: the pivotal path order input
is a premise (the proof cuts one simple open path, so it needs only the existence of such a
path, which it constructs itself). -/
theorem path_contact_pivotal_subset_bijection_of_inputs
    (h_pivotal_path_order : ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ), v ∈ cluster ω u →
      (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
        ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
      (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
        ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
          p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    (η : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ)
    (hF : cluster η b = (F : Set (Fin 6 → ℤ))) (hc : c ∈ F) (d : ℕ) :
    let Site := Fin 6 → ℤ
    let split (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond) :=
      let σ := fun e => if e ∈ E then false else η e
      pathUnion A = F ∧ Function.Injective A ∧
      (∀ j, (A j : Set Site) ∈ clusters σ) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
      E = Finset.univ.image edge ∧ Function.Injective edge ∧
      ∀ j : Fin d, η (edge j) = true ∧
        ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (edge j).val = s(x, y)
    (∀ (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond), split E A edge →
      E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c) ∧
    ∀ E : Finset Bond, E.card = d → (E : Set Bond) ⊆ pivotalBonds η b c →
      ∃! p : (Fin (d + 1) → Finset Site) × (Fin d → Bond), split E p.1 p.2 := by
  have _ := h_pivotal_path_order
  intro Site split
  refine ⟨fun E A edge hs => Auxiliary557.split_forward hF hc hs, ?_⟩
  intro E hcard hsub
  obtain ⟨A, edge, hA⟩ := Auxiliary557.exists_split hF hc d E hcard hsub
  refine ⟨(A, edge), hA, ?_⟩
  rintro ⟨A', edge'⟩ hp
  obtain ⟨h1, h2⟩ := Auxiliary557.split_unique (show Auxiliary557.Split η F b c d E A' edge' from hp) hA
  rw [h1, h2]

end Z6

end
