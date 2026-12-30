module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec7
public import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Combinatorics.SplitSubsetCount
public import Z6.Defs.EntryStanding
import all Z6.Spatial.PivotalPathSwitching
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Bridge.Law
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Marked arcs in the two-seeded cycle switching formula

Record each piece of the chain and the ordered pair of sites at each internal contact.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1017
open TreeWitnesses Auxiliary107
noncomputable section

abbrev Arc (n : ℕ) := (Fin (n + 1) → Finset Site) × (Fin n → Site) × (Fin n → Site)
variable {n d L : ℕ} {β : ℝ≥0} {ω σ : Config} {b c m : Site} {p : Arc n} {q : Arc d}

def whole (p : Arc n) : Set Site := pathUnion p.1
def cuts (p : Arc n) := contacts p.2.1 p.2.2
def edge (p : Arc n) (i : Fin n) := contact (p.2.1 i) (p.2.2 i)

theorem whole_iff {z : Site} : z ∈ whole p ↔ ∃ i, z ∈ p.1 i := by
  simp [whole, pathUnion]

theorem cut_iff {e : Bond} : e ∈ cuts p ↔ ∃ i, edge p i = e := mem_contacts

structure Good (ω : Config) (b c : Site) (p : Arc n) : Prop where
  cl : ∀ i, cluster ω (chainRoot b p.2.2 i) = (p.1 i : Set Site)
  inj : Function.Injective p.1
  src : ∀ i : Fin n, p.2.1 i ∈ p.1 i.castSucc
  dst : c ∈ p.1 (Fin.last n)

def Live (ω : Config) (b c : Site) (p : Arc n) : Prop :=
  (∀ e ∈ cuts p, ω e = true) ∧ Good (setBonds (cuts p) false ω) b c p

theorem Good.root (h : Good ω b c p) (i) : chainRoot b p.2.2 i ∈ p.1 i := by
  rw [← Finset.mem_coe, ← h.cl]; exact mem_cluster_self _ _

private theorem Good.chain (h : Good ω b c p) : IsChain ω b c p.2.1 p.2.2 := by
  refine ⟨fun i => ?_, fun i j he => h.inj (Finset.coe_injective ?_)⟩
  · rw [h.cl]
    cases i using Fin.lastCases with
    | last => simpa using h.dst
    | cast j => simpa using h.src j
  · simpa only [h.cl] using he

theorem Good.inside (h : Good ω b c p) {e : Bond} (he : e ∈ cuts p) :
    ∀ z ∈ e.val, z ∈ whole p := by
  obtain ⟨i, rfl⟩ := cut_iff.mp he
  rw [edge, contact_val (h.chain.ne i)]
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact whole_iff.mpr ⟨_, h.src i⟩
  · exact whole_iff.mpr ⟨i.succ, h.root _⟩

theorem Good.agree (h : Good ω b c p)
    (ha : ∀ e : Bond, ∀ z ∈ e.val, z ∈ whole p → ω e = σ e) : Good σ b c p := by
  refine ⟨fun i => ?_, h.inj, h.src, h.dst⟩
  refine (Auxiliary59.cluster_eq_of_agree_touching _ _ (h.root i) ω σ ?_).mp (h.cl i)
  rintro e ⟨z, hz, hze⟩
  exact ha e z hze (whole_iff.mpr ⟨_, hz⟩)

theorem close_le (S : Finset Bond) (ω : Config) : setBonds S false ω ≤ ω := by
  intro e; by_cases he : e ∈ S <;> simp [setBonds, he]

theorem Live.piv (h : Live ω b c p) :
    c ∈ cluster ω b ∧ (cuts p : Set Bond) ⊆ pivotalBonds ω b c :=
  h.2.chain.pivotal rfl h.1

theorem Live.join (h : Live ω b c p) : whole p = cluster ω b := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := whole_iff.mp hz
    have ht := h.2.chain.prefix (close_le _ ω) i fun j _ => h.1 _ (cut_iff.mpr ⟨j, rfl⟩)
    have hr := cluster_mono (close_le _ ω) _ (h.2.chain.1 i)
    rw [← cluster_eq_of_mem ht, cluster_eq_of_mem hr]
    apply cluster_mono (close_le _ ω)
    rw [h.2.cl]; exact hi
  · intro hz
    induction hz with
    | refl => exact whole_iff.mpr ⟨0, h.2.root 0⟩
    | @tail x y _ hxy ih =>
      obtain ⟨hne, hopen⟩ := hxy
      let e : Bond := ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩
      by_cases he : e ∈ cuts p
      · exact h.2.inside he y (Sym2.mem_mk_right _ _)
      obtain ⟨i, hi⟩ := whole_iff.mp ih
      refine whole_iff.mpr ⟨i, ?_⟩
      rw [← Finset.mem_coe, ← h.2.cl] at hi ⊢
      exact Relation.ReflTransGen.tail hi ⟨hne, (ite_eq_right he).trans hopen⟩

theorem live_unique {q : Arc n} (hp : Live ω b c p) (hq : Live ω b c q)
    (he : cuts p = cuts q) : p = q := by
  have hh := hq.2
  rw [← he] at hh
  obtain ⟨hx, hy⟩ := hp.2.chain.unique he hh.chain hp.1
  refine Prod.ext (funext fun i => Finset.coe_injective ?_) (Prod.ext hx hy)
  rw [← hp.2.cl, ← hh.cl, hy]

def Paths : Prop := ∀ (ω : Config) (b c : Site), c ∈ cluster ω b →
  ∀ p : (openGraph ω).Walk b c, p.IsPath → ∀ e ∈ pivotalBonds ω b c, e.1 ∈ p.edges

theorem live_exists (ho : Paths) (hf : ∀ x, (cluster ω x).Finite) (hc : c ∈ cluster ω b)
    {S : Finset Bond} (hs : (S : Set Bond) ⊆ pivotalBonds ω b c) (hcard : S.card = n) :
    ∃ p : Arc n, Live ω b c p ∧ cuts p = S := by
  obtain ⟨w, hw⟩ := (reachable_cluster.mpr hc).exists_isPath
  obtain ⟨x,y,he,h⟩ := chain_from_path w hw hcard hs fun e he => ho _ _ _ hc w hw e (hs he)
  let η := setBonds S false ω
  let A (j : Fin (n+1)) := ((hf _).subset (cluster_mono (close_le S ω) (chainRoot b y j))).toFinset
  have ha (j) : cluster η (chainRoot b y j) = (A j : Set Site) := (Set.Finite.coe_toFinset _).symm
  refine ⟨(A,x,y), ?_, he⟩
  have he' : cuts (A,x,y) = S := he
  rw [Live, he']
  refine ⟨fun e he => (hs he).1, ha, fun i j hij => h.2 ?_, fun i => ?_, ?_⟩
  · change A i = A j at hij
    exact (ha i).trans ((congrArg (fun t : Finset Site => (t : Set Site)) hij).trans (ha j).symm)
  · change x i ∈ A i.castSucc
    rw [← Finset.mem_coe, ← ha]; exact h.source_mem _
  · change c ∈ A (Fin.last n)
    rw [← Finset.mem_coe, ← ha]; simpa using h.1 (Fin.last n)

theorem Live.mark (h : Live ω b c p) {l : Fin (n+1)} (hm : m ∈ p.1 l) (j : Fin n) :
    edge p j ∈ pivotalBonds ω b m ↔ j.val < l.val := by
  let ξ := Function.update ω (edge p j) false
  have hc := h.2.chain
  have hm' : m ∈ cluster (setBonds (cuts p) false ω) (chainRoot b p.2.2 l) := by
    rw [h.2.cl]; exact hm
  constructor
  · intro hp
    by_contra! hle
    have hs : setBonds (cuts p) false ω ≤ ξ := by
      intro e
      by_cases he : e = edge p j
      · subst e
        simp [setBonds, cut_iff.mpr (show ∃ i, edge p i = edge p j from ⟨j,rfl⟩)]
      · simpa only [ξ, Function.update_of_ne he] using close_le (cuts p) ω e
    have ht := hc.prefix hs l fun i hi => by
      have hne : edge p i ≠ edge p j := fun he =>
        (Nat.ne_of_lt (hi.trans_le hle)) (congrArg Fin.val (hc.contact_injective he))
      exact (Function.update_of_ne hne _ _).trans (h.1 _ (cut_iff.mpr ⟨i,rfl⟩))
    apply hp.2.2
    change m ∈ cluster ξ b
    rw [← cluster_eq_of_mem ht, cluster_eq_of_mem (cluster_mono hs _ (hc.1 l))]
    exact cluster_mono hs _ hm'
  · intro hj
    refine ⟨h.1 _ (cut_iff.mpr ⟨j,rfl⟩), h.join ▸ whole_iff.mpr ⟨l,hm⟩, fun hmξ => ?_⟩
    obtain ⟨i, hi, hmi⟩ := hc.cut (ω := ω) rfl j hmξ
    exact hj.not_ge ((hc.index_eq hmi hm') ▸ hi : l.val ≤ j.val)

theorem Live.mark_card (h : Live ω b c p) {l : Fin (n+1)} (hm : m ∈ p.1 l)
    (P : Finset Bond) (hP : ∀ e, e ∈ P ↔ e ∈ pivotalBonds ω b c ∩ pivotalBonds ω b m) :
    (cuts p ∩ P).card = l.val := by
  let f (i : Fin l.val) : Fin n := ⟨i.val, by omega⟩
  have he : cuts p ∩ P = Finset.univ.image (fun i => edge p (f i)) := by
    ext e
    rw [Finset.mem_inter, Finset.mem_image, hP]
    constructor
    · rintro ⟨he, -, hmj⟩
      obtain ⟨j,rfl⟩ := cut_iff.mp he
      exact ⟨⟨j, (h.mark hm j).mp hmj⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, -, rfl⟩
      have he := cut_iff.mpr (show ∃ j, edge p j = edge p (f i) from ⟨_,rfl⟩)
      exact ⟨he, h.piv.2 he, (h.mark hm _).mpr i.isLt⟩
  rw [he, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun i j hij => Fin.ext (congrArg (fun k : Fin n => k.val) (h.2.chain.contact_injective hij))

theorem sides (ho : Paths) (hf : ∀ x, (cluster ω x).Finite)
    (hm : m ∈ cluster ω b) {e : Bond} (he : e ∈ pivotalBonds ω b c) :
    m ∈ cluster (Function.update ω e false) b ∨ m ∈ cluster (Function.update ω e false) c := by
  obtain ⟨p,h,hp⟩ := live_exists ho hf he.2.1 (S := {e}) (by simpa using he) (n := 1) rfl
  have hcl := h.2.cl
  have hset : setBonds (cuts p) false ω = Function.update ω e false := by
    rw [hp]
    funext z
    by_cases hz : z = e <;> simp [hz, setBonds]
  simp only [hset] at hcl
  rw [← h.join] at hm
  obtain ⟨l, hl⟩ := whole_iff.mp hm
  rw [← Finset.mem_coe, ← hcl] at hl
  fin_cases l
  · exact Or.inl hl
  · right
    have hx : c ∈ cluster (Function.update ω e false) (chainRoot b p.2.2 (Fin.last 1)) := by
      rw [hcl]; exact h.2.dst
    rw [cluster_eq_of_mem hx]; exact hl

def ways (ω : Config) (b c m : Site) (l : Fin (n+1)) : ℝ≥0∞ :=
  (((pivotalBonds ω b c ∩ pivotalBonds ω b m).ncard.choose l.val : ℕ) : ℝ≥0∞) *
  (((pivotalBonds ω c b ∩ pivotalBonds ω c m).ncard.choose (n-l.val) : ℕ) : ℝ≥0∞)

def marked (ω : Config) (b c m : Site) (l : Fin (n+1)) :=
  {p : Arc n | Live ω b c p ∧ m ∈ p.1 l}

theorem count_marked (ho : Paths) (hf : ∀ x, (cluster ω x).Finite)
    (hc : c ∈ cluster ω b) (hm : m ∈ cluster ω b) (l : Fin (n+1)) (z : ℝ≥0∞) :
    (∑' _ : marked ω b c m l, z) = ways ω b c m l * z := by
  have hb := (mem_cluster_comm _ _ _).mp hc
  have hm' : m ∈ cluster ω c := by rw [cluster_eq_of_mem hc]; exact hm
  have hs : pivotalBonds ω c b = pivotalBonds ω b c := by
    ext e
    simp only [pivotalBonds, Set.mem_ofPred_eq, mem_cluster_comm ω c b,
      mem_cluster_comm (Function.update ω e false) c b]
  let P := ((pivotalBonds_finite hc).inter_of_left (pivotalBonds ω b m)).toFinset
  let Q := ((pivotalBonds_finite hb).inter_of_left (pivotalBonds ω c m)).toFinset
  have hP (e) : e ∈ P ↔ e ∈ pivotalBonds ω b c ∩ pivotalBonds ω b m := Set.Finite.mem_toFinset _
  have hQ (e) : e ∈ Q ↔ e ∈ pivotalBonds ω b c ∩ pivotalBonds ω c m := by
    simp only [Q, Set.Finite.mem_toFinset, hs]
  have hd : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨h, h₁⟩ := (hP e).mp he
    exact (sides ho hf hm h).elim h₁.2.2 ((hQ e).mp he').2.2.2
  have hu (e) : e ∈ P ∪ Q ↔ e ∈ pivotalBonds ω b c := by
    rw [Finset.mem_union, hP, hQ]
    refine ⟨fun h => h.elim And.left And.left, fun he => ?_⟩
    by_cases h : m ∈ cluster (Function.update ω e false) b
    · exact Or.inr ⟨he, he.1, hm', fun h' => he.2.2 (by
        rw [← cluster_eq_of_mem h, cluster_eq_of_mem h']; exact mem_cluster_self _ _)⟩
    exact Or.inl ⟨he, he.1, hm, h⟩
  let T := (P ∪ Q).powerset.filter fun S => S.card = n ∧ (S ∩ P).card = l.val
  have hT (S : Finset Bond) : S ∈ T ↔
      (S : Set Bond) ⊆ pivotalBonds ω b c ∧ S.card = n ∧ (S ∩ P).card = l.val := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact and_congr (show S ⊆ P ∪ Q ↔ _ from
      ⟨fun h e he => (hu e).mp (h he), fun h e he => (hu e).mpr (h he)⟩) Iff.rfl
  let f (p : marked ω b c m l) : T := ⟨cuts p.val, (hT _).mpr
    ⟨p.property.1.piv.2, p.property.1.2.chain.card_contacts, p.property.1.mark_card p.property.2 P hP⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p q he => Subtype.ext (live_unique p.property.1 q.property.1
      (congrArg Subtype.val he)), fun S => ?_⟩
    obtain ⟨hsu,hsc,hsp⟩ := (hT _).mp S.property
    obtain ⟨p,hp,he⟩ := live_exists ho hf hc hsu hsc
    obtain ⟨j,hj⟩ := whole_iff.mp (hp.join.symm ▸ hm : m ∈ whole p)
    have hjl : j = l := Fin.ext ((hp.mark_card hj P hP).symm.trans (by rw [he,hsp]))
    exact ⟨⟨p,hp,hjl ▸ hj⟩, Subtype.ext he⟩
  rw [(Equiv.ofBijective f hbij).tsum_eq (fun _ => z), tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  dsimp only [T]
  rw [split_subset_count P Q hd n l (by omega), Nat.cast_mul]
  simp only [P, Q, ways, Set.ncard_eq_toFinset_card _ ((pivotalBonds_finite hc).inter_of_left
    (pivotalBonds ω b m)), Set.ncard_eq_toFinset_card _ ((pivotalBonds_finite hb).inter_of_left
    (pivotalBonds ω c m))]

abbrev Pair := Fin 2 → Site
abbrev Lab := Site × Site × Pair × Pair
abbrev Test := Config → Set Site → Set Site → Site → Site → Pair → Pair → ℝ≥0∞
abbrev Data (n d : ℕ) := Lab × Arc n × Arc d

variable {s : Lab} {l : Fin (n+1)} {t : Fin (d+1)}

def weight (L : ℕ) (g : Test) (ω : Config) (A H : Set Site) (s : Lab) : ℝ≥0∞ :=
  (∏ j, ENNReal.ofReal (interaction L (s.2.2.2 j - s.2.2.1 j))) *
    g ω A H s.1 s.2.1 s.2.2.1 s.2.2.2 / (A.encard : ℝ≥0∞)

def cost (L : ℕ) (p : Arc n) : ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal (interaction L (p.2.2 j - p.2.1 j))

def valid (ω : Config) (l : Fin (n+1)) (t : Fin (d+1)) (s : Lab) (p : Arc n) (q : Arc d) :=
  0 ∈ whole p ∧ Disjoint (whole p) (whole q) ∧ s.1 ∈ p.1 l ∧ s.2.1 ∈ q.1 t ∧
    Good ω (s.2.2.1 1) (s.2.2.1 0) p ∧ Good ω (s.2.2.2 0) (s.2.2.2 1) q

def active (ω : Config) (l : Fin (n+1)) (t : Fin (d+1)) (s : Lab) (p : Arc n) (q : Arc d) :=
  0 ∈ whole p ∧ Disjoint (whole p) (whole q) ∧
    p ∈ marked ω (s.2.2.1 1) (s.2.2.1 0) s.1 l ∧ q ∈ marked ω (s.2.2.2 0) (s.2.2.2 1) s.2.1 t

def closedTerm (L : ℕ) (g : Test) (l : Fin (n+1)) (t : Fin (d+1)) (D : Data n d)
    (ω : Config) : ℝ≥0∞ :=
  let (s,p,q) := D
  if valid ω l t s p q then cost L p * cost L q *
    weight L g (setBonds (cuts p ∪ cuts q) true ω) (whole p) (whole q) s else 0

def openTerm (L : ℕ) (g : Test) (l : Fin (n+1)) (t : Fin (d+1)) (D : Data n d)
    (ω : Config) : ℝ≥0∞ :=
  let (s,p,q) := D
  if active ω l t s p q then weight L g ω (whole p) (whole q) s else 0

theorem Good.sep {a z : Site} {η : Config} (_hp : Good ω b c p) (hq : Good η a z q)
    (hd : Disjoint (whole p) (whole q)) {e} (he : e ∈ cuts q) :
    ∀ x ∈ e.val, x ∉ whole p :=
  fun x hx h => Set.disjoint_left.mp hd h (hq.inside he x hx)

theorem Good.adapt {a z : Site} {η : Config} (hp : Good σ b c p) (hq : Good η a z q)
    (hd : Disjoint (whole p) (whole q)) (hσ : σ = setBonds (cuts p ∪ cuts q) false ω ∨
      σ = setBonds (cuts p) false ω) :
    Good (setBonds (cuts p) false ω) b c p ∧
      Good (setBonds (cuts p ∪ cuts q) false ω) b c p := by
  have he (e : Bond) (x) (hx : x ∈ e.val) (hm : x ∈ whole p) :
      setBonds (cuts p ∪ cuts q) false ω e = setBonds (cuts p) false ω e := by
    have hne : e ∉ cuts q := fun h => hp.sep hq hd h x hx hm
    simp [setBonds, hne]
  rcases hσ with rfl | rfl
  · exact ⟨hp.agree he, hp⟩
  · exact ⟨hp, hp.agree fun e x hx hm => (he e x hx hm).symm⟩

theorem active_iff :
    active ω l t s p q ↔ (∀ e ∈ cuts p ∪ cuts q, ω e = true) ∧
      valid (setBonds (cuts p ∪ cuts q) false ω) l t s p q := by
  constructor
  · rintro ⟨h0,hd,⟨⟨hop,hp⟩,hv⟩,⟨⟨hoq,hq⟩,hw⟩⟩
    refine ⟨fun e he => (Finset.mem_union.mp he).elim (hop e) (hoq e),h0,hd,hv,hw,
      (hp.adapt hq hd (ω := ω) (.inr rfl)).2, ?_⟩
    rw [Finset.union_comm]
    exact (hq.adapt hp hd.symm (ω := ω) (.inr rfl)).2
  · rintro ⟨ho,h0,hd,hv,hw,hp,hq⟩
    refine ⟨h0,hd,⟨⟨fun e he => ho e (Finset.mem_union_left _ he),
      (hp.adapt hq hd (ω := ω) (.inl rfl)).1⟩,hv⟩,
      ⟨⟨fun e he => ho e (Finset.mem_union_right _ he), ?_⟩,hw⟩⟩
    exact (hq.adapt hp hd.symm (ω := ω) (.inl (by rw [Finset.union_comm]))).1

theorem Good.rate (hp : Good ω b c p) (L : ℕ) :
    (∀ e ∈ cuts p, bondRate L e = entryJ L) ↔
      ∀ j, interaction L (p.2.2 j - p.2.1 j) = entryJ L := by
  constructor
  · intro h j
    rw [← rate_contact L (hp.chain.ne j)]
    exact h _ (cut_iff.mpr ⟨j,rfl⟩)
  · intro h e he
    obtain ⟨j,rfl⟩ := cut_iff.mp he
    exact (rate_contact L (hp.chain.ne j)).trans (h j)

theorem Good.cost_zero (hp : Good ω b c p) (h : ¬∀ e ∈ cuts p, bondRate L e = entryJ L) :
    cost L p = 0 := by
  rw [hp.rate] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [(interaction_cases L _).resolve_right hi, ENNReal.ofReal_zero])

def eligible (L : ℕ) (p : Arc n) (q : Arc d) :=
  (cuts p ∪ cuts q).card = n + d ∧ ∀ e ∈ cuts p ∪ cuts q, bondRate L e = entryJ L

theorem valid.card (h : valid ω l t s p q) : (cuts p ∪ cuts q).card = n + d := by
  obtain ⟨_, hd, _, _, hp,hq⟩ := h
  have dis : Disjoint (cuts p) (cuts q) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨x,hx⟩ : ∃ x, x ∈ e.val := by
      induction e.val using Sym2.ind with | _ a b => exact ⟨a,Sym2.mem_mk_left _ _⟩
    exact hp.sep hq hd he' x hx (hp.inside he x hx)
  exact (Finset.card_union_of_disjoint dis).trans (congrArg₂ (· + ·)
    hp.chain.card_contacts hq.chain.card_contacts)

theorem valid.cost_eq (h : valid ω l t s p q) (hL : 1 ≤ L) :
    cost L p * cost L q = if eligible L p q then ENNReal.ofReal (entryJ L ^ (n+d)) else 0 := by
  have hp := h.2.2.2.2.1
  have hq := h.2.2.2.2.2
  have hiff : eligible L p q ↔ (∀ e ∈ cuts p, bondRate L e = entryJ L) ∧
      (∀ e ∈ cuts q, bondRate L e = entryJ L) := by
    simp only [eligible,h.card,true_and, Finset.forall_mem_union]
  rw [if_congr hiff rfl rfl]
  split_ifs with hh
  · rw [ENNReal.ofReal_pow (entryJ_pos hL).le, pow_add]
    simp [cost, (hp.rate L).mp hh.1, (hq.rate L).mp hh.2,
      Finset.prod_const]
  · rcases not_and_or.mp hh with h₁|h₂
    · rw [hp.cost_zero h₁, zero_mul]
    · rw [hq.cost_zero h₂, mul_zero]

theorem measurableSet_const (P : Prop) : MeasurableSet {_ω : Config | P} := by
  by_cases h : P <;> simp [h]

theorem ms_good : MeasurableSet {ω | Good ω b c p} := by
  have he : {ω | Good ω b c p} =
      (⋂ i, {ω | cluster ω (chainRoot b p.2.2 i) = (p.1 i : Set Site)}) ∩
      { _ω : Config | Function.Injective p.1 ∧ (∀ i : Fin n, p.2.1 i ∈ p.1 i.castSucc) ∧
        c ∈ p.1 (Fin.last n)} := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.cl,h.inj,h.src,h.dst⟩, fun ⟨x,y,z,w⟩ => ⟨x,y,z,w⟩⟩
  rw [he]
  exact (MeasurableSet.iInter fun _ => measurableSet_cluster_eq _ _).inter
    (measurableSet_const _)

theorem ms_valid : MeasurableSet {ω | valid ω l t s p q} := by
  unfold valid
  simp only [Set.ofPred_and]
  exact (measurableSet_const _).inter ((measurableSet_const _).inter
    ((measurableSet_const _).inter ((measurableSet_const _).inter (ms_good.inter ms_good))))

theorem ms_active : MeasurableSet {ω | active ω l t s p q} := by
  simp only [active_iff, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (ms_valid.preimage (setBonds_measurable _ _))
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply e) (measurableSet_singleton _)

variable {g : Test}

def meas (g : Test) := ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)

theorem mw (hg : meas g) {A H : Set Site} : Measurable fun ω => weight L g ω A H s :=
  (measurable_const.mul (hg _ _ _ _ _ _)).div_const _

theorem mc (hg : meas g) (D : Data n d) : Measurable (closedTerm L g l t D) :=
  Measurable.ite ms_valid (measurable_const.mul ((mw hg).comp (setBonds_measurable _ _)))
    measurable_const

theorem mo (hg : meas g) (D : Data n d) : Measurable (openTerm L g l t D) :=
  Measurable.ite ms_active (mw hg) measurable_const

def factor (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  ENNReal.ofReal ((entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) ^ m)

def Switch (L : ℕ) (β : ℝ≥0) := ∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = entryJ L) →
    ∀ G : Config → ℝ≥0∞, Measurable G →
      ENNReal.ofReal (entryJ L ^ R.card) *
          (∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (setBonds R true ω)
            else 0) ∂percolationMeasure L β) =
        factor L β R.card *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β

theorem switch_one (hL : 1 ≤ L) (hs : Switch L β) (hg : meas g) (D : Data n d) :
    (∫⁻ ω, closedTerm L g l t D ω ∂percolationMeasure L β) =
      factor L β (n+d) * ∫⁻ ω, openTerm L g l t D ω ∂percolationMeasure L β := by
  obtain ⟨s,p,q⟩ := D
  let R := cuts p ∪ cuts q
  let G (ω : Config) := if valid (setBonds R false ω) l t s p q then
    weight L g ω (whole p) (whole q) s else 0
  have hG : Measurable G := Measurable.ite
    (ms_valid.preimage (setBonds_measurable R false)) (mw hg) measurable_const
  have op (ω) : openTerm L g l t (s,p,q) ω = if ∀ e ∈ R, ω e = true then G ω else 0 := by
    simp only [openTerm,active_iff,ite_and,G,R]
  by_cases he : eligible L p q
  · simp_rw [op]
    rw [← show R.card = n+d from he.1, ← hs R he.2 G hG,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    by_cases hc : ∀ e ∈ R, ω e = false
    · have heq : setBonds R false (setBonds R true ω) = ω := by
        funext e
        by_cases h : e ∈ R <;> simp [setBonds,h,show e ∈ R → ω e = false from hc e]
      rw [ite_eq_left hc]
      dsimp only [G, closedTerm]
      rw [heq]
      by_cases h : valid ω l t s p q
      · rw [ite_eq_left h,ite_eq_left h,h.cost_eq hL,ite_eq_left he,show R.card = n+d from he.1]
      · rw [ite_eq_right h,ite_eq_right h,mul_zero]
    · have hn : ¬ valid ω l t s p q := fun h => hc (Finset.forall_mem_union.mpr
        ⟨h.2.2.2.2.1.chain.closed,h.2.2.2.2.2.chain.closed⟩)
      rw [ite_eq_right hc, mul_zero]; exact ite_eq_right hn
  · have hz : ∀ ω, closedTerm L g l t (s,p,q) ω = 0 := by
      intro ω
      dsimp only [closedTerm]
      split_ifs with hv
      · rw [hv.cost_eq hL,ite_eq_right he,zero_mul]
      · rfl
    have ha : (fun ω => openTerm L g l t (s,p,q) ω) =ᵐ[percolationMeasure L β] fun _ => 0 := by
      filter_upwards [ae_open_rate L β] with ω hω
      have hn : ¬active ω l t s p q := fun h =>
        let hv := active_iff.mp h
        he ⟨hv.2.card, fun e hh => hω e (hv.1 e hh)⟩
      exact ite_eq_right hn
    rw [lintegral_congr_ae ha]
    simp [hz]

theorem switch_sum (hL : 1 ≤ L) (hs : Switch L β) (hg : meas g) (l : Fin (n+1))
    (t : Fin (d+1)) :
    (∫⁻ ω, ∑' D, closedTerm L g l t D ω ∂percolationMeasure L β) =
      factor L β (n+d) * ∫⁻ ω, ∑' D, openTerm L g l t D ω ∂percolationMeasure L β := by
  rw [lintegral_tsum fun D => (mc hg D).aemeasurable,
      lintegral_tsum fun D => (mo hg D).aemeasurable, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun D => switch_one hL hs hg D

theorem cl_at {A : Set Site} (hA : A ∈ clusters ω) {z : Site} (hz : z ∈ A) :
    cluster ω z = A := by
  obtain ⟨x,rfl⟩ := hA
  exact cluster_eq_of_mem hz

theorem disj {A B : Set Site} (ha : A ∈ clusters ω) (hb : B ∈ clusters ω) (hn : A ≠ B) :
    Disjoint A B :=
  Set.disjoint_left.mpr fun _ hx hy => hn ((cl_at ha hx).symm.trans (cl_at hb hy))

theorem first_whole (h : active ω l t s p q) : whole p = cluster ω 0 :=
  (cl_at (show whole p ∈ clusters ω from ⟨_,h.2.2.1.1.join.symm⟩) h.1).symm

theorem Live.endpoints (hp : Live ω b c p) (l : Fin (n+1)) (hm : m ∈ p.1 l) :
    m ∈ whole p ∧ b ∈ whole p ∧ c ∈ whole p := by
  refine ⟨whole_iff.mpr ⟨l,hm⟩,?_⟩
  rw [hp.join]
  exact ⟨mem_cluster_self _ _,hp.piv.1⟩

abbrev Other (ω : Config) := {H : Set Site // H ∈ clusters ω ∧ H ≠ cluster ω 0}
abbrev Contact (ω : Config) := Σ H : Other ω,
  (cluster ω 0) × H.val × (Fin 2 → cluster ω 0) × (Fin 2 → H.val)

def labels (u : Contact ω) : Lab :=
  (u.2.1, u.2.2.1, fun j => (u.2.2.2.1 j).val, fun j => (u.2.2.2.2 j).val)

theorem labels_inj : Function.Injective (labels (ω := ω)) := by
  rintro ⟨H,v,w,x,y⟩ ⟨H',v',w',x',y'⟩ he
  simp only [labels, Prod.mk.injEq] at he
  obtain ⟨hv,hw,hx,hy⟩ := he
  have hH : H = H' := Subtype.ext ((cl_at H.property.1 w.property).symm.trans
    ((congrArg (cluster ω) hw).trans (cl_at H'.property.1 w'.property)))
  subst H'
  have : v = v' := Subtype.ext hv
  have : w = w' := Subtype.ext hw
  have : x = x' := funext fun j => Subtype.ext (congrFun hx j)
  have : y = y' := funext fun j => Subtype.ext (congrFun hy j)
  congr

theorem active.range (h : active ω l t s p q) : s ∈ Set.range (labels (ω := ω)) := by
  obtain ⟨v,w,x,y⟩ := s
  have hA := first_whole h
  obtain ⟨hv,hx₁,hx₀⟩ := h.2.2.1.1.endpoints l h.2.2.1.2
  obtain ⟨hw,hy₀,hy₁⟩ := h.2.2.2.1.endpoints t h.2.2.2.2
  rw [hA] at hv hx₁ hx₀
  have hH : whole q ∈ clusters ω := ⟨_, h.2.2.2.1.join.symm⟩
  have hn : whole q ≠ cluster ω 0 := fun he =>
    Set.disjoint_left.mp h.2.1 h.1 (he.symm ▸ mem_cluster_self _ _)
  have hx (j : Fin 2) : x j ∈ cluster ω 0 := by fin_cases j <;> assumption
  have hy (j : Fin 2) : y j ∈ whole q := by fin_cases j <;> assumption
  exact ⟨⟨⟨_,hH,hn⟩,⟨v,hv⟩,⟨w,hw⟩,fun j => ⟨x j,hx j⟩,fun j => ⟨y j,hy j⟩⟩, rfl⟩

def choices (ω : Config) (l : Fin (n+1)) (t : Fin (d+1)) (s : Lab) :=
  ways ω (s.2.2.1 1) (s.2.2.1 0) s.1 l * ways ω (s.2.2.2 0) (s.2.2.2 1) s.2.1 t

theorem fiber (ho : Paths) (hf : ∀ x, (cluster ω x).Finite) (u : Contact ω) :
    (∑' a : Arc n × Arc d, openTerm L g l t (labels u,a) ω) =
      choices ω l t (labels u) * weight L g ω (cluster ω 0) u.1.val (labels u) := by
  let s := labels u
  let P := marked ω (s.2.2.1 1) (s.2.2.1 0) s.1 l
  let Q := marked ω (s.2.2.2 0) (s.2.2.2 1) s.2.1 t
  have hp : cluster ω (s.2.2.1 1) = cluster ω 0 := cluster_eq_of_mem (u.2.2.2.1 1).property
  have hq : cluster ω (s.2.2.2 0) = u.1.val := cl_at u.1.property.1 (u.2.2.2.2 0).property
  have hsub : Function.support (fun a : Arc n × Arc d => openTerm L g l t (labels u,a) ω)
      ⊆ Set.range (fun a : P × Q => (a.1.val,a.2.val)) := by
    rintro ⟨p,q⟩ h
    have ha : active ω l t s p q := by
      by_contra hn
      exact h (ite_eq_right hn)
    exact ⟨(⟨p,ha.2.2.1⟩,⟨q,ha.2.2.2⟩),rfl⟩
  have hinj : Function.Injective (fun a : P × Q => (a.1.val,a.2.val)) :=
    fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← hinj.tsum_eq hsub, tsum_prod']
  let z := weight L g ω (cluster ω 0) u.1.val s
  have hv : s.1 ∈ cluster ω (s.2.2.1 1) := hp.symm ▸ u.2.1.property
  have hw : s.2.1 ∈ cluster ω (s.2.2.2 0) := hq.symm ▸ u.2.2.1.property
  have hx : s.2.2.1 0 ∈ cluster ω (s.2.2.1 1) := hp.symm ▸ (u.2.2.2.1 0).property
  have hy : s.2.2.2 1 ∈ cluster ω (s.2.2.2 0) := hq.symm ▸ (u.2.2.2.2 1).property
  trans ∑' _ : P, ∑' _ : Q, z
  · refine tsum_congr fun p => tsum_congr fun q => ?_
    have ep := p.property.1.join.trans hp
    have eq := q.property.1.join.trans hq
    have ha : active ω l t s p q := by
      refine ⟨by rw [ep]; exact mem_cluster_self _ _, ?_,p.property,q.property⟩
      rw [ep,eq]
      exact disj ⟨0,rfl⟩ u.1.property.1 (Ne.symm u.1.property.2)
    change openTerm L g l t (s,p.val,q.val) ω = z
    dsimp only [openTerm]
    rw [ite_eq_left ha,ep,eq]
  · unfold P Q
    rw [count_marked ho hf hy hw t, count_marked ho hf hx hv l, ← mul_assoc]
    rfl

def tested (g : Test) (l : Fin (n+1)) (t : Fin (d+1)) (c : ℝ≥0∞) : Test :=
  fun ω A H v w x y => c * choices ω l t (v,w,x,y) * g ω A H v w x y

def contactSum (L : ℕ) (g : Test) (ω : Config) (A : Set Site) :=
  ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
    ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
        g ω A H v w (fun j => x j) (fun j => y j)

theorem open_sum (ho : Paths) (hf : ∀ x, (cluster ω x).Finite) (C : ℝ≥0∞) :
    contactSum L (tested g l t C) ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) =
      C * ∑' D, openTerm L g l t D ω := by
  have hsub : Function.support (fun s : Lab =>
      ∑' a : Arc n × Arc d, openTerm L g l t (s,a) ω) ⊆ Set.range (labels (ω := ω)) := by
    intro s h
    by_contra hn
    apply h
    refine tsum_eq_zero_iff.mpr fun a => ?_
    exact ite_eq_right (fun ha => hn (active.range ha))
  rw [tsum_prod', ← labels_inj.tsum_eq hsub]
  simp_rw [fiber ho hf]
  rw [← ENNReal.tsum_mul_left, tsum_sigma']
  simp_rw [tsum_prod']
  unfold contactSum
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun H => tsum_congr fun v => tsum_congr fun w =>
    tsum_congr fun x => tsum_congr fun y => ?_
  dsimp only [tested, labels, weight]
  rw [div_eq_mul_inv]
  ac_rfl

theorem integrated (ho : Paths) (hg : meas g) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (l : Fin (n+1)) (t : Fin (d+1)) (C : ℝ≥0∞) :
    rootBracket L β (contactSum L (tested g l t C)) =
      C * ∫⁻ ω, ∑' D, openTerm L g l t D ω ∂percolationMeasure L β := by
  unfold rootBracket
  rw [← lintegral_const_mul _ (Measurable.tsum fun D => mo (L := L) (l := l) (t := t) hg D)]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hf
  exact open_sum ho hf C

theorem finite_ae (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x, (cluster ω x).Finite :=
  Auxiliary2965.ae_finite_clusters hβ

end
end Auxiliary1017
end Z6
