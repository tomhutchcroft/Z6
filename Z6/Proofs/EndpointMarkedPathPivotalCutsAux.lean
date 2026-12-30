module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import all Z6.Proofs.PivotalShortStretchBoundAux
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Combinatorics.PivotalOrder
import Z6.Bridge.Sharpness
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.Rerooting
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.PivotalShortStretchBound
import Z6.Proofs.PivotalTruncatedExponentialBound
import Z6.Proofs.GhostPivotalFactorialBound
import Z6.Proofs.GhostPivotalFactorialRecursion
import Z6.Proofs.GhostHittingScoreDerivativeBound
import Z6.Evolution.ExplorationScore
import Z6.Evolution.ScoreDerivative
import Z6.Assembly.ExplorationScoreVariance
import Z6.Proofs.BetaLeFlowB
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Endpoint marked paths and cuts of pivotal bonds -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1026
open Auxiliary107 Auxiliary159 TreeWitnesses SimpleGraph
noncomputable section

private def Gap (s : Finset ℕ) (N i j : ℕ) : Prop :=
  let a := insert 0 (insert (N + 1) s)
  i ∈ a ∧ j ∈ a ∧ i < j ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k

private def shortSets (n m N : ℕ) :=
  ((Finset.Icc 1 N).powersetCard n).filter fun b =>
    let a := insert 0 (insert (N + 1) b)
    ∃ i ∈ a, ∃ j ∈ a, i < j ∧ j - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k

private theorem short_bound {n : ℕ} (hn : 1 ≤ n) (m N : ℕ) :
    (shortSets n m N).card ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1) := by
  let S := (Finset.Icc 1 N).powersetCard (n-1)
  let A (t : Finset ℕ) := insert 0 (insert (N+1) t)
  let B (t : Finset ℕ) (i : ℕ) := (Finset.Icc 1 (m+8)).image fun k =>
    insert (if i = N+1 then i-k else i+k) t
  have sub : shortSets n m N ⊆ S.biUnion fun t => (A t).biUnion (B t) := by
    intro b hb
    obtain ⟨hb, i, hi, j, hj, hij, hd, hg⟩ := Finset.mem_filter.mp hb
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hb
    have he (k) (hk : k ∈ b) : b.erase k ∈ S :=
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs,
        by rw [Finset.card_erase_of_mem hk, hc]⟩
    simp only [Finset.mem_insert] at hi hj
    have hk : j-i ∈ Finset.Icc 1 (m+8) := Finset.mem_Icc.mpr ⟨by omega, hd⟩
    by_cases h : j = N+1
    · have hi' : i ∈ b := by
        rcases hi with rfl | rfl | hi
        · have := Finset.card_pos.mp (show 0 < b.card by omega)
          obtain ⟨x, hx⟩ := this
          have := Finset.mem_Icc.mp (hs hx)
          specialize hg x (by simp [hx])
          omega
        · omega
        · exact hi
      refine Finset.mem_biUnion.mpr ⟨_, he i hi', Finset.mem_biUnion.mpr ⟨N+1,
        by simp [A], Finset.mem_image.mpr ⟨_, hk, ?_⟩⟩⟩
      rw [ite_eq_left rfl, show N+1-(j-i) = i by omega, Finset.insert_erase hi']
    · have hj' : j ∈ b := by grind
      have hi' : i ∈ A (b.erase j) := by simp only [A, Finset.mem_insert, Finset.mem_erase]; grind
      have hne : i ≠ N+1 := by have := Finset.mem_Icc.mp (hs hj'); omega
      refine Finset.mem_biUnion.mpr ⟨_, he j hj', Finset.mem_biUnion.mpr ⟨_, hi',
        Finset.mem_image.mpr ⟨_, hk, ?_⟩⟩⟩
      rw [ite_eq_right hne, show i+(j-i) = j by omega, Finset.insert_erase hj']
  refine (Finset.card_le_card sub).trans ?_
  rw [mul_comm _ ((N+1) ^ _)]
  have hS : S.card ≤ (N+1) ^ (n-1) := by
    unfold S
    rw [ Finset.card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by simp) _)
  refine (Finset.card_biUnion_le_card_mul S _ ((n+1)*(m+8)) ?_).trans (Nat.mul_le_mul_right _ hS)
  intro t ht
  have ha : (A t).card ≤ n+1 := by
    have := (Finset.mem_powersetCard.mp ht).2
    unfold A
    have := Finset.card_insert_le 0 (insert (N+1) t)
    have := Finset.card_insert_le (N+1) t
    omega
  refine (Finset.card_biUnion_le_card_mul _ _ (m+8) ?_).trans (Nat.mul_le_mul_right _ ha)
  exact fun i _ => Finset.card_image_le.trans (by simp)

variable {ω : Bond → Bool} {z : Site} {b : Finset Bond} {n m N : ℕ}

private abbrev piv (ω : Config) (z : Site) := pivotalBonds ω 0 z
private abbrev cut (ω : Config) (b : Finset Bond) := setBonds b false ω
private abbrev inside (ω : Config) (z : Site) (S : Set Site) :=
  {e ∈ piv ω z | ∀ u ∈ e.val, u ∈ S}
private abbrev shortPiece (m : ℕ) (ω : Config) (z : Site) (b : Finset Bond) :=
  ∃ x ∈ cluster ω 0, (inside ω z (cluster (cut ω b) x)).ncard < m+8
private abbrev cuts (n : ℕ) (ω : Config) (z : Site) :=
  {b : Finset Bond | b.card = n ∧ (↑b : Set Bond) ⊆ piv ω z}

section
variable (p : (openGraph ω).Walk 0 z) (hp : p.IsPath)
private abbrev idx (e : Bond) := p.edges.idxOf e.val

private theorem ends {e : Bond} (he : e ∈ piv ω z) :
    idx p e < p.length ∧ e.val = s(p.getVert (idx p e), p.getVert (idx p e+1)) := by
  have h := List.idxOf_lt_length_iff.mpr (Auxiliary21.mem_edges p he)
  exact ⟨by simpa [idx] using h, by rw [idx, ← Walk.getElem_edges h, List.getElem_idxOf]⟩

include hp

private theorem same (hb : (↑b : Set Bond) ⊆ piv ω z) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    p.getVert j ∈ cluster (cut ω b) (p.getVert i) ↔
    ∀ e ∈ b, (idx p e < i ↔ idx p e < j) := by
  have side (e : Bond) (he : e ∈ b) (k : ℕ) (hk : k ≤ p.length) :
      p.getVert k ∈ cluster (Function.update ω e false) 0 ↔ ¬ idx p e < k := by
    have hag (f : Bond) (hf : f ∉ ({e} : Finset Bond)) :
        Function.update ω e false f = ω f := Function.update_of_ne (by simpa using hf) _ _
    constructor
    · intro h hlt
      apply (hb he).2.2
      have hc := Auxiliary108.interval_avoids p hp hk le_rfl {e}
        (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact Or.inl hlt) hag
      rw [Walk.getVert_length] at hc
      exact h.trans hc
    · intro h
      simpa only [Walk.getVert_zero] using Auxiliary108.interval_avoids p hp (Nat.zero_le _) hk {e}
        (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact Or.inr (le_of_not_gt h)) hag
  constructor
  · intro h e he
    have h' := cluster_mono (Auxiliary108.setBonds_false_le_update b ω he) _ h
    apply not_iff_not.mp
    rw [← side e he i hi, ← side e he j hj]
    exact ⟨fun h₀ => h₀.trans h', fun h₀ => h₀.trans ((mem_cluster_comm _ _ _).mp h')⟩
  · intro h
    have hag (f : Bond) (hf : f ∉ b) : cut ω b f = ω f := ite_eq_right hf
    rcases le_total i j with hle|hle
    · exact Auxiliary108.interval_avoids p hp hle hj b
        (fun e he => by specialize h e he; unfold idx at h; omega) hag
    · exact (mem_cluster_comm _ _ _).mp (Auxiliary108.interval_avoids p hp hle hi b
        (fun e he => by specialize h e he; unfold idx at h; omega) hag)

omit hp in
private theorem represented (hb : (↑b : Set Bond) ⊆ piv ω z) {x : Site} (hx : x ∈ cluster ω 0) :
    ∃ i ≤ p.length, cluster (cut ω b) x = cluster (cut ω b) (p.getVert i) := by
  induction hx with
  | refl => exact ⟨0, Nat.zero_le _, by simp⟩
  | @tail a c _ hac ih =>
    obtain ⟨hn, ho⟩ := hac
    let e : Bond := ⟨s(a,c), Sym2.mk_isDiag_iff.not.mpr hn⟩
    by_cases he : e ∈ b
    · obtain ⟨hl,h⟩ := ends p (hb he)
      change s(a,c) = _ at h
      rcases Sym2.eq_iff.mp h with ⟨_,hc⟩|⟨_,hc⟩
      · exact ⟨_,hl, by rw [hc]⟩
      · exact ⟨_,hl.le, by rw [hc]⟩
    obtain ⟨i, hi, ha⟩ := ih
    have hc : c ∈ cluster (cut ω b) a :=
      Relation.ReflTransGen.single ⟨hn, (ite_eq_right he).trans ho⟩
    exact ⟨_, hi, (cluster_eq_of_mem hc).trans ha⟩

private theorem internal (hb : (↑b : Set Bond) ⊆ piv ω z) {i : ℕ} (hi : i ≤ p.length)
    {e : Bond} (he : e ∈ piv ω z) :
    e ∈ inside ω z (cluster (cut ω b) (p.getVert i)) ↔
      ∀ f ∈ b, (if idx p f < i then idx p f < idx p e else idx p e < idx p f) := by
  obtain ⟨hl,heq⟩ := ends p he
  simp only [inside, Set.mem_ofPred_eq, he, true_and, heq, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq, same p hp hb hi hl.le, same p hp hb hi hl]
  constructor
  · rintro ⟨h₁,h₂⟩ f hf
    specialize h₁ f hf
    specialize h₂ f hf
    split <;> omega
  · intro h
    constructor <;> intro f hf <;> specialize h f hf <;> split at h <;> omega
end

private structure Ranking (p : (openGraph ω).Walk 0 z) (N : ℕ) where
  r : Bond → ℕ
  bij : BijOn r (piv ω z) (Icc 1 N)
  ord : ∀ e ∈ piv ω z, ∀ f ∈ piv ω z, r e < r f ↔ idx p e < idx p f

private theorem ranking (hz : z ∈ cluster ω 0) (p : (openGraph ω).Walk 0 z) :
    Nonempty (Ranking p (pivotalDist ω 0 z)) := by
  have hi : InjOn (idx p) (piv ω z) := fun e he _ _ h =>
    Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p he)).mp h)
  let S := ((pivotalBonds_finite hz).image (idx p)).toFinset
  have hS : (↑S : Set ℕ) = idx p '' piv ω z := Set.Finite.coe_toFinset _
  have h : S.card = pivotalDist ω 0 z := by rw [← ncard_coe_finset, hS, hi.ncard_image]; rfl
  let g := S.orderIsoOfFin h
  let r (e : Bond) := if he : idx p e ∈ S then (g.symm ⟨_,he⟩).val + 1 else 0
  have hm (e) (he : e ∈ piv ω z) : idx p e ∈ S := by
    rw [← Finset.mem_coe, hS]; exact mem_image_of_mem _ he
  have heq (e) (he : e ∈ piv ω z) : r e = (g.symm ⟨_,hm e he⟩).val+1 := dite_eq_left _
  have ho (e) (he : e ∈ piv ω z) (f) (hf : f ∈ piv ω z) :
      r e < r f ↔ idx p e < idx p f := by
    rw [heq e he, heq f hf, Nat.add_lt_add_iff_right, ← Fin.lt_def, OrderIso.lt_iff_lt]
    rfl
  refine ⟨⟨r, ⟨?_, ?_, ?_⟩, ho⟩⟩
  · intro e he
    rw [heq e he]
    exact ⟨Nat.succ_pos _, (g.symm ⟨_,hm e he⟩).isLt⟩
  · intro e he f hf hef
    apply hi he hf
    have := ho e he f hf
    have := ho f hf e he
    omega
  · intro k hk
    obtain ⟨hk,hk'⟩ := hk
    let i : Fin (pivotalDist ω 0 z) := ⟨k-1, by omega⟩
    have hgi := (g i).property
    rw [← Finset.mem_coe, hS] at hgi
    obtain ⟨e,he,he'⟩ := hgi
    have hge : (⟨_,hm e he⟩ : S) = g i := Subtype.ext he'
    refine ⟨e,he,?_⟩
    rw [heq e he, hge, g.symm_apply_apply]
    exact Nat.sub_add_cancel hk

variable {p : (openGraph ω).Walk 0 z}
namespace Ranking
private def Bracket (R : Ranking p N) (b : Finset Bond) (i a c : ℕ) : Prop :=
  Gap (b.image R.r) N a c ∧ ∀ f ∈ b, (idx p f < i ↔ R.r f ≤ a)

private theorem bracket (R : Ranking p N) (hb : (↑b : Set Bond) ⊆ piv ω z) (i : ℕ) : ∃ a c, Ranking.Bracket R b i a c := by
  let l := insert 0 ((b.filter (fun f => idx p f < i)).image R.r)
  let u := insert (N+1) ((b.filter (fun f => ¬ idx p f < i)).image R.r)
  have lt (a) (ha : a ∈ l) (c) (hc : c ∈ u) : a < c := by
    simp only [l,u,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at ha hc
    rcases ha with rfl|⟨e,⟨he,h₁⟩,rfl⟩ <;> rcases hc with rfl|⟨f,⟨hf,h₂⟩,rfl⟩
    · omega
    · exact (R.bij.mapsTo (hb hf)).1
    · exact Nat.lt_succ_of_le (R.bij.mapsTo (hb he)).2
    · exact (R.ord e (hb he) f (hb hf)).mpr (by omega)
  obtain ⟨a,ha,hmax⟩ := l.exists_max_image id ⟨0,by simp [l]⟩
  obtain ⟨c,hc,hmin⟩ := u.exists_min_image id ⟨N+1,by simp [u]⟩
  simp only [id_eq] at hmax hmin
  have hlt := lt a ha c hc
  have h₁ (e) (he : e ∈ b) (h : idx p e < i) : R.r e ≤ a :=
    hmax _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,rfl⟩))
  have h₂ (e) (he : e ∈ b) (h : ¬idx p e < i) : c ≤ R.r e :=
    hmin _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,rfl⟩))
  refine ⟨a,c,⟨?_,?_,hlt,?_⟩,fun f hf => ⟨h₁ f hf,fun h => by_contra fun hn =>
    hlt.not_ge ((h₂ f hf hn).trans h)⟩⟩
  · simp only [l,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at ha ⊢
    grind
  · simp only [u,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at hc ⊢
    grind
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_image] at hk
    rcases hk with rfl|rfl|⟨e,he,rfl⟩
    · exact Or.inl (Nat.zero_le _)
    · exact Or.inr (hmin _ (by simp [u]))
    · exact (lt_or_ge (idx p e) i).imp (h₁ e he) (fun h => h₂ e he (not_lt.mpr h))

private theorem start (R : Ranking p N) (hb : (↑b : Set Bond) ⊆ piv ω z) {a c : ℕ} (hg : Gap (b.image R.r) N a c) :
    ∃ i ≤ p.length, Ranking.Bracket R b i a c := by
  have ha := hg.1
  simp only [Finset.mem_insert,Finset.mem_image] at ha
  rcases ha with rfl|rfl|⟨e,he,rfl⟩
  · refine ⟨0,Nat.zero_le _,hg, fun f hf => ?_⟩
    have h := (R.bij.mapsTo (hb hf)).1
    omega
  · have hc := hg.2.1
    have hlt := hg.2.2.1
    simp only [Finset.mem_insert,Finset.mem_image] at hc
    rcases hc with rfl|rfl|⟨f,hf,rfl⟩ <;> try omega
    have := (R.bij.mapsTo (hb hf)).2
    omega
  · refine ⟨_, (ends p (hb he)).1, hg, fun f hf => ?_⟩
    have := R.ord e (hb he) f (hb hf)
    omega

private theorem length (R : Ranking p N) (hp : p.IsPath) (hb : (↑b : Set Bond) ⊆ piv ω z)
    {i a c : ℕ} (hi : i ≤ p.length) (hg : Ranking.Bracket R b i a c) :
    (inside ω z (cluster (cut ω b) (p.getVert i))).ncard = c-a-1 := by
  have eq (e) (he : e ∈ piv ω z) :
      e ∈ inside ω z (cluster (cut ω b) (p.getVert i)) ↔ R.r e ∈ Ioo a c := by
    rw [internal p hp hb hi he]
    constructor
    · intro h
      have step (f) (hf : f ∈ b) : (R.r f ≤ a → R.r f < R.r e) ∧
          (a < R.r f → R.r e < R.r f) := by
        rw [R.ord f (hb hf) e he, R.ord e he f (hb hf)]
        specialize h f hf
        have := hg.2 f hf
        split at h <;> omega
      obtain ⟨hl,hu,hlt,_⟩ := hg.1
      obtain ⟨h₁,h₂⟩ := R.bij.mapsTo he
      simp only [Finset.mem_insert,Finset.mem_image] at hl hu
      constructor
      · rcases hl with rfl|rfl|⟨f,hf,rfl⟩
        · exact h₁
        · rcases hu with rfl|rfl|⟨f,hf,rfl⟩ <;> try omega
          have := (R.bij.mapsTo (hb hf)).2
          omega
        · exact (step f hf).1 le_rfl
      · rcases hu with rfl|rfl|⟨f,hf,rfl⟩ <;> try omega
        exact (step f hf).2 hlt
    · rintro ⟨h₁,h₂⟩ f hf
      have := hg.1.2.2.2 (R.r f) (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf)))
      have := hg.2 f hf
      split
      · apply (R.ord f (hb hf) e he).mp; omega
      · apply (R.ord e he f (hb hf)).mp; omega
  rw [← Set.ncard_Ioo_nat]
  apply Set.BijOn.ncard_eq (f := R.r)
  refine ⟨fun e he => (eq e he.1).mp he, R.bij.injOn.mono (fun _ he => he.1), ?_⟩
  rintro k ⟨h₁,h₂⟩
  have hc := hg.1.2.1
  have hN : c ≤ N+1 := by
    simp only [Finset.mem_insert,Finset.mem_image] at hc
    rcases hc with rfl|rfl|⟨f,hf,rfl⟩ <;> try omega
    exact (R.bij.mapsTo (hb hf)).2.trans (Nat.le_succ _)
  obtain ⟨e, he, rfl⟩ := R.bij.surjOn (show k ∈ Icc 1 N from ⟨by omega,by omega⟩)
  exact ⟨_, (eq e he).mpr ⟨h₁,h₂⟩, rfl⟩

private theorem short_iff (R : Ranking p N) (hp : p.IsPath) (hb : (↑b : Set Bond) ⊆ piv ω z) :
    shortPiece m ω z b ↔ ∃ a c, Gap (b.image R.r) N a c ∧ c-a ≤ m+8 := by
  constructor
  · rintro ⟨x,hx,hsmall⟩
    obtain ⟨i,hi,he⟩ := represented p hb hx
    obtain ⟨a,c,hg⟩ := Ranking.bracket R hb i
    rw [he, Ranking.length R hp hb hi hg] at hsmall
    exact ⟨a,c,hg.1,by omega⟩
  · rintro ⟨a,c,hg,hgap⟩
    obtain ⟨i,hi,hbr⟩ := Ranking.start R hb hg
    refine ⟨p.getVert i, Auxiliary108.reachable_cluster.mp ⟨p.takeUntil _ (p.getVert_mem_support i)⟩, ?_⟩
    rw [Ranking.length R hp hb hi hbr]
    omega

private theorem count (R : Ranking p N) (hp : p.IsPath) (n m : ℕ) :
    {b ∈ cuts n ω z | shortPiece m ω z b}.ncard = (shortSets n m N).card := by
  have hiff (b : Finset Bond) (hb : (↑b : Set Bond) ⊆ piv ω z) :
      b.image R.r ∈ shortSets n m N ↔ b.card = n ∧ shortPiece m ω z b := by
    have hsub : b.image R.r ⊆ Finset.Icc 1 N := Finset.image_subset_iff.mpr fun _ he =>
      Finset.mem_Icc.mpr (R.bij.mapsTo (hb he))
    rw [shortSets, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.card_image_of_injOn (R.bij.injOn.mono hb), and_iff_right hsub, Ranking.short_iff R hp hb]
    unfold Gap
    exact and_congr_right fun _ => ⟨fun ⟨a,ha,c,hc,h,d,t⟩ => ⟨a,c,⟨ha,hc,h,t⟩,d⟩,
      fun ⟨a,c,⟨ha,hc,h,t⟩,d⟩ => ⟨a,ha,c,hc,h,d,t⟩⟩
  rw [← ncard_coe_finset]
  apply Set.BijOn.ncard_eq (f := fun b : Finset Bond => b.image R.r)
  refine ⟨fun b hb => (hiff b hb.1.2).mpr ⟨hb.1.1,hb.2⟩, ?_, ?_⟩
  · intro b hb c hc h
    exact Finset.coe_injective ((R.bij.injOn.image_eq_image_iff hb.1.2 hc.1.2).mp
      (by simpa only [Finset.coe_image] using congrArg (fun s : Finset ℕ => (s : Set ℕ)) h))
  · intro t ht
    have hs : (↑t : Set ℕ) ⊆ Icc 1 N := fun _ hk =>
      Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hk)
    let _ : Nonempty Bond := ⟨contact 0 1⟩
    let g := Function.invFunOn R.r (piv ω z)
    have hb : (↑(t.image g) : Set Bond) ⊆ piv ω z := by
      rw [Finset.coe_image]
      exact image_subset_iff.mpr (R.bij.surjOn.mapsTo_invFunOn.mono_left hs)
    have he : (t.image g).image R.r = t := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_image]
      exact R.bij.surjOn.image_invFunOn_image_of_subset hs
    have h := (hiff _ hb).mp (he.symm ▸ (show t ∈ shortSets n m N from ht))
    exact ⟨_,⟨⟨h.1,hb⟩,h.2⟩,he⟩
end Ranking

private abbrev stretch (m : ℕ) (D : ℝ) (ω : Config) (z : Site) :=
  ∃ p : (openGraph ω).Walk 0 z, p.IsPath ∧
    ∃ e₁ e₂ : Bond, e₁ ∈ piv ω z ∧ e₂ ∈ piv ω z ∧
      idx p e₁ < idx p e₂ ∧
      m ≤ ({e ∈ piv ω z | idx p e₁ ≤ idx p e ∧ idx p e ≤ idx p e₂} : Set Bond).ncard ∧
      ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
        ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
          ℝ≥0∞) ≤ ENNReal.ofReal D

private theorem middle_subset (hp : p.IsPath) (hb : (↑b : Set Bond) ⊆ piv ω z)
    {i : ℕ} (hi : i ≤ p.length) {e f : Bond}
    (he : e ∈ inside ω z (cluster (cut ω b) (p.getVert i)))
    (hf : f ∈ inside ω z (cluster (cut ω b) (p.getVert i)))
    (hlt : idx p e < idx p f) :
    cluster (Function.update (Function.update ω e false) f false) (p.getVert (idx p e+1)) ⊆
      cluster (cut ω b) (p.getVert i) := by
  let w := p.getVert (idx p e+1)
  have hw : w ∈ cluster (cut ω b) (p.getVert i) := he.2 _ (by
    rw [(ends p he.1).2]; exact Sym2.mem_mk_right _ _)
  rw [← cluster_eq_of_mem hw]
  have hs : (↑({e,f} : Finset Bond) : Set Bond) ⊆ piv ω z := by
    simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
    exact ⟨he.1,hf.1⟩
  rw [show Function.update (Function.update ω e false) f false = cut ω {e,f} by
    funext g; by_cases h : g = e <;> by_cases h' : g = f <;>
      simp [cut,setBonds,Function.update_apply,h,h']]
  apply Auxiliary108.cluster_sub_of_adj
  intro a c ha hc hac
  obtain ⟨hne,ho⟩ := hac
  let g : Bond := ⟨s(a,c),Sym2.mk_isDiag_iff.not.mpr hne⟩
  refine ⟨hne, ?_⟩
  have hg : g ∉ b := by
    intro hg
    have hm : p.getVert (idx p g) ∈ cluster (cut ω {e,f}) w := by
      have ht : p.getVert (idx p g) ∈ g.val := by
        rw [(ends p (hb hg)).2]; exact Sym2.mem_mk_left _ _
      exact (Sym2.mem_iff.mp ht).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc)
    have h := (same p hp hs (ends p he.1).1 (ends p (hb hg)).1.le).mp hm
    have he' := h e (by simp)
    have hf' := h f (by simp)
    have h₁ := (internal p hp hb hi he.1).mp he g hg
    have h₂ := (internal p hp hb hi hf.1).mp hf g hg
    split at h₁ <;> split at h₂ <;> omega
  exact (ite_eq_right hg).trans (Bool.le_iff_imp.mp (Auxiliary108.setBonds_false_le {e,f} ω g) ho)

private theorem long_piece {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β) {t : ℝ}
    (hz : z ∈ cluster ω 0) (hfin : (cluster ω 0).Finite) (hb : b ∈ cuts n ω z)
    (h : ¬shortPiece m ω z b) (hs : ∃ x ∈ cluster ω 0, normalizedVolume L β (cluster (cut ω b) x) < t) :
    2 ≤ t * zetaReal L β ∧ ∀ k ≤ m+8, stretch k (t * zetaReal L β) ω z := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨p,hp⟩ := (Auxiliary108.reachable_cluster.mpr hz).exists_isPath
  obtain ⟨i,hi,hEq⟩ := represented p hb.2 hx
  let S := cluster (cut ω b) x
  let E := inside ω z S
  have hlen : m+8 ≤ E.ncard := le_of_not_gt (fun h' => h ⟨x,hx,h'⟩)
  have hE : E.Finite := (pivotalBonds_finite hz).subset fun _ he => he.1
  have hne : hE.toFinset.Nonempty := Finset.card_pos.mp (by
    rw [← Set.ncard_eq_toFinset_card _ hE]; omega)
  obtain ⟨e,he,hmin⟩ := hE.toFinset.exists_min_image (idx p) hne
  obtain ⟨f,hf,hmax⟩ := hE.toFinset.exists_max_image (idx p) hne
  simp only [Set.Finite.mem_toFinset] at he hf hmin hmax
  have hlt : idx p e < idx p f := by
    by_contra! hle
    have hsub : E ⊆ {e} := by
      intro g hg
      have := hmin g hg
      have := hmax g hg
      exact Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p hg.1)).mp
        (show idx p g = idx p e by omega))
    have := Set.ncard_le_ncard hsub
    simp at this
    omega
  have hsf : S.Finite := by
    rw [← cluster_eq_of_mem hx] at hfin
    exact hfin.subset (cluster_mono (Auxiliary108.setBonds_false_le _ _) _)
  have hsize : (S.encard : ℝ≥0∞).toReal < t * zetaReal L β := (div_lt_iff₀ hζ).mp hx'
  have hvol : (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal (t * zetaReal L β) := by
    simpa only [ENNReal.ofReal_toReal (show (S.encard : ℝ≥0∞) ≠ ⊤ by
      rw [← hsf.cast_ncard_eq, ENat.toENNReal_coe]; exact ENNReal.natCast_ne_top _)] using
      ENNReal.ofReal_le_ofReal hsize.le
  constructor
  · have hpair : {p.getVert (idx p e), p.getVert (idx p e+1)} ⊆ S := by
      intro u hu
      apply he.2
      rwa [(ends p he.1).2, Sym2.mem_iff]
    have hcard := Set.ncard_le_ncard hpair hsf
    rw [Set.ncard_pair (p.adj_getVert_succ (ends p he.1).1).ne] at hcard
    rw [← hsf.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast] at hsize
    exact le_trans (by exact_mod_cast hcard : (2:ℝ) ≤ S.ncard) hsize.le
  intro k hk
  refine ⟨p,hp,e,f,he.1,hf.1,hlt, (hk.trans hlen).trans (Set.ncard_le_ncard
    (fun g hg => ⟨hg.1,hmin g hg,hmax g hg⟩) ((pivotalBonds_finite hz).subset
      fun _ h' => h'.1)), p.getVert (idx p e+1), ?_, ?_, ?_⟩
  · rw [(ends p he.1).2]; exact Sym2.mem_mk_right _ _
  · exact fun hh => he.1.2.2 (hh.trans (Auxiliary108.cut_endpoints p hp (Auxiliary21.mem_edges p he.1)).2)
  · refine le_trans ?_ hvol
    have hm := middle_subset hp hb.2 hi (hEq ▸ he : e ∈ inside ω z
      (cluster (cut ω b) (p.getVert i))) (hEq ▸ hf) hlt
    rw [← hEq] at hm
    exact ENat.toENNReal_mono (Set.encard_le_encard hm)

variable {L : ℕ} {β : ℝ≥0}
private abbrev scale (L : ℕ) (β : ℝ≥0) := flowG L β * chiReal L β / coeff L β
private abbrev total (L : ℕ) (β : ℝ≥0) (F : Config → Site → ℝ≥0∞) :=
  ∫⁻ ω, ∑' z : cluster ω 0, F ω z ∂percolationMeasure L β
private abbrev avg (L : ℕ) (β : ℝ≥0) (F : Config → Site → ℝ≥0∞) :=
  total L β F / susceptibility L β
private abbrev Y (L : ℕ) (β : ℝ≥0) (ω : Config) := normalizedVolume L β (cluster ω 0)
private abbrev bonus (j : Pos n) (y : ℝ) : ℝ := j.elim 1 (fun _ => y)
private abbrev small (L : ℕ) (β : ℝ≥0) (t : ℝ) (q : Fin (n+1) → Set Site) : ℝ≥0∞ :=
  if ∃ i, normalizedVolume L β (q i) < t then 1 else 0
private abbrev tested (L : ℕ) (β : ℝ≥0) (t : ℝ) (j : Pos n) :=
  exposureSum L β (path n) ⟨0, Nat.zero_lt_succ n⟩
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) (marks j) (fun _ A _ _ => small L β t (fun i => A i))

private def closedWeight (L : ℕ) (β : ℝ≥0) (t : ℝ) (j : Pos n) (p : Labels n) (ω : Config) :=
  weight j p ω * small L β t (piece p ω)
private def openedWeight (L : ℕ) (β : ℝ≥0) (t : ℝ) (j : Pos n) (p : Labels n) :=
  closedWeight L β t j p ∘ setBonds (contacts p.1 p.2) false

private theorem measWeight (t : ℝ) (j : Pos n) (p : Labels n) :
    Measurable (closedWeight L β t j p) := by
  refine (measurable_weight j p).mul (Measurable.ite ?_ measurable_const measurable_const)
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt
    ((Auxiliary2965.measurable_size (chainRoot 0 p.2 i)).ennreal_toReal.div_const _) measurable_const

private theorem tested_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (t : ℝ) (j : Pos n) :
    tested L β t j = ∫⁻ ω, paths L n (closedWeight L β t j) ω ∂percolationMeasure L β := by
  have hp := measurePreserving_eval (fun _ : Pos n => percolationMeasure L β) none
  rw [← hp.lintegral_comp (measurable_paths L (measWeight t j))]
  apply lintegral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hβ)] with η hη
  let ω := η none
  calc
    _ = ∑' A : Tuple n, ∑' p : Labels n, ∑' v : Site,
        (if valid ω A ∧ fits A p ∧ v ∈ A (Fin.last n) then rate L p * extra j A else 0) *
          small L β t (piece p ω) := by
      refine tsum_congr fun (A : Tuple n) => ?_
      let w := small L β t (n := n) (fun i => A i)
      by_cases ha : valid ω A
      · refine (ite_eq_left ha).trans ?_
        change labelledWeight L (ContactGraph.path n false) (marks j)
          (fun _ B _ _ => small L β t (fun i => B i)) (fun _ => ω) A / ((A 0).card : ℝ≥0∞) = _
        have he : labelledWeight L (ContactGraph.path n false) (marks j) (fun _ B _ _ => small L β t (fun i => B i))
            (fun _ => ω) A = labelledWeight L (ContactGraph.path n false) (marks j) (fun _ _ _ _ => 1)
              (fun _ => ω) A * w := by
          simp only [labelledWeight, ← ENNReal.tsum_mul_right, mul_one, w]
        rw [he, ENNReal.mul_div_right_comm, labelled L ω j A ha, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun p => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun v => ?_
        by_cases h : fits A p ∧ v ∈ A (Fin.last n)
        · have heq : (fun i => (A i : Set Site)) = piece p ω :=
            funext ((tuple_iff _ _ _ _).mp ⟨ha,h⟩).2
          simp only [w, heq, ha, true_and]
        simp [ha,h]
      · refine (ite_eq_right ha).trans ?_
        simp [ha]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun p => ?_
      rw [tsum_comm]
      refine tsum_congr fun v => ?_
      rw [ENNReal.tsum_mul_right, collapse ω hη L j p v]
      change rate L p * (closed p v).indicator (weight j p) ω * small L β t (piece p ω) =
        rate L p * (closed p v).indicator (closedWeight L β t j p) ω
      by_cases h : ω ∈ closed p v <;> simp [h,closedWeight]

private theorem switch_test (hs : Switch L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (t : ℝ) (j : Pos n) :
    tested L β t j = ENNReal.ofReal (coeff L β ^ n) * ∫⁻ ω,
      ∑' p : Labels n, ∑' v : Site, (opened p v).indicator (openedWeight L β t j p) ω
        ∂percolationMeasure L β := by
  have hc (p : Labels n) (v : Site) :
      Measurable (fun ω => rate L p * (closed p v).indicator (closedWeight L β t j p) ω) :=
    measurable_const.mul ((measWeight _ _ _).indicator (measurable_closed p v))
  have hw (p : Labels n) : Measurable (openedWeight L β t j p) :=
    (measWeight _ _ _).comp (Auxiliary108.measurable_setBonds _ _)
  have ho (p : Labels n) (v : Site) : Measurable ((opened p v).indicator (openedWeight L β t j p)) :=
    (hw p).indicator (measurable_openChainEvent _ _ _ _ _)
  rw [tested_eq hβ]
  unfold paths
  rw [lintegral_tsum (fun p => (Measurable.tsum (hc p)).aemeasurable),
    lintegral_tsum (fun p => (Measurable.tsum (ho p)).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [lintegral_tsum (fun v => (hc p v).aemeasurable),
    lintegral_tsum (fun v => (ho p v).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => Eq.trans ?_ (switch_one hs p v _ (hw p))
  refine lintegral_congr fun ω => congrArg (rate L p * ·) ?_
  by_cases h : ω ∈ closed p v
  · have he : cut (joinPieces p ω) (contacts p.1 p.2) = ω := by
      funext e
      by_cases he : e ∈ contacts p.1 p.2
      · exact (ite_eq_left he).trans ((closedChain_iff.mp h).1 e he).symm
      · simp [cut,joinPieces,setBonds,he]
    rw [indicator_of_mem h, indicator_of_mem h]
    exact congrArg (closedWeight L β t j p) he.symm
  simp [h]

private theorem opened_mem {p : Labels n} (h : ω ∈ opened p z) :
    z ∈ cluster ω 0 ∧ contacts p.1 p.2 ∈ cuts n ω z := by
  have h' := openChain_pivotal h
  simp only [empty_off,empty_close] at h'
  exact ⟨h'.1,h'.2.2,h'.2.1⟩

private theorem count_le (hz : z ∈ cluster ω 0) (P : Labels n → Prop)
    (hP : ∀ p, P p → ω ∈ opened p z)
    (hshort : ∀ p, P p → shortPiece m ω z (contacts p.1 p.2)) :
    (∑' p, if P p then (1 : ℝ≥0∞) else 0) ≤
      ((shortSets n m (pivotalDist ω 0 z)).card : ℝ≥0∞) := by
  obtain ⟨p,hp⟩ := (Auxiliary108.reachable_cluster.mpr hz).exists_isPath
  obtain ⟨R⟩ := ranking hz p
  let T := {b ∈ cuts n ω z | shortPiece m ω z b}
  have ht : T.Finite := by
    apply (((pivotalBonds_finite hz).toFinset.powerset).finite_toSet).subset
    exact fun b hb => Finset.mem_powerset.mpr (fun _ he =>
      (Set.Finite.mem_toFinset (pivotalBonds_finite hz)).mpr (hb.1.2 he))
  let S := {q | P q}
  let f (q : Labels n) := contacts q.1 q.2
  have hi : InjOn f S := by
    intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := openChain_unique he (hP a ha) (hP b hb)
    exact Prod.ext h₁ h₂
  have hsub : MapsTo f S T := fun a ha => ⟨(opened_mem (hP a ha)).2,hshort a ha⟩
  have hf := ht.of_injOn hsub hi
  change (∑' q, S.indicator (fun _ => (1 : ℝ≥0∞)) q) ≤ _
  rw [← tsum_subtype S, ENNReal.tsum_set_one, ← hf.cast_ncard_eq, ENat.toENNReal_coe, ← Ranking.count R hp]
  exact_mod_cast Set.ncard_le_ncard_of_injOn f (fun _ h => hsub h) hi ht

private abbrev bad (m : ℕ) (D : ℝ) (ω : Config) (z : Site) :=
  2 ≤ D ∧ stretch (m+8) D ω z
private abbrev num (n m : ℕ) (D : ℝ) (ω : Config) (z : Site) :=
  if bad m D ω z then (pivotalDist ω 0 z).choose n
  else (shortSets n m (pivotalDist ω 0 z)).card

private theorem open_sum (hζ : 0 < zetaReal L β) (t : ℝ) (j : Pos n) (m : ℕ)
    (hfin : (cluster ω 0).Finite) (hz : z ∈ cluster ω 0) :
    (∑' p : Labels n, (opened p z).indicator (openedWeight L β t j p) ω) ≤
      num n m (t * zetaReal L β) ω z * ENNReal.ofReal (bonus j (Y L β ω) * bonus j (zetaReal L β)) := by
  let B (p : Labels n) := contacts p.1 p.2
  let P (p : Labels n) := ω ∈ opened p z ∧
    ∃ x ∈ cluster ω 0, normalizedVolume L β (cluster (cut ω (B p)) x) < t
  have hc : (∑' p, if P p then (1 : ℝ≥0∞) else 0) ≤ num n m (t * zetaReal L β) ω z := by
    unfold num
    split
    · have he := chain_count ∅ 0 z n ω (fun _ p _ _ he => Auxiliary21.mem_edges p he)
      simp only [empty_off,empty_close,hz,ite_true] at he
      rw [← he]
      refine tsum_le_tsum fun p => ?_
      split
      · rename_i h; rw [ite_eq_left h.1]
      · exact zero_le
    · rename_i hn
      have hcl := count_le hz P (fun _ h => h.1) fun _ h => by_contra fun h' =>
        let q := long_piece hζ hz hfin (opened_mem h.1).2 h' h.2
        hn ⟨q.1,q.2 _ le_rfl⟩
      exact (le_of_eq (tsum_congr fun p => by congr)).trans hcl
  refine le_trans ?_ (mul_le_mul_left hc _)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun p => ?_
  by_cases h : ω ∈ opened p z
  · rw [indicator_of_mem h]
    have hω : joinPieces p (cut ω (B p)) = ω := by
      funext e
      by_cases he : e ∈ B p
      · exact (ite_eq_left he).trans (h.1 e he).symm
      · simp only [B] at he
        simp [joinPieces,cut,setBonds,B,he]
    have hsub (i) : piece p (cut ω (B p)) i ⊆ cluster ω 0 := by
      have hpart := Auxiliary159.partition p z _ h.2
      rw [show joinPieces p (setBonds (contacts p.1 p.2) false ω) = ω from hω] at hpart
      rw [hpart]
      exact Set.subset_iUnion _ i
    change weight j p (cut ω (B p)) * small L β t _ ≤ _
    unfold small
    split
    · rename_i hs
      obtain ⟨i,hi⟩ := hs
      rw [ite_eq_left (show P p from ⟨h,_,hsub i (mem_cluster_self _ _),hi⟩), one_mul, mul_one]
      cases j with
      | none => simp [bonus,weight]
      | some i =>
        change ((piece p (cut ω (B p)) i).encard : ℝ≥0∞) ≤ ENNReal.ofReal
          (normalizedVolume L β (cluster ω 0) * zetaReal L β)
        rw [normalizedVolume,div_mul_cancel₀ _ hζ.ne',ENNReal.ofReal_toReal (by
          rw [← hfin.cast_ncard_eq,ENat.toENNReal_coe]; exact ENNReal.natCast_ne_top _)]
        exact ENat.toENNReal_mono (Set.encard_le_encard (hsub i))
    · simp
  simp [h]

private theorem chi_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

private theorem tested_bound (hs : Switch L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < coeff L β) (hG : 0 < flowG L β) (t : ℝ) (j : Pos n) (m : ℕ) :
    ENNReal.ofReal (exposureG L β (path n) ⟨0,Nat.zero_lt_succ n⟩ (marks j)
      (fun _ A _ _ => small L β t (fun i => A i))) ≤
    avg L β (fun ω z => ENNReal.ofReal ((num n m (t*zetaReal L β) ω z : ℝ) /
      scale L β ^ n * bonus j (Y L β ω))) := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let D := bonus j (zetaReal L β)
  have hd : 0 < D := by cases j <;> simp [D,hζ]
  let u := scale L β
  have hu : 0 < u := div_pos (mul_pos hG hχ) ha
  let F (ω : Config) (z : Site) := ENNReal.ofReal
    ((num n m (t*zetaReal L β) ω z : ℝ) / u ^ n * bonus j (Y L β ω))
  have hr : tested L β t j ≤ total L β F * ENNReal.ofReal ((flowG L β * chiReal L β)^n * D) := by
    rw [switch_test hs hβ, show (flowG L β * chiReal L β)^n * D =
      u^n * D * coeff L β ^ n by
        dsimp [u,scale]; rw [div_pow]; field_simp, ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, mul_comm (ENNReal.ofReal (coeff L β ^ n))]
    apply mul_le_mul_left
    rw [total, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    rw [tsum_comm, tsum_subtype (cluster ω 0) (F ω), ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ cluster ω 0
    · rw [indicator_of_mem hz]
      refine (open_sum hζ t j m (hω 0) hz).trans (le_of_eq ?_)
      unfold F
      rw [← ENNReal.ofReal_mul' (by positivity), show
        ((num n m (t*zetaReal L β) ω z : ℝ) / u ^ n * bonus j (Y L β ω)) * (u^n * D) =
          (num n m (t*zetaReal L β) ω z : ℝ) * (bonus j (Y L β ω) * D) by field_simp,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · have hnone (p : Labels n) : ω ∉ opened p z := fun h => hz (opened_mem h).1
      simp [hnone]
  have hun : exposureUnit L β (path n) (marks j) =
      chiReal L β * ((flowG L β * chiReal L β)^n * D) := by
    unfold exposureUnit
    cases j with
    | none =>
      erw [sum_markVector [0, Fin.last n]]
      simp [D,path,ContactGraph.path,cycleUnitT]
    | some i =>
      erw [sum_markVector [0, Fin.last n,i]]
      simp [D,path,ContactGraph.path,cycleUnitT,mul_assoc]
  change ENNReal.ofReal ((tested L β t j).toReal / exposureUnit L β (path n) (marks j)) ≤ _
  rw [hun, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hχ.le, chi_eq hβ]
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_toReal_le.trans hr) _).trans
    (le_of_eq (ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top))

private theorem base (hs : Switch L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < coeff L β) (hG : 0 < flowG L β) (n : ℕ) :
    raw L β (n := n) none < ⊤ ∧ (∀ i : Fin (n+1), raw L β (some i) < ⊤) ∧
    ENNReal.ofReal (exposureG L β (path n) ⟨0,Nat.zero_lt_succ n⟩ (marks none)
      (fun _ _ _ _ => 1)) = (∫⁻ ω, counts n ω ∂percolationMeasure L β) /
        (susceptibility L β * ENNReal.ofReal (scale L β ^ n)) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hu : 0 < scale L β := div_pos (mul_pos hG hχ) ha
  obtain ⟨h₁,h₂⟩ := finite_counts hβ n
  refine ⟨?_, ?_, ?_⟩
  · rw [raw_eq hβ, show weight (n := n) none = fun p => (fun _ => 1) ∘ joinPieces p from rfl,
      switch_paths hs n _ measurable_const]
    simp only [one_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁
  · intro i
    apply lt_of_le_of_lt (Finset.single_le_sum (f := fun j => raw L β (some j))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [raw_sum hβ, switch_paths hs n vol measurable_encard_cluster]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂
  · rw [mass_base hs hβ ha, ← chi_eq hβ, ← ENNReal.ofReal_mul hχ.le,
      ← ENNReal.ofReal_toReal h₁.ne, ← ENNReal.ofReal_div_of_pos (by positivity)]
    unfold scale
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg,inv_pow,div_mul_eq_div_div_swap]
    ring

end
end Auxiliary1026
end Z6
