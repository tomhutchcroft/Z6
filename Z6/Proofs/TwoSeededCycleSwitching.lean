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
public import Z6.Defs.EntryStanding
public import Z6.Proofs.TwoSeededCycleSwitchingAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Bridge.Law

/-!
# Switching a cycle with two volume labels

The two retained contacts separate the ordered pieces into two chains. We keep the two endpoint
pairs ordered, including when the two retained contacts coincide.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1017
open TreeWitnesses Auxiliary107
noncomputable section

variable {r n d L : ℕ} {β : ℝ≥0} {ω : Config} {g : Test}

-- Forget membership proofs to compare the two countable resolutions on a common type.
structure Raw (r : ℕ) where
  Q : Fin r → Set Site
  v : Site
  w : Site
  u : Fin r → Site
  z : Fin r → Site

variable [NeZero r]

def ok (ω : Config) (a i : Fin r) (R : Raw r) :=
  (∀ j, R.Q j ∈ clusters ω) ∧ Function.Injective R.Q ∧ R.v ∈ R.Q a ∧ R.w ∈ R.Q i ∧
    (∀ j, R.u j ∈ R.Q j) ∧ ∀ j, R.z j ∈ R.Q (finRotate r j)

def leftSet (k : Fin r) (R : Raw r) := ⋃ j : {j : Fin r // j ≤ k}, R.Q j.val
def rightSet (k : Fin r) (R : Raw r) := ⋃ j : {j : Fin r // k < j}, R.Q j.val

def opened (ω : Config) (k : Fin r) (R : Raw r) (e : Bond) :=
  if ∃ j, j ≠ k ∧ j ≠ Fin.rev 0 ∧ e.val = s(R.u j, R.z j) then true else ω e

def valRaw (L : ℕ) (g : Test) (ω : Config) (k : Fin r) (R : Raw r) : ℝ≥0∞ :=
  if 0 ∈ leftSet k R then
    (∏ j, ENNReal.ofReal (interaction L (R.z j - R.u j))) *
      g (opened ω k R) (leftSet k R) (rightSet k R) R.v R.w
        (fun j => if j = 0 then R.u k else R.z (Fin.rev 0))
        (fun j => if j = 0 then R.z k else R.u (Fin.rev 0)) / ((leftSet k R).encard : ℝ≥0∞)
  else 0

def term (L : ℕ) (g : Test) (ω : Config) (k a i : Fin r) (R : Raw r) :=
  if ok ω a i R then valRaw L g ω k R else 0

abbrev Family (ω : Config) (r : ℕ) := {q : Fin r → Set Site //
    (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}
abbrev Cycle (ω : Config) (a i : Fin r) := Σ q : Family ω r,
  (q.val a) × (q.val i) × ((j : Fin r) → q.val j) × ((j : Fin r) → q.val (finRotate r j))

def raw {a i : Fin r} (c : Cycle ω a i) : Raw r :=
  ⟨c.1.val,c.2.1,c.2.2.1,fun j => c.2.2.2.1 j,fun j => c.2.2.2.2 j⟩

omit [NeZero r] in
theorem raw_inj (a i : Fin r) : Function.Injective (raw (ω := ω) (a := a) (i := i)) := by
  rintro ⟨q,v,w,u,z⟩ ⟨q',v',w',u',z'⟩ he
  simp only [raw,Raw.mk.injEq] at he
  obtain ⟨hq,hv,hw,hu,hz⟩ := he
  have : q = q' := Subtype.ext hq
  subst q'
  have : v = v' := Subtype.ext hv
  have : w = w' := Subtype.ext hw
  have : u = u' := funext fun j => Subtype.ext (congrFun hu j)
  have : z = z' := funext fun j => Subtype.ext (congrFun hz j)
  congr

theorem flatten (k a i : Fin r) :
    (∑' R, term L g ω k a i R) = ∑' c : Cycle ω a i, valRaw L g ω k (raw c) := by
  have hsub : Function.support (term L g ω k a i) ⊆ Set.range (raw (ω := ω) (a := a) (i := i)) := by
    intro R h
    have ho : ok ω a i R := by
      by_contra hn
      exact h (ite_eq_right hn)
    obtain ⟨hq,hin,hv,hw,hu,hz⟩ := ho
    exact ⟨⟨⟨_,hq,hin⟩,⟨_,hv⟩,⟨_,hw⟩,fun j => ⟨_,hu j⟩,fun j => ⟨_,hz j⟩⟩,rfl⟩
  rw [← (raw_inj a i).tsum_eq hsub]
  exact tsum_congr fun c => ite_eq_left (show ok ω a i (raw c) from
    ⟨c.1.property.1,c.1.property.2,c.2.1.property,c.2.2.1.property,
      fun j => (c.2.2.2.1 j).property,fun j => (c.2.2.2.2 j).property⟩)

omit [NeZero r] in
section
variable (h : n + 1 + (d + 1) = r)

def idx : Fin (n+1) ⊕ Fin (d+1) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr h)
abbrev fstI (j : Fin (n+1)) := idx h (.inl j)
abbrev sndI (j : Fin (d+1)) := idx h (.inr j)

def combine {α : Type} (x : Fin (n+1) → α) (y : Fin (d+1) → α) (j : Fin r) : α :=
  Sum.elim x y ((idx h).symm j)

@[simp] theorem combL {α : Type} (x : Fin (n+1) → α) (y : Fin (d+1) → α) (j) :
    combine h x y (fstI h j) = x j := by simp [combine,fstI]
@[simp] theorem combR {α : Type} (x : Fin (n+1) → α) (y : Fin (d+1) → α) (j) :
    combine h x y (sndI h j) = y j := by simp [combine,sndI]

theorem casesI (j : Fin r) : (∃ i, j = fstI h i) ∨ (∃ i, j = sndI h i) := by
  obtain ⟨i,rfl⟩ := (idx h).surjective j
  cases i with
  | inl i => exact .inl ⟨i,rfl⟩
  | inr i => exact .inr ⟨i,rfl⟩

@[simp] theorem valL (j) : (fstI h j).val = j.val := by simp [fstI,idx]
@[simp] theorem valR (j) : (sndI h j).val = n + 1 + j.val := by simp [sndI,idx]

end

variable (h : n + 1 + (d + 1) = r)

theorem lastR : sndI h (Fin.last d) = Fin.rev 0 := by
  apply Fin.ext
  rw [valR,Fin.val_last,Fin.val_rev_zero,Nat.pred_eq_sub_one]; omega

theorem rot_val (j : Fin r) : (finRotate r j).val = (j.val + 1) % r := by
  cases r with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [coe_finRotate]
    split_ifs with hj
    · simp [hj]
    · rw [Nat.mod_eq_of_lt (by have := Fin.val_lt_last hj; omega)]

@[simp] theorem rotL (j : Fin n) : finRotate r (fstI h j.castSucc) = fstI h j.succ := by
  apply Fin.ext
  simp only [rot_val,valL,Fin.val_castSucc,Fin.val_succ,Nat.mod_eq_of_lt (show j.val+1 < r by omega)]

@[simp] theorem rotR (j : Fin d) : finRotate r (sndI h j.castSucc) = sndI h j.succ := by
  apply Fin.ext
  simp only [rot_val,valR,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

@[simp] theorem rotK : finRotate r (fstI h (Fin.last n)) = sndI h 0 := by
  apply Fin.ext
  simp only [rot_val,valL,valR,Fin.val_last,Fin.val_zero]
  rw [Nat.mod_eq_of_lt (by omega),Nat.add_zero]

@[simp] theorem rotLast : finRotate r (sndI h (Fin.last d)) = fstI h 0 := by
  apply Fin.ext
  simp only [rot_val,valL,valR,Fin.val_last,Fin.val_zero]
  rw [show n+1+d+1 = r by omega, Nat.mod_self]

omit [NeZero r] in
section

-- The last position of each arc carries a retained contact. The second
-- retained contact is traversed from H back to A.
def unpack (D : Data n d) : Raw r :=
  let (⟨v,w,x,y⟩,p,q) := D
  ⟨combine h (fun j => p.1 j) (fun j => q.1 j), v, w,
    combine h (Fin.snoc p.2.1 (x 0)) (Fin.snoc q.2.1 (y 1)),
    combine h (Fin.snoc p.2.2 (y 0)) (Fin.snoc q.2.2 (x 1))⟩

theorem unpack_inj : Function.Injective (unpack h) := by
  rintro ⟨⟨v,w,x,y⟩,⟨p,u,z⟩,⟨q,U,Z⟩⟩ ⟨⟨v',w',x',y'⟩,⟨p',u',z'⟩,⟨q',U',Z'⟩⟩ he
  simp only [unpack,Raw.mk.injEq] at he
  obtain ⟨hQ,rfl,rfl,hu,hz⟩ := he
  have hp : p = p' := funext fun j => Finset.coe_injective (by
    simpa using congrFun hQ (fstI h j))
  have hq : q = q' := funext fun j => Finset.coe_injective (by
    simpa using congrFun hQ (sndI h j))
  have hu' : u = u' := funext fun j => by simpa using congrFun hu (fstI h j.castSucc)
  have hz' : z = z' := funext fun j => by simpa using congrFun hz (fstI h j.castSucc)
  have hU : U = U' := funext fun j => by simpa using congrFun hu (sndI h j.castSucc)
  have hZ : Z = Z' := funext fun j => by simpa using congrFun hz (sndI h j.castSucc)
  have hx : x = x' := by
    funext j
    fin_cases j
    · simpa using congrFun hu (fstI h (Fin.last n))
    · simpa using congrFun hz (sndI h (Fin.last d))
  have hy : y = y' := by
    funext j
    fin_cases j
    · simpa using congrFun hz (fstI h (Fin.last n))
    · simpa using congrFun hu (sndI h (Fin.last d))
  rw [hp,hq,hu',hz',hU,hZ,hx,hy]

theorem unpack_range (R : Raw r) (hf : ∀ j, (R.Q j).Finite) : R ∈ Set.range (unpack h) := by
  let F := fun j => (hf j).toFinset
  let x : Pair := fun j => if j = 0 then R.u (fstI h (Fin.last n)) else R.z (sndI h (Fin.last d))
  let y : Pair := fun j => if j = 0 then R.z (fstI h (Fin.last n)) else R.u (sndI h (Fin.last d))
  refine ⟨((R.v,R.w,x,y),
      (fun j => F (fstI h j),fun j => R.u (fstI h j.castSucc),fun j => R.z (fstI h j.castSucc)),
      (fun j => F (sndI h j),fun j => R.u (sndI h j.castSucc),fun j => R.z (sndI h j.castSucc))), ?_⟩
  conv => rhs; change Raw.mk R.Q R.v R.w R.u R.z
  simp only [unpack, Raw.mk.injEq]
  refine ⟨?_,trivial,trivial,?_,?_⟩
  · funext i
    rcases casesI h i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [F]
  all_goals
    funext i
    rcases casesI h i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> cases j using Fin.lastCases <;> simp [x,y]

variable (s : Lab) (p : Arc n) (q : Arc d)

theorem wholeL : leftSet (fstI h (Fin.last n)) (unpack h (s,p,q)) = whole p := by
  ext z
  rw [leftSet,Set.mem_iUnion,whole_iff]
  constructor
  · rintro ⟨⟨i,hi⟩,hz⟩
    change i ≤ _ at hi
    rcases casesI h i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨j, by simpa [unpack] using hz⟩
    · simp only [Fin.le_def,valR,valL,Fin.val_last] at hi; omega
  · rintro ⟨j,hj⟩
    exact ⟨⟨fstI h j,by simp [Fin.le_def]; omega⟩,by simpa [unpack] using hj⟩

theorem wholeR : rightSet (fstI h (Fin.last n)) (unpack h (s,p,q)) = whole q := by
  ext z
  rw [rightSet,Set.mem_iUnion,whole_iff]
  constructor
  · rintro ⟨⟨i,hi⟩,hz⟩
    change _ < i at hi
    rcases casesI h i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp only [Fin.lt_def,valL,Fin.val_last] at hi; omega
    · exact ⟨j, by simpa [unpack] using hz⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨sndI h j,by simp [Fin.lt_def]; omega⟩,by simpa [unpack] using hj⟩
end

variable {s : Lab} {p : Arc n} {q : Arc d} {l : Fin (n+1)} {t : Fin (d+1)}

omit [NeZero r] in
theorem ok_valid (ho : ok ω (fstI h l) (sndI h t) (unpack h (s,p,q))) (h0 : 0 ∈ whole p) :
    valid ω l t s p q := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨hc,hi,hv,hw,hu,hz⟩ := ho
  have cp (j) : (p.1 j : Set Site) ∈ clusters ω := by simpa [unpack] using hc (fstI h j)
  have cq (j) : (q.1 j : Set Site) ∈ clusters ω := by simpa [unpack] using hc (sndI h j)
  refine ⟨h0,?_,by simpa [unpack] using hv,by simpa [unpack] using hw,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · refine Set.disjoint_left.mpr fun z hzp hzq => ?_
    obtain ⟨i,hzi⟩ := whole_iff.mp hzp
    obtain ⟨j,hzj⟩ := whole_iff.mp hzq
    refine Set.disjoint_left.mp (disj (cp i) (cq j) ?_) hzi hzj
    intro he
    have he' : fstI h i = sndI h j := hi (by simp [unpack, he])
    exact Sum.inl_ne_inr ((idx h).injective he')
  · intro j
    apply cl_at (cp j)
    cases j using Fin.cases with
    | zero => simpa [unpack,-finRotate_apply] using hz (sndI h (Fin.last d))
    | succ i => simpa [unpack,-finRotate_apply] using hz (fstI h i.castSucc)
  · intro i j he
    have he' : fstI h i = fstI h j := hi (by simp [unpack, he])
    exact Sum.inl.inj ((idx h).injective he')
  · intro j; simpa [unpack] using hu (fstI h j.castSucc)
  · simpa [unpack] using hu (fstI h (Fin.last n))
  · intro j
    apply cl_at (cq j)
    cases j using Fin.cases with
    | zero => simpa [unpack,-finRotate_apply] using hz (fstI h (Fin.last n))
    | succ i => simpa [unpack,-finRotate_apply] using hz (sndI h i.castSucc)
  · intro i j he
    have he' : sndI h i = sndI h j := hi (by simp [unpack, he])
    exact Sum.inr.inj ((idx h).injective he')
  · intro j; simpa [unpack] using hu (sndI h j.castSucc)
  · simpa [unpack] using hu (sndI h (Fin.last d))

omit [NeZero r] in
theorem valid_ok (ha : valid ω l t s p q) :
    ok ω (fstI h l) (sndI h t) (unpack h (s,p,q)) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨_,hd,hv,hw,hp,hq⟩ := ha
  have hn (i j) : p.1 i ≠ q.1 j := by
    intro he
    have hr := hp.root i
    exact Set.disjoint_left.mp hd (whole_iff.mpr ⟨i,hr⟩) (whole_iff.mpr ⟨j,he ▸ hr⟩)
  refine ⟨?_,?_,by simpa [unpack] using hv,by simpa [unpack] using hw,?_,?_⟩
  · intro i
    rcases casesI h i with ⟨j,rfl⟩|⟨j,rfl⟩
    · simpa only [unpack,combL] using (show (p.1 j : Set Site) ∈ clusters ω from ⟨_,hp.cl j⟩)
    · simpa only [unpack,combR] using (show (q.1 j : Set Site) ∈ clusters ω from ⟨_,hq.cl j⟩)
  · intro i j hij
    rcases casesI h i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases casesI h j with ⟨b,rfl⟩|⟨b,rfl⟩ <;> simp [unpack] at hij
    · exact congrArg _ (hp.inj hij)
    · exact (hn a b hij).elim
    · exact (hn b a hij.symm).elim
    · exact congrArg _ (hq.inj hij)
  · intro i
    rcases casesI h i with ⟨j,rfl⟩|⟨j,rfl⟩
    · cases j using Fin.lastCases with
      | last => simpa [unpack] using hp.dst
      | cast b => simpa [unpack] using hp.src b
    · cases j using Fin.lastCases with
      | last => simpa [unpack] using hq.dst
      | cast b => simpa [unpack] using hq.src b
  · intro i
    rcases casesI h i with ⟨j,rfl⟩|⟨j,rfl⟩
    · cases j using Fin.lastCases with
      | last => simpa [unpack,-finRotate_apply] using hq.root 0
      | cast b => simpa [unpack,-finRotate_apply] using hp.root b.succ
    · cases j using Fin.lastCases with
      | last => simpa [unpack,-finRotate_apply] using hp.root 0
      | cast b => simpa [unpack,-finRotate_apply] using hq.root b.succ

theorem edge_val {b c : Site} (hp : Good ω b c p) (j : Fin n) :
    (edge p j).val = s(p.2.1 j,p.2.2 j) := by
  apply contact_val
  intro he
  have he' : p.1 j.castSucc = p.1 j.succ := by
    apply Finset.coe_injective
    have hx : p.2.1 j ∈ (p.1 j.castSucc : Set Site) := hp.src j
    have hy : p.2.1 j ∈ (p.1 j.succ : Set Site) := he.symm ▸
      (show p.2.2 j ∈ (p.1 j.succ : Set Site) from hp.root j.succ)
    exact (cl_at (ω := ω) ⟨_,hp.cl _⟩ hx).symm.trans (cl_at ⟨_,hp.cl _⟩ hy)
  have := congrArg Fin.val (hp.inj he')
  simp at this

-- Every internal position contributes its unordered bond exactly once.
theorem open_eq (ha : valid ω l t s p q) :
    opened ω (fstI h (Fin.last n)) (unpack h (s,p,q)) =
      setBonds (cuts p ∪ cuts q) true ω := by
  have hp := ha.2.2.2.2.1
  have hq := ha.2.2.2.2.2
  funext e
  unfold opened setBonds
  refine if_congr ?_ rfl rfl
  rw [← lastR h, Finset.mem_union, cut_iff, cut_iff]
  have hne (i j) : fstI h i ≠ sndI h j := fun he => Sum.inl_ne_inr ((idx h).injective he)
  have hnL (i : Fin n) : fstI h i.castSucc ≠ fstI h (Fin.last n) := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  have hnR (i : Fin d) : sndI h i.castSucc ≠ sndI h (Fin.last d) := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  constructor
  · rintro ⟨j,hj,hj',he⟩
    rcases casesI h j with ⟨i,rfl⟩|⟨i,rfl⟩
    · cases i using Fin.lastCases with
      | last => exact (hj rfl).elim
      | cast i =>
        left
        refine ⟨i,Subtype.ext ?_⟩
        rw [edge_val hp]
        simpa [unpack] using he.symm
    · cases i using Fin.lastCases with
      | last => exact (hj' rfl).elim
      | cast i =>
        right
        refine ⟨i,Subtype.ext ?_⟩
        rw [edge_val hq]
        simpa [unpack] using he.symm
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,hnL i,hne _ _,by simp [unpack,edge_val hp]⟩
    · exact ⟨_,(hne _ _).symm,hnR i,by simp [unpack,edge_val hq]⟩

omit [NeZero r] in
theorem prod_eq (s : Lab) (p : Arc n) (q : Arc d) (L : ℕ) :
    (∏ j, ENNReal.ofReal (interaction L ((unpack h (s,p,q)).z j - (unpack h (s,p,q)).u j))) =
      cost L p * cost L q * (∏ j, ENNReal.ofReal (interaction L (s.2.2.2 j - s.2.2.1 j))) := by
  rw [← (idx h).prod_comp, Fintype.prod_sum_type, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc (n := d),Fin.prod_univ_two]
  simp only [unpack,combL,combR,Fin.snoc_castSucc,Fin.snoc_last,cost]
  rw [← neg_sub (s.2.2.2 1) (s.2.2.1 1),Bridge.interaction_neg]
  exact mul_mul_mul_comm _ _ _ _

theorem term_unpack (D : Data n d) :
    term L g ω (fstI h (Fin.last n)) (fstI h l) (sndI h t) (unpack h D) =
      closedTerm L g l t D ω := by
  obtain ⟨s,p,q⟩ := D
  unfold term
  dsimp only [closedTerm]
  by_cases ha : valid ω l t s p q
  · rw [ite_eq_left ha,ite_eq_left (valid_ok h ha)]
    unfold valRaw
    rw [wholeL,wholeR,ite_eq_left ha.1,open_eq h ha,prod_eq,← lastR h]
    have hx : (fun j : Fin 2 => if j = 0 then (unpack h (s,p,q)).u (fstI h (Fin.last n))
        else (unpack h (s,p,q)).z (sndI h (Fin.last d))) = s.2.2.1 := by
      funext j; fin_cases j <;> simp [unpack]
    have hy : (fun j : Fin 2 => if j = 0 then (unpack h (s,p,q)).z (fstI h (Fin.last n))
        else (unpack h (s,p,q)).u (sndI h (Fin.last d))) = s.2.2.2 := by
      funext j; fin_cases j <;> simp [unpack]
    rw [hx,hy]
    simp only [weight,div_eq_mul_inv,mul_assoc]
    rfl
  · rw [ite_eq_right ha]
    split_ifs with ho
    · unfold valRaw
      rw [wholeL,ite_eq_right (fun h0 => ha (ok_valid h ho h0))]
    · rfl

theorem raw_sum (hf : ∀ x, (cluster ω x).Finite) (l : Fin (n+1)) (t : Fin (d+1)) :
    (∑' R, term L g ω (fstI h (Fin.last n)) (fstI h l) (sndI h t) R) =
      ∑' D, closedTerm L g l t D ω := by
  have hs : Function.support (term L g ω (fstI h (Fin.last n)) (fstI h l) (sndI h t)) ⊆
      Set.range (unpack h) := by
    intro R hR
    have ho : ok ω (fstI h l) (sndI h t) R := by
      by_contra hn
      exact hR (ite_eq_right hn)
    apply unpack_range h
    intro j
    obtain ⟨x,hx⟩ := ho.1 j
    exact hx ▸ hf x
  rw [← (unpack_inj h).tsum_eq hs]
  exact tsum_congr (term_unpack h)

def original (L : ℕ) (g : Test) (ω : Config) (k a i : Fin r) :=
  ∑' q : Family ω r,
    let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
    let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
    if 0 ∈ A then
      (∑' (v : q.val a) (w : q.val i)
          (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
        let η (e : Bond) :=
          if ∃ j, j ≠ k ∧ j ≠ Fin.rev 0 ∧ e.val = s((u j).val, (z j).val) then true else ω e
        let x (j : Fin 2) : Site := if j = 0 then u k else z (Fin.rev 0)
        let y (j : Fin 2) : Site := if j = 0 then z k else u (Fin.rev 0)
        (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
          g η A H v w x y) / (A.encard : ℝ≥0∞)
    else 0

theorem original_eq (k a i : Fin r) : original L g ω k a i = ∑' R, term L g ω k a i R := by
  rw [flatten,tsum_sigma']
  simp_rw [tsum_prod']
  refine tsum_congr fun q => ?_
  dsimp only [valRaw, leftSet, rightSet,raw]
  split_ifs with h0
  · simp only [h0,ite_true,div_eq_mul_inv,ENNReal.tsum_mul_right]
    rfl
  · simp only [h0,ite_false,tsum_zero]

theorem reindex (hβ : (β : ℝ≥0∞) < criticalIntensity L) (l : Fin (n+1)) (t : Fin (d+1)) :
    (∫⁻ ω, original L g ω (fstI h (Fin.last n)) (fstI h l) (sndI h t) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' D, closedTerm L g l t D ω ∂percolationMeasure L β := by
  refine lintegral_congr_ae ?_
  filter_upwards [finite_ae hβ] with ω hf
  exact (original_eq _ _ _).trans (raw_sum h hf l t)

def scale (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  ENNReal.ofReal ((flowG L β * chiReal L β /
    (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))) ^ m)⁻¹

omit [NeZero r] in
-- Compare the real constants before multiplying by the possibly infinite integral.
theorem normalize (hL : 1 ≤ L) (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) (z : ℝ≥0∞) :
    factor L β (r-2) * z / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ *
        (scale L β (r-2) * z / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let M := flowG L β ^ 2 * chiReal L β ^ 3
  have hcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hcrit
  have hlam := flowLambda_pos hL (show 0 < (β : ℝ) from hβ₀) hcrit
  have hM : 0 < M := by unfold M; positivity
  have hU : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have he : aβ ^ (r-2) / cycleUnitU L β r =
      (flowLambda L β)⁻¹ * (((flowG L β * chiReal L β / aβ) ^ (r-2))⁻¹ / M) := by
    have hp := pow_add (flowG L β * chiReal L β) (r-2) 2
    rw [Nat.sub_add_cancel hr] at hp
    unfold cycleUnitU M
    rw [hp,div_pow (flowG L β * chiReal L β) aβ,inv_div]
    field_simp
  have he' := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_div_of_pos hU,ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
    ENNReal.ofReal_inv_of_pos hlam,ENNReal.ofReal_div_of_pos hM] at he'
  change factor L β (r-2) / ENNReal.ofReal (cycleUnitU L β r) =
    (ENNReal.ofReal (flowLambda L β))⁻¹ * (scale L β (r-2) / ENNReal.ofReal M) at he'
  simp only [div_eq_mul_inv] at he' ⊢
  rw [mul_right_comm,he',mul_assoc,mul_right_comm]

theorem collapse (hL : 1 ≤ L) (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) (hs : Switch L β) (ho : Paths) (hg : meas g)
    (l : Fin (n+1)) (t : Fin (d+1)) :
    (∫⁻ ω, original L g ω (fstI h (Fin.last n)) (fstI h l) (sndI h t) ∂percolationMeasure L β) /
        ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ *
        (rootBracket L β (contactSum L (tested g l t (scale L β (r-2)))) /
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  rw [reindex h hβ l t,switch_sum hL hs hg,integrated ho hg hβ,
    show n+d = r-2 by omega,normalize hL hβ₀ hβ hr]

theorem formula (hL : 1 ≤ L) (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) (hs : Switch L β) (ho : Paths) (hg : meas g)
    (k a i : Fin r) (ha : a ≤ k) (hi : k < i) :
    (∫⁻ ω, original L g ω k a i ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ *
        (rootBracket L β (contactSum L (fun ω A H v w x y =>
          scale L β (r-2) *
          (((pivotalBonds ω (x 1) (x 0) ∩ pivotalBonds ω (x 1) v).ncard.choose a.val) : ℝ≥0∞) *
          (((pivotalBonds ω (x 0) (x 1) ∩ pivotalBonds ω (x 0) v).ncard.choose
            (k.val-a.val)) : ℝ≥0∞) *
          (((pivotalBonds ω (y 0) (y 1) ∩ pivotalBonds ω (y 0) w).ncard.choose
            (i.val-k.val-1)) : ℝ≥0∞) *
          (((pivotalBonds ω (y 1) (y 0) ∩ pivotalBonds ω (y 1) w).ncard.choose
            (r-i.val-1)) : ℝ≥0∞) * g ω A H v w x y)) /
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  let d := r-k.val-2
  have he : k.val+1+(d+1) = r := by omega
  let l : Fin (k.val+1) := ⟨a.val,by omega⟩
  let t : Fin (d+1) := ⟨i.val-k.val-1,by omega⟩
  have hc := collapse he hL hβ₀ hβ hr hs ho hg l t
  have ek : fstI he (Fin.last k.val) = k := Fin.ext (by simp)
  have ea : fstI he l = a := Fin.ext (valL he l)
  have ei : sndI he t = i := Fin.ext (by rw [valR]; dsimp only [t]; omega)
  rw [ek,ea,ei] at hc
  refine hc.trans ?_
  congr 4
  funext ω A H v w x y
  have ht : d - t.val = r - i.val - 1 := by dsimp only [t]; omega
  dsimp only [tested,choices,ways]
  rw [ht]
  simp only [mul_assoc]
  rfl

end
end Auxiliary1017

set_option linter.unusedVariables false in
/-- Positive subcritical intensity makes the switching rate and cycle unit defined. For the general
cut, rotate the cycle so the retained edges follow positions k and r-1. Root the per-site sum in the
first arc, as in the two-contact measure. At k = 0 the first arc is the single root cluster of the
identity. Per-site rooting in that arc also gives the cyclic sum for the translation-invariant chord
tests. The test sees the opened configuration, the two clusters, both volume labels and both
retained contacts. -/
theorem two_seeded_cycle_switching_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
          ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_pivotal_path_order : ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
    (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
    (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
      ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
        p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)) :
    ∀ k a : Fin r, a ≤ k → k < i →
    let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle :=
      (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
          (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i)
              (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) :=
              if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
              g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun
        (f : (Bond → Bool) → Set Site → Set Site →
          Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) :=
      ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
        ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
        ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
        g ω A H v w x y) := by
  intro k a ha hk
  have hs : Auxiliary1017.Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hβ₀ hβ).1 R hR G hG).2
  have ho : Auxiliary1017.Paths := fun ω b c hc => (h_pivotal_path_order ω b c hc).1
  -- The contact sum is resolved directly, without its mass estimate or marginal.
  clear h_resolved_two_contact_mass_and_marginal hi
  exact Auxiliary1017.formula hL hβ₀ hβ hr hs ho (g := g) hg k a i ha hk

end Z6
