module

public import Mathlib
public import Z6.Defs.EntryItems
public import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.AttachmentDeletionCovarianceIdentity
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Brackets
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LastVisitPairDeletionBound

/-!
# Early contact moments via tree splitting

At each branch use Cauchy–Schwarz on the two translated connection probabilities.
-/

@[expose] public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary596
noncomputable section
abbrev X := Fin 6 → ℤ
abbrev N := ℝ≥0∞
abbrev S := Set X
variable {I : Type} {L : ℕ} {β : ℝ≥0}
open TreeWitnesses
def event (x : X) (v : I → X) := {ω : Bond → Bool | ∀ i, v i ∈ cluster ω x}
def P (L : ℕ) (β : ℝ≥0) (v : I → X) := percolationMeasure L β (event 0 v)
def tr (I : Type) (x : X) : I → X := fun _ => x
theorem upper (x : X) (v : I → X) : IsUpperSet (event x v) :=
  fun _ _ h hv i => isUpperSet_connection x (v i) h (hv i)
theorem translate [Fintype I] (x : X) (v : I → X) :
    percolationMeasure L β (event x v) = P L β (v - tr I x) := by
  have hm : MeasurableSet (event x v) := by
    simp only [event, ofPred_forall]
    exact MeasurableSet.iInter fun i => Bridge.measurable_cluster x (measurableSet_mem _)
  rw [← (measurePreserving_shiftConfig L β x).measure_preimage hm.nullMeasurableSet, P]
  congr 1
  ext ω
  exact forall_congr' fun i => by
    simpa [tr] using add_mem_cluster_shiftConfig_iff x ω 0 (v i - x)

def Wit (ω : Bond → Bool) (F : Finset Bond) (E : Set (Bond → Bool)) :=
  (∀ i ∈ F, ω i = true) ∧ ∀ η : Bond → Bool, (∀ i ∈ F, η i = true) → η ∈ E
private theorem path {ω : Bond → Bool} {p : List X} {x y : X} (h : p.IsChain (adj ω))
    (hx : p.head? = some x) (hy : p.getLast? = some y) :
    Wit ω (toBonds (bonds p)) {η | y ∈ cluster η x} := by
  constructor
  · intro e he
    rw [mem_toBonds] at he
    obtain ⟨a,b,hab,_⟩ := bonds_chain h he
    have ha := adj_of_mem_bonds h (hab ▸ he)
    rw [show e = ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr ha.1⟩ from Subtype.ext hab]
    exact ha.2
  · intro η hη
    exact chain_cluster p x y h hx hy fun a b he =>
      ⟨(adj_of_mem_bonds h he).1, hη _ (mem_toBonds.mpr he)⟩

private theorem tree {n : ℕ} {v : Fin n → X} {ω : Bond → Bool} {x : X} {T : DT (Fin n) X}
    (h : T.Valid (adj ω) v x) :
    Wit ω (toBonds T.bnds) {η | ∀ i ∈ T.leaves, v i ∈ cluster η x} := by
  induction T generalizing x with
  | leaf i p =>
    simpa [DT.leaves, DT.bnds] using path h.2.1 h.1 h.2.2.2
  | node p l r il ir =>
    obtain ⟨hx,hp,_,y,hy,hl,hr,_⟩ := h
    have hw := path hp hx hy
    have a := il hl
    have b := ir hr
    simp only [Wit, mem_toBonds, DT.bnds, DT.leaves, Finset.mem_union] at hw a b ⊢
    constructor
    · rintro e ((he | he) | he)
      exact hw.1 e he
      exact a.1 e he
      exact b.1 e he
    · intro η hη i hi
      have hxy : y ∈ cluster η x := hw.2 η fun e he => hη e (.inl (.inl he))
      rw [← cluster_eq_of_mem hxy]
      rcases hi with hi|hi
      · exact a.2 η (fun e he => hη e (.inl (.inr he))) i hi
      · exact b.2 η (fun e he => hη e (.inr he)) i hi

abbrev Cuts (n : ℕ) := {s : Finset (Fin n) // 0 < s.card ∧ s.card < n}
def branch {n : ℕ} (L : ℕ) (β : ℝ≥0) (s : Cuts n) (v : Fin n → X) :=
  P L β (fun i : ↥s.val => v i) * P L β (fun i : {i // i ∉ s.val} => v i)
theorem splitP {n : ℕ} (hn : 1 < n) (v : Fin n → X) :
    P L β v ≤ ∑' x, twoPoint L β x * ∑' s : Cuts n, branch L β s (v - tr _ x) := by
  let E (x : X) (s : Cuts n) := DisjointOccurrence {η | x ∈ cluster η 0}
    (DisjointOccurrence (event x fun i : ↥s.val => v i) (event x fun i : {i // i ∉ s.val} => v i))
  have sub : event 0 v ⊆ ⋃ x, ⋃ s, E x s := by
    intro ω hω
    obtain ⟨T,ht,he⟩ := exists_tree (y := v) (r := 0) hω Finset.univ ⟨⟨0, by omega⟩, by simp⟩
    cases T with
    | leaf i p =>
      have := congrArg Finset.card he
      simp only [DT.leaves, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    | node p l r =>
      obtain ⟨h0,hp,_,x,hx,hl,hr,hd,hpl,hpr,hlr⟩ := ht
      change l.leaves ∪ r.leaves = Finset.univ at he
      have hc := Finset.card_union_of_disjoint hd
      rw [he, Finset.card_univ, Fintype.card_fin] at hc
      have hp' := Finset.card_pos.mpr r.leaves_nonempty
      let s : Cuts n := ⟨l.leaves, Finset.card_pos.mpr l.leaves_nonempty, by omega⟩
      have a := tree hl
      have b := tree hr
      have c := path hp h0 hx
      have dis {A B : Finset (Sym2 X)} (d : Disjoint A B) : Disjoint (toBonds A) (toBonds B) :=
        Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp d
          (mem_toBonds.mp ha) (mem_toBonds.mp hb)
      refine mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨s, toBonds (bonds p),
        toBonds l.bnds ∪ toBonds r.bnds, Finset.disjoint_union_right.mpr ⟨dis hpl,dis hpr⟩,
        c.1, ?_, c.2, fun η hη => ⟨_,_,dis hlr,fun e h => hη e (Finset.mem_union_left _ h),
        fun e h => hη e (Finset.mem_union_right _ h),fun ρ u i => a.2 ρ u i i.2, ?_⟩⟩⟩
      · intro e h
        exact (Finset.mem_union.mp h).elim (a.1 e) (b.1 e)
      · intro ρ u i
        exact b.2 ρ u i ((Finset.mem_union.mp (he.symm ▸ Finset.mem_univ i.val :
          i.val ∈ l.leaves ∪ r.leaves)).resolve_left i.2)
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun x => ?_))
  rw [← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun s => ?_)
  have hD (A B : Set (Bond → Bool)) : IsUpperSet (DisjointOccurrence A B) := by
    rintro ω η h ⟨F,H,d,a,b,c,e⟩
    exact ⟨F,H,d,fun i hi => top_unique (le_trans (show ⊤ ≤ ω i by rw [a i hi]; exact le_rfl) (h i)),fun i hi => top_unique (le_trans (show ⊤ ≤ ω i by rw [b i hi]; exact le_rfl) (h i)),c,e⟩
  unfold E
  refine (percolationMeasure_bk L β (isUpperSet_connection _ _) (hD _ _)).trans
    (mul_le_mul' le_rfl ((percolationMeasure_bk L β (upper _ _) (upper _ _)).trans ?_))
  rw [translate, translate]
  exact le_rfl

theorem cs {α : Type} (f g : α → N) :
    (∑' i, f i * g i) ^ 2 ≤ 2 * (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  rw [sq, ← ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' i, ∑' j, ((f i)^2 * (g j)^2 + (f j)^2 * (g i)^2) := by
      refine tsum_le_tsum fun i => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun j => by
        convert Auxiliary415.mul_le_sq_add_sq (f i * g j) (f j * g i) using 1 <;> ring
    _ = _ := by simp only [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]; ring

def autoC (f : (I → X) → N) (d : X) := ∑' v, f v * f (v + tr _ d)
def mass (f : (I → X) → N) := ∑' d, autoC f d
def energy (f : (I → X) → N) := ∑' d, autoC f d ^ 2

theorem mixed (i : I) (f g : (I → X) → N) :
    (∑' d, ∑' v, f v * g (v + tr I d)) ≤ mass f + mass g := by
  let e : {v : I → X // v i = 0} × X ≃ (I → X) :=
    { toFun := fun p => p.1.val + tr I p.2
      invFun := fun v => (⟨v - tr I (v i), sub_self _⟩, v i)
      left_inv := by rintro ⟨⟨v,h⟩,x⟩; simp [tr,h]
      right_inv := by intro v; exact sub_add_cancel _ _ }
  have eq (u w : (I → X) → N) :
      (∑' d, ∑' v, u v * w (v + tr I d)) =
      ∑' y : {v : I → X // v i = 0}, (∑' a, u (e (y,a))) * ∑' a, w (e (y,a)) := by
    rw [tsum_comm, ← e.tsum_eq, tsum_prod']
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_left]
    refine congrArg (_ * ·) (Eq.trans (tsum_congr fun d => ?_)
      ((Equiv.addLeft a).tsum_eq fun b => w (e (y,b))))
    exact congrArg w (funext fun j => add_assoc _ _ _)
  unfold mass autoC
  rw [eq,eq,eq,← tsum_add]
  exact tsum_le_tsum fun _ => by simpa only [sq] using Auxiliary415.mul_le_sq_add_sq _ _

theorem shiftMass (f : (I → X) → N) (w : I → X) : mass (fun v => f (v+w)) = mass f := by
  unfold mass autoC
  exact tsum_congr fun d => by
    conv_rhs => rw [← (Equiv.addRight w).tsum_eq]
    exact tsum_congr fun v => by simp only [Equiv.coe_addRight, add_right_comm v (tr I d)]

def TT (τ : X → N) (d : X) := ∑' a, τ a * τ (a+d)
def Q (τ : X → N) := ∑' d, TT τ d ^ 2
theorem smooth {f b : (I → X) → N} {τ : X → N}
    (h : ∀ v, f v ≤ ∑' x, τ x * b (v - tr I x)) (d : X) :
    autoC f d ≤ ∑' t, autoC b t * TT τ (d-t) := by
  refine (tsum_le_tsum fun v => mul_le_mul' (h v) (h (v + tr I d))).trans ?_
  simp only [← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  conv_rhs =>
    unfold TT
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
  refine tsum_le_tsum fun a => ?_
  rw [tsum_comm, ← (Equiv.subLeft (a+d)).tsum_eq]
  refine tsum_le_tsum fun t => ?_
  conv_rhs => unfold autoC; rw [← ENNReal.tsum_mul_right]
  rw [← (Equiv.addRight (tr I a)).tsum_eq]
  apply le_of_eq
  refine tsum_congr fun v => ?_
  simp only [Equiv.subLeft_apply, Equiv.coe_addRight, add_sub_cancel_right]
  rw [show v + tr I a + tr I d - tr I (a + d - t) = v + tr I t from
    funext fun i => by simp only [tr, Pi.add_apply, Pi.sub_apply]; abel,
    add_sub_assoc]
  ring

theorem smooth_bound {f b : (I → X) → N} {τ : X → N}
    (h : ∀ v, f v ≤ ∑' x, τ x * b (v - tr I x)) :
    mass f ≤ mass b * (∑' a, τ a)^2 ∧ energy f ≤ 2 * Q τ * mass b ^ 2 := by
  constructor
  · refine (tsum_le_tsum (smooth h)).trans ?_
    rw [tsum_comm, mass, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun t => ?_
    rw [ENNReal.tsum_mul_left, sq]
    apply le_of_eq
    congr 1
    unfold TT
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_left]
    exact congrArg (_ * ·) (((Equiv.subRight t).trans (Equiv.addLeft a)).tsum_eq τ)
  · refine (tsum_le_tsum fun d => pow_le_pow_left' (smooth h d) 2).trans ?_
    simp only [sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mass]
    rw [tsum_comm]
    refine le_trans ?_ (le_of_eq (show (∑' t, ∑' u, 2 * Q τ * (autoC b t * autoC b u)) =
      _ by simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]))
    refine tsum_le_tsum fun t => ?_
    rw [tsum_comm]
    refine tsum_le_tsum fun u => ?_
    have e (t : X) : ∑' d, TT τ (d-t)^2 = Q τ := (Equiv.subRight t).tsum_eq (fun d => TT τ d ^ 2)
    calc
      _ ≤ ∑' d, (TT τ (d-t)^2 + TT τ (d-u)^2) * (autoC b t * autoC b u) :=
        tsum_le_tsum fun d => by
          convert mul_le_mul_left (Auxiliary415.mul_le_sq_add_sq (TT τ (d-t)) (TT τ (d-u)))
            (autoC b t * autoC b u) using 1; ring
      _ = _ := by rw [ENNReal.tsum_mul_right, tsum_add, e, e, two_mul]

theorem branch_mass {n : ℕ} (s : Cuts n) :
    (mass (branch L β s))^2 ≤ 2 * energy (P (I := ↥s.val) L β) *
      energy (P (I := {i // i ∉ s.val}) L β) := by
  unfold mass
  refine le_trans (le_of_eq ?_) (cs (autoC (P (I := ↥s.val) L β))
    (autoC (P (I := {i // i ∉ s.val}) L β)))
  congr 1
  refine tsum_congr fun d => ?_
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ s.val) (fun _ => X)
  unfold autoC
  rw [← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  rw [← tsum_prod, ← e.tsum_eq]
  exact tsum_congr fun v => mul_mul_mul_comm _ _ _ _

theorem trans_auto [Fintype I] {n : ℕ} (e : Fin n ≃ I) (d : X) :
    autoC (P (I := I) L β) d = autoC (P (I := Fin n) L β) d := by
  have a (v : I → X) : P L β v = P L β (v ∘ e) := by
    simp only [P, event, Function.comp_apply, e.surjective.forall]
  unfold autoC
  rw [← (e.symm.arrowCongr (Equiv.refl X)).tsum_eq (fun v => P L β v * P L β (v + tr _ d))]
  exact tsum_congr fun v => congrArg₂ (· * ·) (a v) (a (v + tr I d))

theorem moment_tree (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (L : ℕ) (β : ℝ≥0),
      mass (P (I := Fin n) L β) ≤ c * Q (twoPoint L β) ^ (n-1) * susceptibility L β ^ 2 ∧
      energy (P (I := Fin n) L β) ≤ c * Q (twoPoint L β) ^ (2*n-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  by_cases he : n = 1
  · subst n
    refine ⟨1, fun L β => ?_⟩
    have eq : autoC (P (I := Fin 1) L β) = TT (twoPoint L β) := by
      funext d
      unfold autoC
      rw [← (Equiv.funUnique (Fin 1) X).symm.tsum_eq]
      exact tsum_congr fun a => by simp [P,event,twoPoint,tr]
    simp only [energy, mass, eq, Nat.cast_one, Nat.reduceMul, Nat.reduceSub, pow_one, pow_zero,
      one_mul, Q, le_refl, and_true]
    unfold TT
    rw [tsum_comm, ← tsum_twoPoint, sq, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun a => by
      rw [ENNReal.tsum_mul_left]
      exact (congrArg (_ * ·) ((Equiv.addLeft a).tsum_eq (twoPoint L β))).le
  have step (s : Cuts n) : ∃ c : ℕ, ∀ (L : ℕ) (β : ℝ≥0),
      mass (branch L β s) ≤ c * Q (twoPoint L β) ^ (n-1) := by
    have h₁ := s.2.1
    have h₂ := s.2.2
    obtain ⟨a,ha⟩ := ih _ h₂ h₁
    obtain ⟨b,hb⟩ := ih (n - s.val.card) (by omega) (by omega)
    refine ⟨2*a*b+1, fun L β => ?_⟩
    have transport {J : Type} [Fintype J] {m : ℕ} (h : Fintype.card J = m) :
        energy (P (I := J) L β) = energy (P (I := Fin m) L β) := by
      simp only [energy, trans_auto (L := L) (β := β) (Fintype.equivFinOfCardEq h).symm]
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (↑(2:ℕ) : ℝ))).mp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    refine (branch_mass s).trans ?_
    rw [transport (Fintype.card_coe s.val), transport (show Fintype.card {i // i ∉ s.val} =
      n - s.val.card by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])]
    refine (mul_le_mul' (mul_le_mul' le_rfl (ha L β).2) (hb L β).2).trans ?_
    rw [mul_pow, ← pow_mul, show (n-1)*2 = (2*s.val.card-1) + (2*(n-s.val.card)-1) by omega,
      pow_add, ← mul_assoc 2 (a : N), mul_mul_mul_comm]
    push_cast
    gcongr
    exact le_trans le_self_add (le_self_pow₀ (le_add_self) (by decide))
  choose c hc using step
  let k := ∑ s : Cuts n, ∑ t : Cuts n, (c s + c t)
  refine ⟨2*k^2+k, fun L β => ?_⟩
  let b (v : Fin n → X) := ∑' s : Cuts n, branch L β s v
  have mb : mass b ≤ k * Q (twoPoint L β) ^ (n-1) := by
    simp only [mass,autoC,b,k,Nat.cast_sum,Nat.cast_add]
    simp only [← ENNReal.tsum_mul_right, Finset.sum_mul]
    simp only [← ENNReal.tsum_mul_left]
    rw [show ∀ (f : X → (Fin n → X) → Cuts n → Cuts n → N),
      (∑' d, ∑' v, ∑' s, ∑' t, f d v s t) = ∑' s, ∑' t, ∑' d, ∑' v, f d v s t from
      fun f => by
        rw [tsum_comm]
        simp_rw [show ∀ v, (∑' d, ∑' s, ∑' t, f d v s t) = ∑' s, ∑' t, ∑' d, f d v s t from
          fun v => by rw [tsum_comm]; exact tsum_congr fun _ => tsum_comm]
        rw [tsum_comm]
        exact tsum_congr fun _ => by rw [tsum_comm]; exact tsum_congr fun _ => tsum_comm]
    simp only [tsum_fintype (β := Cuts n)]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
    rw [add_mul]
    exact (mixed ⟨0,hn⟩ _ _).trans (add_le_add (hc s L β) (hc t L β))
  obtain ⟨m,e⟩ := smooth_bound (b := b) (τ := twoPoint L β) (f := P L β) (splitP (L := L) (β := β) (by omega : 1 < n))
  rw [tsum_twoPoint] at m
  push_cast
  refine ⟨m.trans (mul_le_mul' (mb.trans (mul_le_mul' le_add_self le_rfl)) le_rfl), ?_⟩
  refine e.trans ((mul_le_mul' le_rfl (pow_le_pow_left' mb 2)).trans ?_)
  rw [mul_pow, ← pow_mul, show 2*n-1 = 1+(n-1)*2 by omega, pow_add, pow_one, mul_mul_mul_comm]
  exact mul_le_mul' le_self_add le_rfl

theorem event_wit [Fintype I] {x : X} {v : I → X} {ω : Bond → Bool} (h : ω ∈ event x v) :
    ∃ F, Wit ω F (event x v) ∧ ∀ e ∈ F, ∀ z ∈ e.val, z ∈ cluster ω x := by
  have he (η : Bond → Bool) : closeAt ∅ η = η := by ext; simp [closeAt]
  choose F a b c using fun i => Auxiliary47.connection_witness
    (show v i ∈ cluster (closeAt ∅ ω) x by rw [he]; exact h i)
  simp only [he] at b c
  refine ⟨Finset.univ.biUnion F, ⟨?_, fun η u i => b i η fun e h' =>
    u e (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h'⟩)⟩, ?_⟩
  · intro e u; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp u; exact a i e hi
  · intro e u; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp u; exact c i e hi

def J (L : ℕ) (x : X) := ENNReal.ofReal (interaction L x)
def joint (y : X) (v w : I → X) :=
  {ω | cluster ω y ≠ cluster ω 0 ∧ ω ∈ event 0 v ∧ ω ∈ event y (v+w)}
theorem joint_le [Fintype I] (y : X) (v w : I → X) :
    percolationMeasure L β (joint y v w) ≤ P L β v * P L β (v+w-tr I y) := by
  rw [← translate]
  refine le_trans (measure_mono ?_) (percolationMeasure_bk L β (upper _ _) (upper _ _))
  rintro ω ⟨hne,h,k⟩
  obtain ⟨F,⟨a,b⟩,c⟩ := event_wit h
  obtain ⟨G,⟨d,e⟩,f⟩ := event_wit k
  refine ⟨F,G,Finset.disjoint_left.mpr ?_,a,d,b,e⟩
  rintro ⟨u,hu⟩ ha hb
  induction u using Sym2.ind with
  | _ x z =>
    exact Set.disjoint_left.mp (Auxiliary415.disjoint_of_clusters ⟨y,rfl⟩ hne)
      (c _ ha x (Sym2.mem_mk_left _ _)) (f _ hb x (Sym2.mem_mk_left _ _))

theorem expand_pair (n : ℕ) (y : X) (ω : Bond → Bool) :
    (if cluster ω y = cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω y)^n) =
    ∑' w : Fin n → X, ∑' v : Fin n → X,
      (joint y v w).indicator (fun _ => ∏ i, J L (w i)) ω := by
  have eq (A B : S) : mergeRate L A B = ∑' w : X, ∑' v : X,
      if v ∈ A ∧ v+w ∈ B then J L w else 0 := by
    change (∑' a : A, ∑' b : B, J L ((b : X) - a)) = _
    rw [tsum_comm (f := fun w v : X => if v ∈ A ∧ v+w ∈ B then J L w else 0),
      tsum_subtype A (fun a => ∑' b : B, J L ((b : X) - a))]
    refine tsum_congr fun a => ?_
    rw [indicator_apply, tsum_subtype B (fun b => J L (b - a)), ← (Equiv.addLeft a).tsum_eq]
    by_cases h : a ∈ A <;> simp [indicator_apply,h]
  split_ifs with h
  · simp [joint,h]
  rw [eq, TreeGraph.tsum_pow_eq]
  refine tsum_congr fun w => ?_
  rw [← Auxiliary170.prod_tsum_weights (X := fun _ => X) (fun i v =>
    if v ∈ cluster ω 0 ∧ v + w i ∈ cluster ω y then J L (w i) else 0)]
  refine tsum_congr fun v => ?_
  simp only [indicator_apply, joint, mem_ofPred_eq,h,ne_eq,not_false_eq_true,true_and,event,Pi.add_apply]
  by_cases hx : (∀ i, v i ∈ cluster ω 0) ∧ ∀ i, v i + w i ∈ cluster ω y
  · simp [hx.1,hx.2]
  · simp only [hx, ↓reduceIte]
    push Not at hx
    by_cases hv : ∀ i, v i ∈ cluster ω 0
    · obtain ⟨i,hi⟩ := hx hv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem raw (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (q : ℕ) :
    Auxiliary415.pairNum L β (fun A B => mergeRate L A B ^ q) ≤ 2 * mass (P (I := Fin (q+1)) L β) := by
  let n := q + 1
  let T (y : X) (w v : Fin n → X) := (joint y v w).indicator (fun _ => ∏ i, J L (w i))
  have hm (y : X) (v w : Fin n → X) : MeasurableSet (joint y v w) := by
    have a (x : X) (u : Fin n → X) : MeasurableSet (event x u) := by
      simp only [event, ofPred_forall]
      exact MeasurableSet.iInter fun _ => Bridge.measurable_cluster _ (measurableSet_mem _)
    have h : {ω | cluster ω y = cluster ω 0} = {ω | y ∈ cluster ω 0} := by
      ext ω; change cluster ω y = cluster ω 0 ↔ y ∈ cluster ω 0
      exact ⟨fun e => e ▸ mem_cluster_self ω y, cluster_eq_of_mem⟩
    exact (h.symm ▸ measurableSet_mem_cluster y : MeasurableSet {ω | cluster ω y = cluster ω 0}).compl.inter
      ((a _ v).inter (a _ (v+w)))
  have ht y w v : Measurable (T y w v) := measurable_const.indicator (hm y v w)
  rw [Auxiliary415.pairNum, ← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun A B => mergeRate L A B ^ q)]
  have e (ω : Bond → Bool) : (∑' B : {B : S // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.val.encard : N) * mergeRate L (cluster ω 0) B * mergeRate L (cluster ω 0) B ^ q) =
      ∑' y, ∑' w, ∑' v, T y w v ω := by
    simp only [mul_assoc, ← pow_succ']
    rw [← Auxiliary45.tsum_cluster_partition_except ω _ (fun B => mergeRate L (cluster ω 0) B ^ (q+1))]
    exact tsum_congr fun y => expand_pair _ _ _
  simp_rw [e]
  rw [lintegral_tsum (fun y => (Measurable.tsum fun w => Measurable.tsum (ht y w)).aemeasurable)]
  simp_rw [lintegral_tsum (fun w => (Measurable.tsum (ht _ w)).aemeasurable),
    lintegral_tsum (fun v => (ht _ _ v).aemeasurable), T,lintegral_indicator_const (hm _ _ _)]
  rw [tsum_comm]
  have hj : (∑' w : Fin n → X, ∏ i, J L (w i)) = 1 := by
    have hj : ∑' x, J L x = 1 := by
      simpa [attachWeight,J] using Auxiliary415.sum_attachWeight hL {0}
    rw [← TreeGraph.tsum_pow_eq, hj, one_pow]
  conv_rhs => rw [← one_mul (2 * _), ← hj, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun w => ?_
  simp only [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  refine (tsum_le_tsum fun y => tsum_le_tsum fun v => joint_le y v w).trans ?_
  rw [← (Equiv.neg X).tsum_eq]
  have a := mixed (0 : Fin (q+1)) (P L β) (fun v => P L β (v+w))
  rw [shiftMass, ← two_mul] at a
  simpa only [Equiv.neg_apply,show ∀ d, tr (Fin n) (-d) = -tr _ d from fun _ => rfl,
    sub_neg_eq_add, add_right_comm _ w] using a

abbrev den (L : ℕ) (β : ℝ≥0) := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
abbrev E (L : ℕ) (β : ℝ≥0) (f : S → S → N) := Auxiliary415.pairNum L β f / den L β
abbrev Y (L : ℕ) (β : ℝ≥0) (A B : S) := mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)
abbrev Z (L : ℕ) (β : ℝ≥0) (A : S) := (A.encard : N) / ENNReal.ofReal (zetaReal L β)
abbrev mk (L : ℕ) (β : ℝ≥0) (i j : ℕ) (A B : S) := Z L β A ^ i * Z L β B ^ j
abbrev ell (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : Finset X) :=
  ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ B) m x)
abbrev loss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : S) := finLift (fun a => finLift (fun b =>
  ell L β m a b / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card)) B) A
abbrev ratio (A B : S) := (A.encard : N) / (B.encard : N)

theorem Q_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : 0 < β)
    {c C B : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (hv : c ≤ flowV L β)
    (hl : flowLambda L β ≤ C * entryJ L)
    (hi : (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal B) :
    Q (twoPoint L β) ≤ ENNReal.ofReal ((C / continuumC4 * B / c^2) * entryJ L * chiReal L β) := by
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hq := square_diagram_normalization hL hb hβ
  have ht (d : X) : TT (twoPoint L β) d ≤ susceptibility L β := by
    rw [TT,← tsum_twoPoint]
    exact tsum_le_tsum fun a => mul_le_of_le_one_right zero_le (twoPoint_le_one _ _ _)
  have hf : Q (twoPoint L β) ≠ ⊤ := by
    have hh := (susceptibility_lt_top hβ).ne
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hh (ENNReal.mul_ne_top hh hh)) ?_
    have eq : ∑' d, TT (twoPoint L β) d = susceptibility L β * susceptibility L β := by
      unfold TT
      rw [← tsum_twoPoint, tsum_comm, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a => by
        rw [ENNReal.tsum_mul_left]
        exact congrArg (_ * ·) ((Equiv.addLeft a).tsum_eq _)
    rw [← eq, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun d => by rw [sq]; exact mul_le_mul' (ht d) le_rfl
  have eq : (∑' (x : X) (y : X) (z : X), twoPoint L β x * twoPoint L β (y-x) *
      twoPoint L β (z-y) * twoPoint L β (-z)) = Q (twoPoint L β) := by
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [sq, TT, ← ENNReal.tsum_mul_right]
    rw [← (Equiv.neg X).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← (Equiv.addRight y).tsum_eq]
    exact tsum_congr fun z => by simp [twoPoint_neg, add_comm x y, mul_assoc, -neg_add_rev]
  rw [eq] at hq
  have hi' : (∫ θ, phi L β θ ^ 4 ∂nuMeasure L β) ≤ B := by
    by_cases ha : Integrable (fun θ => phi L β θ ^ 4) (nuMeasure L β)
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity) ha.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hB.le hi
    rw [integral_undef ha]; exact hB.le
  have hp : 0 < continuumC4 := by unfold continuumC4; positivity
  have h := hq.le.trans (mul_le_mul (div_le_div_of_nonneg_right hl hp.le) hi'
    (integral_nonneg fun _ => by positivity) (by have := entryJ_pos hL; positivity))
  rw [div_le_iff₀ hχ] at h
  rw [← ENNReal.ofReal_toReal hf]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hv 2) ENNReal.toReal_nonneg).trans
    (by convert h using 1; ring)

theorem moment (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ c > (0:ℝ), ∀ L, 1 ≤ L → ∀ β : ℝ≥0, (β : N) < criticalIntensity L → 1/2 ≤ flowG L β →
      Q (twoPoint L β) ≤ ENNReal.ofReal (B * entryJ L * chiReal L β) →
      E L β (fun A D => Y L β A D ^ k) ≤ ENNReal.ofReal (c * entryJ L ^ k) := by
  obtain ⟨a,ha⟩ := moment_tree (k+1) (by omega)
  refine ⟨(2*a+1)*B^k/(1/2)^(k+1), by positivity, fun L hL β hβ hG hQ => ?_⟩
  have hx := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  have hg : 0 < flowG L β := lt_of_lt_of_le (by norm_num) hG
  have hj := entryJ_pos hL
  have h0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hx)).ne'
  conv_lhs => simp only [E,Y,den,div_eq_mul_inv,mul_pow,mul_comm (_ ^ k) ((ENNReal.ofReal _)⁻¹ ^ k)]
  rw [Auxiliary415.pairNum_const_mul (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr h0))]
  refine (mul_le_mul' (mul_le_mul' le_rfl ((raw hL hβ k).trans
    (mul_le_mul' le_rfl (((ha L β).1).trans (mul_le_mul'
      (mul_le_mul' le_rfl (pow_le_pow_left' hQ k)) le_rfl))))) le_rfl).trans ?_
  have hχ : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    simp [chiReal,ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [hχ, ← ENNReal.ofReal_inv_of_pos (mul_pos hg hx),
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < flowG L β * chiReal L β ^ 2)]
  simp only [← ENNReal.ofReal_pow (by positivity : 0 ≤ (flowG L β * chiReal L β)⁻¹),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ B * entryJ L * chiReal L β), ← ENNReal.ofReal_pow hx.le,
    ← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_ofNat (n := 2)]
  repeat' rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2*a * B^k/(flowG L β)^(k+1) * entryJ L^k := by
      rw [inv_pow, mul_pow, mul_pow, mul_pow, pow_succ]; field_simp; ring
    _ ≤ _ := by gcongr; linarith

theorem ell_bound (hL : 1 ≤ L) (β : ℝ≥0) {m : ℕ} (hm : m ≠ 0) (A B : Finset X) :
    ell L β m A B ≤ A.card * volumeMoment L β m :=
  (tsum_le_tsum fun _ => mul_le_mul' le_rfl tsub_le_self).trans
    (Auxiliary415.tsum_weight_off_le hL β A A hm)

theorem cov_bound (hL : 1 ≤ L) (hβ : (β : N) < criticalIntensity L) (A : Finset X) (m : ℕ)
    (hm : 1 ≤ m) (f : S → N) (hf : Monotone f) (ht : ∀ C : Finset X, f C ≠ ⊤)
    (hs : ∀ C : S, ¬C.Finite → f C = ⊤) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * f C * finLift (ell L β m A) C
      ∂percolationMeasure L β) ≤
    ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 * f C * (C.val.encard : N)^m
      ∂percolationMeasure L β := by
  have hfm : Measurable f := by
    apply measurable_of_measurable_on_compl_countable _ (Set.Countable.ofPred_finite (α := X))
    rw [show ({s : S | s.Finite}ᶜ).domRestrict f = fun _ => ⊤ from funext fun C => hs C C.2]
    exact measurable_const
  refine le_of_not_gt fun h => ?_
  have hd := h.trans_le le_top
  obtain ⟨hi,_,_,hl,he⟩ := attachment_deletion_covariance_identity_of_inputs
    (fun L β A x _ h => cluster_conditioning_indep L β A x h)
    (fun _ l _ b => exterior_deletion_loss_nonneg l b) hL hβ A m hm f hd
  have hneg := (ENNReal.toReal_lt_toReal hd.ne hl.ne).mpr h
  rw [he, lt_sub_iff_add_lt, add_lt_iff_neg_left] at hneg
  apply hneg.not_ge
  refine tsum_nonneg fun u => tsum_nonneg fun v => mul_nonneg
    (mul_nonneg u.2.2.le v.2.2.le) ?_
  let K (x : X) ω := cluster (closeAt A ω) x
  have fin (x : X) : ∀ᵐ ω ∂percolationMeasure L β, (K x ω).Finite :=
    (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hh => (hh x).subset (cluster_mono (Auxiliary13.closeAt_le A ω) x)
  have ft : ∀ᵐ ω ∂percolationMeasure L β, f (K u ω) ≠ ⊤ :=
    (fin u).mono fun ω hh => by simpa using ht hh.toFinset
  have ct : ∀ᵐ ω ∂percolationMeasure L β, ((K v ω).encard : N)^m ≠ ⊤ :=
    (fin v).mono fun ω hh => ENNReal.pow_ne_top (by simpa using hh)
  have fm := hfm.comp (measurable_clusterOff A u)
  have cm := (Bridge.measurable_coe_encard.comp (measurable_clusterOff A v)).pow_const m
  obtain ⟨a,b,c⟩ := hi u v
  refine covOff_nonneg L β A m hf hfm u v ((integrable_toReal_iff fm.aemeasurable ft).mp a)
    ((integrable_toReal_iff cm.aemeasurable ct).mp ?_)
    ((integrable_toReal_iff (fm.mul cm).aemeasurable
      ((ft.and ct).mono fun _ h => ENNReal.mul_ne_top h.1 h.2)).mp ?_)
  · simpa only [Function.comp_def, ENNReal.toReal_pow] using b
  · simpa only [Function.comp_def, Pi.mul_apply, ENNReal.toReal_pow, ENNReal.toReal_mul] using c

abbrev row (L : ℕ) (β : ℝ≥0) (A : Finset X) (F : S → S → N) :=
  ∫⁻ ω, ∑' C : clustersOff A ω, (C.val.encard : N) * mergeRate L A C * F A C ∂percolationMeasure L β

theorem expose (hβ : (β : N) < criticalIntensity L) (F : S → S → N) :
    Auxiliary415.pairNum L β F =
    ∑' A : Finset X, percolationMeasure L β {ω | cluster ω 0 = (A : S)} * row L β A F := by
  let H (C A : S) := if C.Finite then (C.encard : N) * mergeRate L A C * F A C else 0
  rw [Auxiliary415.pairNum, ← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ F]
  refine Eq.trans ?_ ((Auxiliary227.lintegral_pairs_eq_tsum hβ H (by intro B A hb; simp [H,hb])).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω h
    exact tsum_congr fun C => by obtain ⟨C,⟨x,rfl⟩,_⟩ := C; simp [H,h]
  · refine tsum_congr fun A => congrArg (_ * ·) (lintegral_congr_ae ?_)
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω h
    exact tsum_congr fun C => by simp [H,h C]

theorem by_row (hβ : (β : N) < criticalIntensity L) {F H : S → S → N}
    (h : ∀ A : Finset X, A.Nonempty → row L β A F ≤ row L β A H) :
    E L β F ≤ E L β H := by
  unfold E
  rw [expose hβ, expose hβ]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun A => ?_) _
  by_cases ha : A.Nonempty
  · exact mul_le_mul' le_rfl (h A ha)
  have he : {ω | cluster ω 0 = (A : S)} = ∅ :=
    eq_empty_of_forall_notMem fun ω e => ha ⟨0, show (0:X) ∈ (A:S) from (show cluster ω 0 = (A : S) from e) ▸ mem_cluster_self ω 0⟩
  simp only [he, measure_empty,zero_mul,le_refl]

theorem loss_le (hL : 1 ≤ L) (hβ : (β : N) < criticalIntensity L) (hG : 1/2 ≤ flowG L β)
    {m : ℕ} (hm : 1 ≤ m) (A B : S) : loss L β m A B ≤ 2 := by
  by_cases ha : A.Finite
  · by_cases hb : B.Finite
    · rw [← ha.coe_toFinset, ← hb.coe_toFinset, loss,finLift_coe,finLift_coe]
      refine (ENNReal.div_le_div_right (ell_bound hL β (by omega : m ≠ 0) _ _) _).trans ?_
      have he : 0 ≤ flowG L β := by linarith
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul he, ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (volumeMoment_lt_top hβ _).ne]
      generalize (ha.toFinset.card : N) = a
      generalize volumeMoment L β m = v
      by_cases hz : flowG L β = 0
      · linarith
      rw [mul_assoc, mul_comm a v, div_eq_mul_inv, ENNReal.mul_inv
        (Or.inl (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne he (Ne.symm hz))).ne')
        (Or.inl ENNReal.ofReal_ne_top),mul_left_comm]
      refine (mul_le_of_le_one_right zero_le (ENNReal.mul_inv_le_one _)).trans ?_
      rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < flowG L β), ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
    · simp [loss,finLift,hb,ha]
  · simp [loss,finLift,ha]

theorem sq_loss (hL : 1 ≤ L) (hβ : (β : N) < criticalIntensity L) (hG : 1/2 ≤ flowG L β)
    (i j m : ℕ) (hm : m = 1 ∨ m = 2) :
    E L β (fun A C => mk L β i j A C * ratio A C * loss L β m A C ^ 2) ≤
    E L β (fun A C => mk L β i (j+m-1) A C * Y L β A C * loss L β m A C) := by
  refine by_row hβ fun A hA => ?_
  let F (C : S) := if C.Finite then mk L β i j A C * loss L β m A C else ⊤
  have hf : Monotone F := by
    intro C D h
    by_cases hd : D.Finite
    · have hc := hd.subset h
      simp only [F,hc,hd,ite_true,mk,Z,loss,finLift_coe]
      simp only [finLift,hc,hd,↓reduceDIte,ell]
      refine mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left'
        (ENNReal.div_le_div_right (ENat.toENNReal_le.mpr (encard_le_encard h)) _) _))
        (ENNReal.div_le_div_right (tsum_le_tsum fun x => mul_le_mul' le_rfl
          (tsub_le_tsub_left (Auxiliary274.offMoment_anti (Finset.union_subset_union Finset.Subset.rfl
            (by simpa using h : hc.toFinset ⊆ hd.toFinset)) _ _) _)) _)
    · simp [F,hd]
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hg : 0 < flowG L β * chiReal L β :=
    mul_pos (by linarith) (chiReal_pos (by simpa using hβ))
  have ht (C : Finset X) : F C ≠ ⊤ := by
    simp only [F,Finset.finite_toSet,ite_true]
    refine ENNReal.mul_ne_top ?_ (ne_top_of_le_ne_top (by norm_num) (loss_le hL hβ hG (by omega) _ _))
    unfold mk Z
    apply ENNReal.mul_ne_top <;> apply ENNReal.pow_ne_top <;>
      exact ENNReal.div_ne_top (by simp) (ENNReal.ofReal_pos.mpr hz).ne'
  let K := (A.card : N) / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card)
  have ha := Finset.card_pos.mpr hA
  have hk : K ≠ ⊤ := ENNReal.div_ne_top (by simp) (ENNReal.ofReal_pos.mpr (by
    rw [Auxiliary274.vm_eq hβ m hm, ← mul_assoc]; positivity)).ne'
  have h := mul_le_mul_right (cov_bound hL hβ A m (by omega) F hf ht (by intro C hc; simp [F,hc])) K
  rw [← lintegral_const_mul' _ _ hk, ← lintegral_const_mul' _ _ hk] at h
  refine le_trans ?_ (h.trans ?_) <;> apply lintegral_mono_ae <;>
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω <;>
    rw [← ENNReal.tsum_mul_left] <;> refine tsum_le_tsum fun C => ?_
  · have cn : (C.val.encard : N) ≠ 0 := by
      obtain ⟨x,_,hx⟩ := C.property
      rw [hx]
      simpa using (show (cluster (closeAt A ω) x).Nonempty from ⟨x,mem_cluster_self _ _⟩).ne_empty
    have ct : (C.val.encard : N) ≠ ⊤ := by simpa using hω C
    have ci := ENNReal.mul_inv_cancel cn ct
    simp only [F,hω C,ite_true,ratio,loss,finLift_coe,K,show ((A:S).encard : N) = A.card by simp]
    simp only [finLift,hω C,↓reduceDIte,div_eq_mul_inv]
    apply le_of_eq
    conv_rhs => rw [← one_mul (_ * _), ← ci]
    ring
  · have a0 : (A.card : N) ≠ 0 := by positivity
    have g0 := (ENNReal.ofReal_pos.mpr hg).ne'
    have z0 := (ENNReal.ofReal_pos.mpr hz).ne'
    have ke : K = (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ *
        (ENNReal.ofReal (zetaReal L β))⁻¹ ^ (m-1) := by
      unfold K
      rw [Auxiliary274.vm_eq hβ m hm, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_mul hg.le, ENNReal.ofReal_pow hz.le,
        ← one_mul (A.card : N)]
      conv_lhs => rhs; rw [one_mul]
      rw [ENNReal.mul_div_mul_right _ _ a0 (by simp),one_div,ENNReal.mul_inv (Or.inl g0)
        (Or.inl ENNReal.ofReal_ne_top), ENNReal.inv_pow]
    rw [show (C.val.encard:N)^m = (C.val.encard:N)^(m-1) * (C.val.encard:N) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
    simp only [ke,F,hω C,ite_true,mk,Z,Y,show j+m-1 = j+(m-1) by omega,pow_add,
      div_eq_mul_inv,mul_pow]
    exact le_of_eq (by ring)

theorem mono {f g : S → S → N} (h : ∀ A B, f A B ≤ g A B) : E L β f ≤ E L β g :=
  ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on fun _ _ _ _ => h _ _) _
theorem add (hβ : (β : N) < criticalIntensity L) (f g : S → S → N) :
    E L β (fun A B => f A B + g A B) = E L β f + E L β g := by
  simp only [E,Auxiliary415.pairNum_add hβ f g,div_eq_mul_inv,add_mul]
theorem scale {c : N} (hc : c ≠ ⊤) (f : S → S → N) :
    E L β (fun A B => c * f A B) = c * E L β f := by
  simp only [E,Auxiliary415.pairNum_const_mul hc f,div_eq_mul_inv,mul_assoc]

theorem row_moment (hL : 1 ≤ L) (hβ : (β : N) < criticalIntensity L) (hg : 1/2 ≤ flowG L β) :
    volumeBiased L β (finLift fun A => (row L β A (Y L β) /
      ENNReal.ofReal (flowG L β * chiReal L β * A.card))^2) ≤
      2 * E L β (fun A B => Y L β A B ^ 2) := by
  have hx := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  have hG : 0 < flowG L β := by linarith
  let D := ENNReal.ofReal (flowG L β * chiReal L β)
  have d0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hx)).ne'
  let F (A B : S) := Y L β A B ^ 2
  have eq : den L β = D * susceptibility L β := by
    rw [den, sq, ← mul_assoc, ENNReal.ofReal_mul (mul_pos hG hx).le, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    simp only [D,chiReal_coe]
  unfold volumeBiased E
  rw [eq,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl d0) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc _ D⁻¹, ← mul_assoc,expose hβ,
    lintegral_comp_cluster_eq_tsum hβ (fun B => (B.encard:N) * finLift (fun A =>
      (row L β A (Y L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card))^2) B)]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [finLift_coe,show ((A:S).encard:N) = A.card by simp]
  have hh := Auxiliary301.sq_row_le L β D (ENNReal.ofReal (flowG L β * chiReal L β * A.card)) A
  rw [Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment, ENNReal.ofReal_mul (mul_pos hG hx).le,
    ENNReal.ofReal_natCast] at hh
  have ha : attachMoment L β A 1 / (D * A.card) ≤ 2 := by
    by_cases h : A.card = 0
    · simp [h,le_zero_iff.mp (show attachMoment L β A 1 ≤ 0 by simpa [h] using Auxiliary49.attachMoment_le hL β A 1)]
    rw [ENNReal.div_le_iff (mul_ne_zero d0 (by exact_mod_cast h))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
    refine (Auxiliary49.attachMoment_le hL β A 1).trans ?_
    rw [volumeMoment_one,mul_comm,← mul_assoc]
    apply mul_le_mul' _ le_rfl
    have hc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
      rw [chiReal_coe,ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    rw [hc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [ENNReal.ofReal_mul (mul_pos hG hx).le,ENNReal.ofReal_natCast]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hh.trans (mul_le_mul' ha le_rfl)))).trans ?_
  generalize percolationMeasure L β _ = p
  change p * (A.card * (2 * (row L β A F / (D * A.card)))) ≤ 2 * (p * row L β A F * D⁻¹)
  rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl d0) (Or.inl ENNReal.ofReal_ne_top)]
  apply le_trans _ (mul_le_of_le_one_right zero_le (ENNReal.mul_inv_le_one (A.card : N)))
  exact le_of_eq (by unfold D; ring)

abbrev sqTest (L : ℕ) (β : ℝ≥0) (i j m : ℕ) (A B : S) :=
  mk L β i j A B * ratio A B * loss L β m A B ^ 2

theorem products (hβ : (β : N) < criticalIntensity L) (i j m n : ℕ) {c : N}
    (h₁ : E L β (sqTest L β i j m) ≤ c) (h₂ : E L β (sqTest L β j i m) ≤ c)
    (h₃ : E L β (sqTest L β i j n) ≤ c) :
    E L β (fun A B => mk L β i j A B * loss L β m B A * loss L β n A B) ≤ c ∧
    E L β (fun A B => mk L β i j A B * ratio A B * loss L β m A B * loss L β n A B) ≤ c := by
  let F := sqTest L β j i m
  have hi (z : X) (A B : S) : F ((· + z) '' A) ((· + z) '' B) = F A B := by
    have e : loss L β m ((· + z) '' A) ((· + z) '' B) = loss L β m A B :=
      Auxiliary276.finLift2_image _ (Auxiliary276.loss_image_finset L β m _) z A B
    simp only [F,sqTest,ratio,mk,Z,(add_left_injective z).injOn.encard_image,e]
  have hswap : E L β (fun A B => F B A) ≤ c :=
    (congrArg (· / den L β) (Auxiliary83.contactIntegral_swap hβ F hi).symm).le.trans h₂
  have step (f g : S → S → N) (hf : E L β f ≤ c)
      (h : ∀ A B : S, A.Finite → B.Finite → A.Nonempty → B.Nonempty →
        2 * g A B ≤ f A B + sqTest L β i j n A B) : E L β g ≤ c := by
    rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2:N) ≠ 0) ENNReal.ofNat_ne_top,
      ← scale ENNReal.ofNat_ne_top g,two_mul c]
    refine le_trans ?_ (add_le_add hf h₃)
    rw [← add hβ]
    apply ENNReal.div_le_div_right
    refine Auxiliary83.contactIntegral_mono hβ (F := fun A B => 2 * g A B)
      (H := fun A B => f A B + sqTest L β i j n A B) ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hh B
    obtain ⟨_,⟨x,rfl⟩,_⟩ := B
    exact h _ _ (hh 0) (hh x) ⟨0,mem_cluster_self _ _⟩ ⟨x,mem_cluster_self _ _⟩
  constructor
  · apply step _ _ hswap
    intro A B a b u v
    obtain ⟨a₀,at'⟩ := Auxiliary276.encard_ne_of_finite_nonempty a u
    obtain ⟨b₀,bt⟩ := Auxiliary276.encard_ne_of_finite_nonempty b v
    simp only [F,sqTest,mk,mul_comm (Z L β B ^ j) (Z L β A ^ i)]
    exact Auxiliary276.pointwise_amgm _ _ _ _ _ a₀ at' b₀ bt
  · apply step _ _ h₁
    intro A B _ _ _ _
    have h := Auxiliary276.ennreal_amgm (loss L β m A B) (loss L β n A B) 1 one_ne_zero ENNReal.one_ne_top
    simp only [inv_one,one_mul] at h
    convert mul_le_mul_right h (mk L β i j A B * ratio A B) using 1
    · ring
    · unfold sqTest
      ring

end
end Z6.Auxiliary596
