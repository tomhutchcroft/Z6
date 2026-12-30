module
public import Mathlib
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.GeneratorAux
import Z6.Foundations.Rerooting

/-! # Separated triples in a free box -/

public section
open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary887
open Auxiliary839
noncomputable section

private abbrev tri := fun L ω A B => marks A B (contacts L ω)
private abbrev mixed (L : ℕ) (ω : Config) (U A B C : Set Site) (i j k : Fin 3) :=
  marks U B fun u v => if u i ∈ A ∧ u j ∈ A ∧ u k ∈ C then contacts L ω u v else 0
private theorem mixed_perm (L : ℕ) (ω : Config) (U A B C : Set Site) (e : Equiv.Perm (Fin 3)) :
    mixed L ω U A B C (e 0) (e 1) (e 2) = mixed L ω U A B C 0 1 2 := by
  let E (X : Set Site) := e.symm.arrowCongr (Equiv.refl X)
  unfold mixed marks
  conv_rhs => rw [← (E U).tsum_eq]
  refine tsum_congr fun u => ?_
  conv_rhs => rw [← (E B).tsum_eq]
  refine tsum_congr fun v => ?_
  have hs (u : Tuple) : sep ω (u ∘ e) ↔ sep ω u := e.injective_comp (fun i => cluster ω (u i))
  have hw (u v : Tuple) : weight L (u ∘ e) (v ∘ e) = weight L u v :=
    Equiv.prod_comp e (fun i => ENNReal.ofReal (interaction L (v i - u i)))
  have eq (u v : Tuple) : contacts L ω (u ∘ e) (v ∘ e) = contacts L ω u v := by
    simp only [contacts,hs,hw]
  exact congrArg (fun z : ℝ≥0∞ => if (u (e 0)).1 ∈ A ∧ (u (e 1)).1 ∈ A ∧ (u (e 2)).1 ∈ C then z else 0)
    (eq (fun i => u i) (fun i => v i)).symm

private theorem pure_eq (L : ℕ) (ω : Config) (U A B : Set Site) (h : A ⊆ U) :
    mixed L ω U A B A 0 1 2 = tri L ω A B := by
  let g (u : Fin 3 → A) (i : Fin 3) : U := ⟨u i,h (u i).2⟩
  have hg : Function.Injective g := fun u v he => funext fun i => Subtype.ext
    (congrArg (fun x : U => x.val) (congrFun he i))
  unfold mixed tri marks
  rw [← hg.tsum_eq (fun u hu => by
    have ha : ∀ i, (u i).1 ∈ A := by
      simp at hu
      intro i; fin_cases i; exact hu.1; exact hu.2.1; exact hu.2.2.1
    exact ⟨fun i => ⟨u i,ha i⟩,rfl⟩)]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  exact ite_eq_left ⟨(u 0).2,(u 1).2,(u 2).2⟩

-- Of the eight membership patterns, two are pure and the other six form two orbits.
private theorem split_tri (L : ℕ) (ω : Config) (A B C : Set Site) (hd : Disjoint A C) :
    tri L ω (A ∪ C) B = tri L ω A B + tri L ω C B +
      3 * mixed L ω (A ∪ C) A B C 0 1 2 + 3 * mixed L ω (A ∪ C) C B A 0 1 2 := by
  let U := A ∪ C
  let g (X Y : Set Site) := mixed L ω U X B Y
  have ext (X Y : Set Site) : 3 * g X Y 0 1 2 = g X Y 0 1 2 + g X Y 2 1 0 + g X Y 0 2 1 := by
    have e₁ : g X Y 2 1 0 = g X Y 0 1 2 := mixed_perm L ω U X B Y (Equiv.swap 0 2)
    have e₂ : g X Y 0 2 1 = g X Y 0 1 2 := mixed_perm L ω U X B Y (Equiv.swap 1 2)
    rw [e₁,e₂]; ring
  rw [← pure_eq L ω U A B subset_union_left, ← pure_eq L ω U C B subset_union_right,
    show 3 * mixed L ω (A ∪ C) A B C 0 1 2 = _ from ext A C, ext C A]
  simp only [tri,g,mixed,marks,← tsum_add]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  have hc (i) : (u i).1 ∈ C ↔ (u i).1 ∉ A :=
    ⟨fun h h' => Set.disjoint_left.mp hd h' h, fun h => (u i).2.resolve_left h⟩
  by_cases a : (u 0).1 ∈ A <;> by_cases b : (u 1).1 ∈ A <;> by_cases c : (u 2).1 ∈ A <;>
    simp only [hc,a,b,c,not_true_eq_false,not_false_eq_true,and_false,
      and_true,ite_true,ite_false,add_zero,zero_add]

private theorem src_eq (L : ℕ) (m : ℝ) (ω : Config) (A B C : Set Site) :
    sourceK L m ω A B C = cap m (A ∪ C) * cap m B *
      (mergeRate L A C * mixed L ω (A ∪ C) A B C 0 1 2) := by
  unfold sourceK testedSource mixed marks
  congr 1
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  rw [mergeRate,tsum_comm,← ENNReal.tsum_mul_right]
  refine tsum_congr fun s => ?_
  simp only [contacts,and_true,ite_and,mul_ite,mul_zero]

private theorem hh_symm (L : ℕ) (m : ℝ) (ω : Config) (A B : Set Site) :
    hhK L m ω A B = hhK L m ω B A := by
  unfold hhK marks
  rw [mul_comm (cap m A), tsum_comm]
  congr 1
  refine tsum_congr fun v => tsum_congr fun u => ?_
  simp only [contacts,and_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← Bridge.interaction_neg, neg_sub]

private theorem cap_mono (m : ℝ) (hm : 0 ≤ m) {A B : Set Site} (h : A ⊆ B) (hb : B.Finite) :
    cap m A ≤ cap m B := by
  have ht : (B.encard : ℝ≥0∞) ≠ ⊤ := by rw [hb.encard_eq_coe]; simp
  have hle := ENNReal.toReal_mono ht (ENat.toENNReal_le.mpr (encard_le_encard h))
  unfold cap
  gcongr

private theorem kernel_step (L : ℕ) (m : ℝ) (hm : 0 ≤ m) (ω : Config) (A B C : Set Site)
    (hd : Disjoint A C) (hf : (A ∪ C).Finite) :
    mergeRate L A C * hhK L m ω (A ∪ C) B =
      mergeRate L A C * (hhK L m ω A B + hhK L m ω C B) +
        (volK L m ω A B C + 3 * sourceK L m ω A B C) +
        (volK L m ω C B A + 3 * sourceK L m ω C B A) := by
  rw [src_eq,src_eq]
  unfold volK hhK
  rw [union_comm C A,← Auxiliary45.mergeRate_symm L A C,show marks (A ∪ C) B (contacts L ω) = _ from split_tri L ω A B C hd]
  have ha := tsub_add_cancel_of_le (cap_mono m hm subset_union_left hf)
  have hc := tsub_add_cancel_of_le (cap_mono m hm subset_union_right hf)
  unfold tri
  conv_lhs =>
    simp only [mul_add]
    lhs; lhs
    conv => lhs; rw [← ha]
    conv => rhs; rw [← hc]
  ring

section
variable {α : Type} [DecidableEq α]
private def pairs (F : α → α → ℝ) (π : Finset α) := ∑ p ∈ π.offDiag, F p.1 p.2
private def three (F : α → α → α → ℝ) (π : Finset α) :=
  pairs (fun A B => ∑ C ∈ (π.erase A).erase B, F A B C) π
omit [DecidableEq α] in
private theorem pairs_swap (F : α → α → ℝ) (π : Finset α) :
    pairs (fun a b => F b a) π = pairs F π := by
  exact Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (by simp [Finset.mem_offDiag]; grind) (by simp [Finset.mem_offDiag]; grind)
    (by simp) (by simp) (by intros; rfl)
private theorem pairs_eq {E : Type} [AddCommMonoid E] (F : α → α → E) (π : Finset α) :
    (∑ p ∈ π.offDiag, F p.1 p.2) = ∑ A ∈ π, ∑ B ∈ π.erase A, F A B := by
  rw [Finset.sum_sigma']
  exact Finset.sum_bij' (fun p _ => ⟨p.1,p.2⟩) (fun p _ => (p.1,p.2))
    (by simp [Finset.mem_offDiag]; grind) (by simp [Finset.mem_offDiag]; grind)
    (by simp) (by simp) (by intros; rfl)
private theorem three_swap (F : α → α → α → ℝ) (π : Finset α) :
    three (fun A B C => F A C B) π = three F π := by
  unfold three pairs
  rw [pairs_eq (fun A B => ∑ C ∈ (π.erase A).erase B, F A C B),pairs_eq (fun A B => ∑ C ∈ (π.erase A).erase B, F A B C)]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← pairs_eq (fun b c => F a c b),← pairs_eq (F a)]; exact pairs_swap (F a) (π.erase a)
private theorem insert_pairs (F : α → α → ℝ) (hs : ∀ A B, F A B = F B A)
    (π : Finset α) (A : α) (h : A ∉ π) :
    pairs F (insert A π) = pairs F π + 2 * ∑ B ∈ π, F A B := by
  unfold pairs
  rw [Finset.offDiag_insert h, Finset.sum_union,Finset.sum_union,
    Finset.sum_product,Finset.sum_product]
  · simp only [Finset.sum_singleton,← hs A]; ring
  all_goals simp only [Finset.disjoint_left,Finset.mem_union,Finset.mem_offDiag,
    Finset.mem_product,Finset.mem_singleton]; grind

-- Dropping the lost pair uses the nonnegativity of both its score and its merger rate.
private theorem generator_le (π : Finset α) (U : α → α → α)
    (F J : α → α → ℝ) (W : α → α → α → ℝ) (hs : ∀ A B, F A B = F B A)
    (hn : ∀ A B, 0 ≤ F A B) (hj : ∀ A B, 0 ≤ J A B)
    (hu : ∀ A ∈ π, ∀ C ∈ π, A ≠ C → U A C ∉ (π.erase A).erase C)
    (hk : ∀ A ∈ π, ∀ C ∈ π, A ≠ C → ∀ B, J A C * F (U A C) B =
      J A C * (F A B + F C B) + W A B C + W C B A) :
    (1 / 2 : ℝ) * pairs (fun A C => J A C *
      (pairs F (insert (U A C) ((π.erase A).erase C)) - pairs F π)) π ≤ 2 * three W π := by
  let R (A C : α) := ∑ B ∈ (π.erase A).erase C, W A B C
  have eq : pairs R π = three W π := three_swap W π
  have step (A C : α) (ha : A ∈ π) (hc : C ∈ π) (hne : A ≠ C) :
      J A C * (pairs F (insert (U A C) ((π.erase A).erase C)) - pairs F π) ≤
        2 * (R A C + R C A) := by
    let p := (π.erase A).erase C
    have hc' := Finset.mem_erase.mpr ⟨hne.symm,hc⟩
    have hi : π = insert A (insert C p) := by simp [p,Finset.insert_erase hc',ha]
    have he : pairs F π = pairs F p + 2 * (∑ B ∈ p, F C B) +
        2 * (F A C + ∑ B ∈ p, F A B) := by
      conv_lhs => rw [hi]
      rw [insert_pairs F hs _ _ (by simp [p,hne]),insert_pairs F hs _ _ (by simp [p]),
        Finset.sum_insert (by simp [p])]
    have hz := Finset.sum_congr (s₁ := p) rfl (fun B _ => hk A ha C hc hne B)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hz
    rw [he,insert_pairs F hs _ _ (hu A ha C hc hne)]
    unfold R
    rw [show (π.erase C).erase A = (π.erase A).erase C from Finset.erase_right_comm]
    unfold p at *
    linarith only [hz,mul_nonneg (hj A C) (hn A C)]
  have h := Finset.sum_le_sum (s := π.offDiag) (fun p hp => by
    obtain ⟨ha,hc,hn⟩ := Finset.mem_offDiag.mp hp
    exact step p.1 p.2 ha hc hn)
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2))
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  change 1/2 * (2 * (pairs R π + pairs (fun x y => R y x) π)) ≤ _
  rw [pairs_swap R,eq]; linarith
end

open Auxiliary2965 (size restrictedRate finiteWeight liftBond liftBond_injective window
  cluster_window_image finite_integral)
open Auxiliary27 (components partition classFinset blocks)
open PercLib.Probability.FiniteProfile (expectation force)

private abbrev Cfg (D : Finset Site) := Auxiliary27.Bond (↥D) → Bool
private abbrev project {D : Finset Site} (ω : Config) : Cfg D :=
  fun e => ω (liftBond (Equiv.refl D) e)
private def extend {D : Finset Site} (η : Cfg D) : Config :=
  fun e => if h : ∃ f, liftBond (Equiv.refl D) f = e then η h.choose else false

private theorem lift_range {D : Finset Site} (e : Bond) :
    (∃ f, liftBond (Equiv.refl D) f = e) ↔ ∀ x ∈ e.1, x ∈ D := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨⟨f,hf⟩, h⟩
      have heq := congrArg Subtype.val h
      change f.map (fun x : D => (x : Site)) = s(a,b) at heq
      change ∀ x ∈ s(a,b), x ∈ D
      rw [← heq]
      intro x hx
      obtain ⟨v,_,rfl⟩ := Sym2.mem_map.mp hx
      exact v.2
    · intro h
      have ha := h a (Sym2.mem_mk_left ..)
      have hb := h b (Sym2.mem_mk_right ..)
      have hd : ¬ (s(⟨a,ha⟩, ⟨b,hb⟩) : Sym2 D).IsDiag :=
        Sym2.mk_isDiag_iff.not.mpr (fun hh => he (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val hh)))
      exact ⟨⟨s(⟨a,ha⟩,⟨b,hb⟩),hd⟩,rfl⟩

private theorem extend_project (D : Finset Site) (ω : Config) :
    extend (project (D := D) ω) = cut D ω := by
  funext e
  unfold extend cut
  by_cases h : ∃ f, liftBond (Equiv.refl D) f = e
  · rw [dite_eq_left h]
    have hh := (lift_range e).mp h
    simp only [Finset.mem_coe] at hh ⊢
    rw [ite_eq_left hh]
    exact congrArg ω h.choose_spec
  · rw [dite_eq_right h]
    have hh := mt (lift_range e).mpr h
    simp only [Finset.mem_coe, ite_eq_right hh]

private abbrev blockSet {D : Finset Site} (A : Finset (↥D)) : Set Site :=
  Subtype.val '' (A : Set (↥D))

private theorem blockSet_injective (D : Finset Site) :
    Function.Injective (blockSet (D := D)) := by
  intro A B h
  ext x
  change x ∈ (A : Set (↥D)) ↔ x ∈ (B : Set (↥D))
  exact (Subtype.val_injective.mem_set_image).symm.trans
    ((congrArg (fun S : Set Site => (x : Site) ∈ S) h).to_iff.trans Subtype.val_injective.mem_set_image)

private theorem cluster_class (D : Finset Site) (ω : Config) (x : D) :
    cluster (cut D ω) x = blockSet (classFinset (components (project ω)) x) := by
  change cluster (window D ω) ((Equiv.refl D) x : Site) = _
  rw [cluster_window_image (Equiv.refl D) ω x]
  apply congrArg (Set.image (fun v : D => (v : Site)))
  exact Set.ext fun y => (Auxiliary27.mem_classFinset (components (project (D := D) ω)) x y).symm

private theorem mem_blocks {V : Type*} [Fintype V] (π : Setoid V) (B : Finset V) :
    B ∈ blocks π ↔ ∃ x, classFinset π x = B := by
  classical
  simp [blocks]

private theorem labels (D : Finset Site) (ω : Config) (P : Set Site → Prop)
    (F : Set Site → ℝ≥0∞) :
    (∑' B : {B : Set Site // B ∈ clusters (cut D ω) ∧ P B ∧ B ⊆ (D : Set Site)}, F B) =
      ∑ B ∈ (partition (project (D := D) ω)).filter (fun B => P (blockSet B)), F (blockSet B) := by
  classical
  let Q := (partition (project (D := D) ω)).filter (fun B => P (blockSet B))
  let R := {B : Set Site | B ∈ clusters (cut D ω) ∧ P B ∧ B ⊆ (D : Set Site)}
  have he (B : Finset (↥D)) : B ∈ Q → blockSet B ∈ R := by
    intro hB
    obtain ⟨hB,hp⟩ := Finset.mem_filter.mp hB
    rw [Auxiliary27.partition_eq_blocks] at hB
    obtain ⟨x,rfl⟩ := (mem_blocks _ _).mp hB
    exact ⟨⟨x, cluster_class D ω x⟩,hp,fun y ⟨z,_,hz⟩ => hz ▸ z.2⟩
  let f (B : Q) : R := ⟨blockSet B.1, he B.1 B.2⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun B C h => Subtype.ext (blockSet_injective D (congrArg Subtype.val h))
    · rintro ⟨B,⟨x,rfl⟩,hp,hs⟩
      have hx : x ∈ D := hs (mem_cluster_self _ _)
      refine ⟨⟨classFinset (components (project ω)) ⟨x,hx⟩, ?_⟩, Subtype.ext (cluster_class D ω ⟨x,hx⟩).symm⟩
      apply Finset.mem_filter.mpr
      constructor
      · rw [Auxiliary27.partition_eq_blocks]
        exact (mem_blocks _ _).mpr ⟨⟨x,hx⟩,rfl⟩
      · exact (cluster_class D ω ⟨x,hx⟩) ▸ hp
  change (∑' B : R, F B.1) = ∑ B ∈ Q, F (blockSet B)
  exact ((Equiv.ofBijective f hf).tsum_eq (fun B : R => F B.1)).symm.trans
    ((tsum_fintype _).trans (Finset.sum_attach Q (fun B => F (blockSet B))))

private theorem blockSet_size {D : Finset Site} (A : Finset (↥D)) :
    size (blockSet A) = A.card := by
  simp [size, Subtype.val_injective.encard_image]

-- The sum over roots counts each block once after division by its cardinality.
private theorem sum_classes {V : Type*} [Fintype V] (π : Setoid V)
    (f : Finset V → ℝ≥0∞) :
    (∑ x, f (classFinset π x) / (classFinset π x).card) = ∑ A ∈ blocks π, f A := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := classFinset π)
    (t := blocks π) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
  have he : Finset.univ.filter (fun y => classFinset π y = classFinset π x) = classFinset π x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Auxiliary27.classFinset_eq_iff, Auxiliary27.mem_classFinset]
    exact ⟨π.iseqv.symm,π.iseqv.symm⟩
  calc
    _ = ∑ _ ∈ classFinset π x, f (classFinset π x) / (classFinset π x).card := by
      refine Finset.sum_congr he fun y hy => ?_
      have hy' := (Auxiliary27.classFinset_eq_iff π y x).mpr (π.iseqv.symm ((Auxiliary27.mem_classFinset π x y).mp hy))
      rw [hy']
    _ = _ := by
      have hc : 0 < (classFinset π x).card := Finset.card_pos.mpr ⟨x,(Auxiliary27.mem_classFinset _ _ _).mpr (π.iseqv.refl x)⟩
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm, ENNReal.mul_div_cancel_right]
      · exact_mod_cast hc.ne'
      · exact ENNReal.natCast_ne_top _

private theorem total_pair (D : Finset Site) (ω σ : Config)
    (F : Config → Set Site → Set Site → ℝ≥0∞) :
    (∑ x ∈ D, pairSum D ω (cut D σ) x F) =
      ∑ A ∈ partition (project (D := D) σ),
        ∑ B ∈ (partition (project (D := D) σ)).erase A, F ω (blockSet A) (blockSet B) := by
  classical
  let P := partition (project (D := D) σ)
  let f (A : Finset (↥D)) := ∑ B ∈ P.erase A, F ω (blockSet A) (blockSet B)
  rw [← Finset.sum_coe_sort]
  have he (x : D) : pairSum D ω (cut D σ) x F =
      f (classFinset (components (project σ)) x) / (classFinset (components (project σ)) x).card := by
    unfold pairSum
    dsimp only
    rw [cluster_class, blockSet_size, labels]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext B
    simp [P, (blockSet_injective D).ne_iff, and_comm]
  simp_rw [he]
  rw [sum_classes, ← Auxiliary27.partition_eq_blocks]

private theorem total_three (D : Finset Site) (ω σ : Config)
    (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞) :
    (∑ x ∈ D, threeSum D ω (cut D σ) x F) =
      ∑ A ∈ partition (project (D := D) σ),
        ∑ B ∈ (partition (project (D := D) σ)).erase A,
          ∑ C ∈ ((partition (project (D := D) σ)).erase A).erase B,
            F ω (blockSet A) (blockSet B) (blockSet C) := by
  classical
  let G (ω : Config) (A B : Set Site) :=
    ∑' C : {C : Set Site // C ∈ clusters (cut D σ) ∧ C ≠ A ∧ C ≠ B ∧ C ⊆ (D : Set Site)}, F ω A B C
  change (∑ x ∈ D, pairSum D ω (cut D σ) x G) = _
  rw [total_pair]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  unfold G
  let e := Equiv.subtypeEquivProp (funext fun C : Set Site =>
    propext (and_assoc (a := C ≠ blockSet A) (b := C ≠ blockSet B)
      (c := C ⊆ (D : Set Site))).symm |> congrArg (fun p => C ∈ clusters (cut D σ) ∧ p))
  refine (e.tsum_eq (fun C => F ω (blockSet A) (blockSet B) C.1)).trans ?_
  change (∑' C : {C : Set Site // C ∈ clusters (cut D σ) ∧ (C ≠ blockSet A ∧ C ≠ blockSet B) ∧ C ⊆ (D : Set Site)}, _) = _
  rw [labels D σ (fun C => C ≠ blockSet A ∧ C ≠ blockSet B)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext C
  simp [(blockSet_injective D).ne_iff, and_left_comm, and_comm, and_assoc]

private abbrev unionCfg {D : Finset Site} (a b : Cfg D) : Cfg D := fun e => a e || b e

private theorem measure_project {D : Finset Site} :
    Measurable (project (D := D)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem profile_mass (D : Finset Site) (L : ℕ) (b : ℝ≥0) (η : Cfg D) :
    ((percolationMeasure L b).map (project (D := D))).real {η} =
      finiteWeight (restrictedRate L (Equiv.refl D)) b η := by
  classical
  let F : Cfg D → ℝ≥0∞ := ({η} : Set (Cfg D)).indicator 1
  have hm : Measurable F := measurable_const.indicator (measurableSet_singleton _)
  have h := finite_integral L D (Equiv.refl D) b F (fun a => by
    unfold F Set.indicator
    split <;> simp)
  change (∫⁻ ω, F (project ω) ∂percolationMeasure L b).toReal = _ at h
  rw [← lintegral_map hm measure_project] at h
  rw [show (∫⁻ a : Cfg D, F a ∂(percolationMeasure L b).map project) = _ from
    lintegral_indicator_one (measurableSet_singleton η)] at h
  have hF (a : Cfg D) : (F a).toReal = if a = η then 1 else 0 := by
    by_cases ha : a = η <;> simp only [F,Set.indicator,Set.mem_singleton_iff,ha,ite_true,ite_false,
      Pi.one_apply,ENNReal.toReal_one,ENNReal.toReal_zero]
  simpa only [hF, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, measureReal_def] using h

private theorem profile_prob (D : Finset Site) (L : ℕ) (b : ℝ≥0) (η : Cfg D) :
    0 ≤ finiteWeight (restrictedRate L (Equiv.refl D)) b η := by
  rw [← profile_mass]
  exact ENNReal.toReal_nonneg

private theorem profile_integral (D : Finset Site) (L : ℕ) (y b : ℝ≥0)
    (F : Cfg D → Cfg D → ℝ≥0∞) (hF : ∀ η ξ, F η ξ ≠ ⊤) :
    let w := finiteWeight (restrictedRate L (Equiv.refl D))
    let v := ∫⁻ p : ClockPair, F (project p.1) (project p.2) ∂joint L y b
    v < ⊤ ∧ v.toReal = ∑ η, w y η * ∑ ξ, w (b - y : ℝ≥0) ξ * (F η ξ).toReal := by
  classical
  dsimp only
  let μ := (percolationMeasure L y).map (project (D := D))
  let ν := (percolationMeasure L (b-y)).map (project (D := D))
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measure_project.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measure_project.aemeasurable).mpr inferInstance
  let Aux11CfgFintype : Fintype (Cfg D) := inferInstanceAs (Fintype (Auxiliary27.Bond (↥D) → Bool))
  let f : Cfg D × Cfg D → ℝ≥0∞ := fun p => F p.1 p.2
  have he : (∫⁻ p : ClockPair, F (project p.1) (project p.2) ∂joint L y b) =
      ∑ p : Cfg D × Cfg D, f p * (μ.prod ν) {p} := by
    rw [← lintegral_fintype (μ := μ.prod ν) f]
    have hm : Measurable f := Measurable.of_discrete
    rw [show μ.prod ν = (joint L y b).map (Prod.map project project) from
      Measure.map_prod_map _ _ measure_project measure_project, lintegral_map hm
      (measure_project.prodMap measure_project)]
    rfl
  have hne (p : Cfg D × Cfg D) : f p * (μ.prod ν) {p} ≠ ⊤ :=
    ENNReal.mul_ne_top (hF _ _) (measure_ne_top _ _)
  rw [he, ENNReal.toReal_sum (fun p _ => hne p)]
  refine ⟨(ENNReal.sum_ne_top.mpr fun p _ => hne p).lt_top,?_⟩
  simp_rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  change (F a c).toReal * (μ.real {a} * ν.real {c}) = _
  rw [show μ.real {a} = _ from profile_mass D L y a,
    show ν.real {c} = _ from profile_mass D L (b-y) c]
  ring

private abbrev boxAverageAt (D : Finset Site) (L : ℕ) (y b : ℝ≥0) (r : Row) :=
  (∑ x ∈ D, rooted L y b r D x) / (D.card : ℝ≥0∞)

private theorem average_eq (D : Finset Site) (hD : D.Nonempty) (L : ℕ) (y b : ℝ≥0) (r : Row)
    (F : Cfg D → Cfg D → ℝ≥0∞) (hF : ∀ η ξ, F η ξ ≠ ⊤)
    (he : ∀ p : ClockPair, (∑ x ∈ D, r D (cut D p.1) (cut D (late p)) x) =
      F (project p.1) (project p.2)) :
    let w := finiteWeight (restrictedRate L (Equiv.refl D))
    boxAverageAt D L y b r < ⊤ ∧ (boxAverageAt D L y b r).toReal =
      (∑ η, w y η * ∑ ξ, w (b - y : ℝ≥0) ξ * (F η ξ).toReal) / (D.card : ℝ) := by
  classical
  have hm (x : Site) : Measurable (fun p : ClockPair => r D (cut D p.1) (cut D (late p)) x) := by
    rw [show (fun p : ClockPair => r D (cut D p.1) (cut D (late p)) x) =
      (fun q : Cfg D × Cfg D => r D (extend q.1) (extend (unionCfg q.1 q.2)) x) ∘
        Prod.map project project by
      funext p
      simp only [Function.comp_apply, Prod.map, show unionCfg (project (D := D) p.1) (project p.2) =
        project (late p) from rfl, extend_project]]
    exact Measurable.of_discrete.comp (measure_project.prodMap measure_project)
  obtain ⟨hv,hh⟩ := profile_integral D L y b F hF
  have hid : (∑ x ∈ D, rooted L y b r D x) =
      ∫⁻ p : ClockPair, F (project p.1) (project p.2) ∂joint L y b := by
    unfold rooted
    rw [← lintegral_finsetSum _ (fun x _ => hm x)]
    exact lintegral_congr he
  unfold boxAverageAt
  rw [hid, ENNReal.toReal_div, ENNReal.toReal_natCast, hh]
  exact ⟨ENNReal.div_lt_top hv.ne (by exact_mod_cast hD.card_pos.ne'),rfl⟩

private theorem blockSet_finite {D : Finset Site} (A : Finset (↥D)) :
    (blockSet A).Finite := A.finite_toSet.image _

private theorem blockSet_union {D : Finset Site} (A C : Finset (↥D)) :
    blockSet (A ∪ C) = blockSet A ∪ blockSet C := by
  exact (congrArg (Set.image (Subtype.val : D → Site)) (Finset.coe_union A C)).trans (Set.image_union ..)

private theorem tsum_blockSet {D : Finset Site} (A : Finset (↥D)) (f : Site → ℝ≥0∞) :
    (∑' a : blockSet A, f a) = ∑ a ∈ A, f (a : Site) := by
  let e := Equiv.Set.image Subtype.val (A : Set (↥D)) Subtype.val_injective
  have he : (∑' a : blockSet A, f a.1) = ∑' a : A, f a.1.1 :=
    (e.tsum_eq (fun a : blockSet A => f a.1)).symm
  exact he.trans ((tsum_fintype (fun a : A => f a.1.1)).trans (Finset.sum_coe_sort A (fun a : D => f a.1)))

private theorem mergeRate_block {D : Finset Site} (L : ℕ) (A C : Finset (↥D)) :
    mergeRate L (blockSet A) (blockSet C) =
      ENNReal.ofReal (∑ a ∈ A, ∑ c ∈ C, restrictedRate L (Equiv.refl D) s(a,c)) := by
  classical
  have hR (a c : D) : restrictedRate L (Equiv.refl D) s(a,c) = interaction L ((c : Site) - a) := by
    rw [restrictedRate,Sym2.map_mk,Bridge.coe_boxKernel_mk]
    rfl
  simp_rw [hR]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun c _ => Bridge.interaction_nonneg L _)]
  unfold mergeRate
  exact (tsum_blockSet A (fun a => ∑' c : blockSet C, ENNReal.ofReal (interaction L (c.1 - a)))).trans
    (Finset.sum_congr rfl fun a _ =>
      (tsum_blockSet C (fun c => ENNReal.ofReal (interaction L (c - (a : Site))))).trans
        (ENNReal.ofReal_sum_of_nonneg (fun c _ => Bridge.interaction_nonneg L _)).symm)

private theorem mergeRate_finite {L : ℕ} {A C : Set Site} (hA : A.Finite) (hC : C.Finite) :
    mergeRate L A C ≠ ⊤ := by
  let Aux11FintypeA := hA.fintype
  let Aux11FintypeC := hC.fintype
  simp only [mergeRate,tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun c _ => ENNReal.ofReal_ne_top

private theorem pairK_finite {L : ℕ} {m : ℝ} (hm : 0 ≤ m) (ω : Config)
    {A B : Set Site} (hA : A.Finite) (hB : B.Finite) : hhK L m ω A B ≠ ⊤ := by
  have h := mul_le_mul' (mul_le_mul' (cap_le m hm A) (cap_le m hm B)) (Auxiliary243.tri_le L ω A B)
  exact ((show hhK L m ω A B ≤ _ from h).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ((ENNReal.pow_ne_top (mergeRate_finite hA hB)).lt_top))).ne

private theorem volK_finite {L : ℕ} {m : ℝ} (hm : 0 ≤ m) (ω : Config)
    {A B C : Set Site} (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) : volK L m ω A B C ≠ ⊤ := by
  have hh := (tsub_le_self (a := cap m (A ∪ C)) (b := cap m A)).trans (cap_le m hm _)
  have he := mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl (mergeRate L A C)) hh)
    (cap_le m hm B)) (Auxiliary243.tri_le L ω A B)
  exact ((show volK L m ω A B C ≤ _ from he).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (mergeRate_finite hA hC).lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) ((ENNReal.pow_ne_top (mergeRate_finite hA hB)).lt_top))).ne

private theorem srcK_finite {L : ℕ} {m : ℝ} (hm : 0 ≤ m) (ω : Config)
    {A B C : Set Site} (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) : sourceK L m ω A B C ≠ ⊤ := by
  apply ((source_bound_K L m hm ω A B C).trans_lt ?_).ne
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (mergeRate_finite hA hC).lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_ne_top (mergeRate_finite hA hB)).lt_top (mergeRate_finite hC hB).lt_top))

private theorem blocks_disjoint {V : Type*} [Fintype V] (π : Setoid V) {A C : Finset V}
    (hA : A ∈ blocks π) (hC : C ∈ blocks π) (hne : A ≠ C) :
    Disjoint (A : Set V) (C : Set V) := by
  obtain ⟨x,rfl⟩ := (mem_blocks π A).mp hA
  obtain ⟨y,rfl⟩ := (mem_blocks π C).mp hC
  exact Set.disjoint_left.mpr fun z hz hz' => hne ((Auxiliary27.classFinset_eq_iff π x y).mpr
    (π.iseqv.trans ((Auxiliary27.mem_classFinset π x z).mp hz) (π.iseqv.symm ((Auxiliary27.mem_classFinset π y z).mp hz'))))

private theorem append_block {V : Type*} [Fintype V] [DecidableEq V] (π : Setoid V)
    {A C : Finset V} (hA : A ∈ blocks π) :
    A ∪ C ∉ ((blocks π).erase A).erase C := by
  intro hu
  obtain ⟨hne',hne'',hu⟩ := Finset.mem_erase.mp hu |>.imp_right Finset.mem_erase.mp
  obtain ⟨x,rfl⟩ := (mem_blocks π A).mp hA
  have hx : x ∈ classFinset π x := (Auxiliary27.mem_classFinset _ _ _).mpr (π.iseqv.refl x)
  have hx' : x ∈ (classFinset π x ∪ C : Finset V) := Finset.mem_union_left _ hx
  exact Set.disjoint_left.mp (blocks_disjoint π hu ((mem_blocks π _).mpr ⟨x,rfl⟩) hne'') hx' hx

private theorem force_union {D : Finset Site} (η ξ : Cfg D) (e : Auxiliary27.Bond (↥D)) :
    unionCfg η (force e true ξ) = force e true (unionCfg η ξ) := by
  funext f
  by_cases h : f = e <;> simp [unionCfg,force,h]

private theorem weight_expectation {D : Finset Site} (J : Sym2 (↥D) → ℝ) (t : ℝ) (g : Cfg D → ℝ) :
    expectation (fun e => 1 - Real.exp (-t * J e.1)) g =
      ∑ ξ, finiteWeight J t ξ * g ξ := by
  classical
  unfold expectation
  refine Finset.sum_congr (by ext ξ; simp) fun ξ _ => ?_
  rw [mul_comm]
  congr 1
  unfold finiteWeight PercLib.Probability.FiniteProfile.weight
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : ξ e = true <;> simp [he,neg_mul]

private abbrev W {D : Finset Site} (J : Sym2 (↥D) → ℝ) (A C : Finset (↥D)) :=
  ∑ a ∈ A, ∑ c ∈ C, J s(a,c)

-- Keep the first configuration fixed and differentiate only the increment law.
private theorem mixed_deriv (D : Finset Site) (J : Sym2 (↥D) → ℝ) (y b : ℝ)
    (g : Cfg D → Finset (Finset (↥D)) → ℝ) :
    HasDerivAt
      (fun t => ∑ η, finiteWeight J y η * ∑ ξ, finiteWeight J (t-y) ξ * g η (partition (unionCfg η ξ)))
      (∑ η, finiteWeight J y η * ∑ ξ, finiteWeight J (b-y) ξ *
        ((1/2 : ℝ) * pairs (fun A C => W J A C *
          (g η (insert (A ∪ C) (((partition (unionCfg η ξ)).erase A).erase C)) -
            g η (partition (unionCfg η ξ)))) (partition (unionCfg η ξ)))) b := by
  classical
  refine HasDerivAt.fun_sum fun η _ => ?_
  have hd := (Auxiliary27.expectation_opening_deriv (fun e : Auxiliary27.Bond (↥D) => J e.1) (b-y)
    (fun ξ => g η (partition (unionCfg η ξ)))).comp b ((hasDerivAt_id' b).sub_const y)
  simp only [mul_one] at hd
  simp_rw [weight_expectation,force_union] at hd
  have hg (ξ : Cfg D) := Auxiliary27.opening_sum_eq_block_generator J (g η) (unionCfg η ξ)
  simp_rw [hg] at hd
  exact hd.const_mul _

private abbrev pairScore {D : Finset Site} (F : Set Site → Set Site → ℝ≥0∞)
    (π : Finset (Finset (↥D))) :=
  ∑ A ∈ π, ∑ B ∈ π.erase A, F (blockSet A) (blockSet B)

private abbrev tripleScore {D : Finset Site} (F : Set Site → Set Site → Set Site → ℝ≥0∞)
    (π : Finset (Finset (↥D))) :=
  ∑ A ∈ π, ∑ B ∈ π.erase A, ∑ C ∈ (π.erase A).erase B, F (blockSet A) (blockSet B) (blockSet C)

private theorem pairScore_real {D : Finset Site} (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B : Finset (↥D), F (blockSet A) (blockSet B) ≠ ⊤) (π : Finset (Finset (↥D))) :
    (pairScore F π).toReal = pairs (fun A B => (F (blockSet A) (blockSet B)).toReal) π := by
  unfold pairScore pairs
  rw [pairs_eq (fun A B : Finset (↥D) => (F (blockSet A) (blockSet B)).toReal),
    ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => hF _ _)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => hF _ _

private theorem tripleScore_real {D : Finset Site} (F : Set Site → Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B C : Finset (↥D), F (blockSet A) (blockSet B) (blockSet C) ≠ ⊤)
    (π : Finset (Finset (↥D))) :
    (tripleScore F π).toReal = three (fun A B C => (F (blockSet A) (blockSet B) (blockSet C)).toReal) π := by
  unfold tripleScore three pairs
  rw [pairs_eq (fun A B : Finset (↥D) => ∑ C ∈ (π.erase A).erase B,
    (F (blockSet A) (blockSet B) (blockSet C)).toReal)]
  have h₁ (A B : Finset (↥D)) :
      (∑ C ∈ (π.erase A).erase B, F (blockSet A) (blockSet B) (blockSet C)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun C _ => hF A B C
  have h₂ (A : Finset (↥D)) :
      (∑ B ∈ π.erase A, ∑ C ∈ (π.erase A).erase B,
        F (blockSet A) (blockSet B) (blockSet C)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun B _ => h₁ A B
  rw [ENNReal.toReal_sum (fun A _ => h₂ A)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [ENNReal.toReal_sum (fun B _ => h₁ A B)]
  exact Finset.sum_congr rfl fun B _ => ENNReal.toReal_sum fun C _ => hF A B C

private theorem kernel_step_real (L : ℕ) (m : ℝ) (hm : 0 ≤ m) (ω : Config)
    (A B C : Set Site) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) (hd : Disjoint A C) :
    (mergeRate L A C).toReal * (hhK L m ω (A ∪ C) B).toReal =
      (mergeRate L A C).toReal * ((hhK L m ω A B).toReal + (hhK L m ω C B).toReal) +
      ((volK L m ω A B C).toReal + 3 * (sourceK L m ω A B C).toReal) +
      ((volK L m ω C B A).toReal + 3 * (sourceK L m ω C B A).toReal) := by
  have hK := kernel_step L m hm ω A B C hd (hA.union hC)
  have ha := pairK_finite (L := L) hm ω hA hB
  have hc := pairK_finite (L := L) hm ω hC hB
  have hv := volK_finite (L := L) hm ω hA hB hC
  have hw := volK_finite (L := L) hm ω hC hB hA
  have hs := srcK_finite (L := L) hm ω hA hB hC
  have ht := srcK_finite (L := L) hm ω hC hB hA
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by simp
  have hleft := ENNReal.mul_ne_top (mergeRate_finite (L := L) hA hC) (ENNReal.add_ne_top.mpr ⟨ha,hc⟩)
  have h1 := ENNReal.add_ne_top.mpr ⟨hv, ENNReal.mul_ne_top h3 hs⟩
  have h2 := ENNReal.add_ne_top.mpr ⟨hw, ENNReal.mul_ne_top h3 ht⟩
  have h := congrArg ENNReal.toReal hK
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hleft,h1⟩) h2,
    ENNReal.toReal_add hleft h1, ENNReal.toReal_add hv (ENNReal.mul_ne_top h3 hs),
    ENNReal.toReal_add hw (ENNReal.mul_ne_top h3 ht)] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add ha hc, ENNReal.toReal_ofNat] using h

private theorem block_rate_nonneg {D : Finset Site} (L : ℕ) (A C : Finset (↥D)) :
    0 ≤ W (restrictedRate L (Equiv.refl D)) A C := by
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by
    rw [restrictedRate,Sym2.map_mk,Bridge.coe_boxKernel_mk]
    exact Bridge.interaction_nonneg L _

private theorem generator_score_le {D : Finset Site} (L : ℕ) (m : ℝ) (hm : 0 ≤ m)
    (ω : Config) (ξ : Cfg D) :
    let π : Finset (Finset (↥D)) := partition ξ
    let J : Finset (↥D) → Finset (↥D) → ℝ := W (restrictedRate L (Equiv.refl D))
    let F : Finset (↥D) → Finset (↥D) → ℝ :=
      fun A B => (hhK L m ω (blockSet A) (blockSet B)).toReal
    (1/2 : ℝ) * pairs (fun A C => J A C *
      (pairs F (insert (A ∪ C) ((π.erase A).erase C)) - pairs F π)) π ≤
      2 * (tripleScore (D := D) (volK L m ω) π).toReal + 6 * (tripleScore (D := D) (sourceK L m ω) π).toReal := by
  classical
  intro π J F
  let V (A B C : Finset (↥D)) := (volK L m ω (blockSet A) (blockSet B) (blockSet C)).toReal
  let S (A B C : Finset (↥D)) := (sourceK L m ω (blockSet A) (blockSet B) (blockSet C)).toReal
  have hv (A B C : Finset (↥D)) := volK_finite (L := L) hm ω (blockSet_finite A) (blockSet_finite B) (blockSet_finite C)
  have hs (A B C : Finset (↥D)) := srcK_finite (L := L) hm ω (blockSet_finite A) (blockSet_finite B) (blockSet_finite C)
  rw [tripleScore_real _ hv, tripleScore_real _ hs]
  change _ ≤ 2 * three V π + 6 * three S π
  have he : three (fun A B C => V A B C + 3 * S A B C) π = three V π + 3 * three S π := by
    simp only [three,pairs,Finset.sum_add_distrib,Finset.mul_sum]
  rw [show 2 * three V π + 6 * three S π =
    2 * three (fun A B C => V A B C + 3 * S A B C) π by rw [he]; ring]
  have hu (A : Finset (↥D)) (hA : A ∈ π) (C : Finset (↥D)) :
      A ∪ C ∉ (π.erase A).erase C := by
    dsimp only [π] at hA ⊢
    rw [Auxiliary27.partition_eq_blocks] at hA ⊢
    exact append_block _ hA
  have hk (A : Finset (↥D)) (hA : A ∈ π) (C : Finset (↥D)) (hC : C ∈ π) (hne : A ≠ C)
      (B : Finset (↥D)) :
      J A C * F (A ∪ C) B = J A C * (F A B + F C B) +
        (V A B C + 3 * S A B C) + (V C B A + 3 * S C B A) := by
    dsimp only [π] at hA hC
    rw [Auxiliary27.partition_eq_blocks] at hA hC
    have hd : Disjoint (blockSet A) (blockSet C) :=
      (blocks_disjoint _ hA hC hne).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
    have h := kernel_step_real L m hm ω _ _ _
      (blockSet_finite A) (blockSet_finite B) (blockSet_finite C) hd
    rw [mergeRate_block, ENNReal.toReal_ofReal (block_rate_nonneg L A C), ← blockSet_union] at h
    exact h
  exact generator_le π (· ∪ ·) F J (fun A B C => V A B C + 3 * S A B C)
    (fun A B => congrArg ENNReal.toReal (hh_symm L m ω (blockSet A) (blockSet B)))
    (fun _ _ => ENNReal.toReal_nonneg) (block_rate_nonneg L)
    (fun A hA C _ _ => hu A hA C) hk

/-- Free-box generator bound for fixed cap and starting intensity. -/
private theorem free_box (D : Finset Site) (hD : D.Nonempty) (L : ℕ) (m : ℝ) (hm : 0 ≤ m)
    (y b : ℝ≥0) (hyb : y ≤ b) :
    let H := boxAverageAt D L y b (pairR L m)
    let V := boxAverageAt D L y b (volR L m)
    let S := 6 * boxAverageAt D L y b (srcR L m)
    let g (t : ℝ) := (boxAverageAt D L y t.toNNReal (pairR L m)).toReal
    DifferentiableWithinAt ℝ g (Ici (y : ℝ)) b ∧ H < ⊤ ∧ V < ⊤ ∧ S < ⊤ ∧
      derivWithin g (Ici (y : ℝ)) b ≤ 2 * V.toReal + S.toReal := by
  classical
  dsimp only
  let J := restrictedRate L (Equiv.refl D)
  let π (a c : Cfg D) := partition (unionCfg a c)
  let F (a c : Cfg D) := pairScore (hhK L m (extend a)) (π a c)
  let V (a c : Cfg D) := tripleScore (volK L m (extend a)) (π a c)
  let S (a c : Cfg D) := tripleScore (sourceK L m (extend a)) (π a c)
  have hf (a : Cfg D) (A B : Finset (↥D)) := pairK_finite (L := L) hm (extend a)
    (blockSet_finite A) (blockSet_finite B)
  have hv (a : Cfg D) (A B C : Finset (↥D)) := volK_finite (L := L) hm (extend a)
    (blockSet_finite A) (blockSet_finite B) (blockSet_finite C)
  have hs (a : Cfg D) (A B C : Finset (↥D)) := srcK_finite (L := L) hm (extend a)
    (blockSet_finite A) (blockSet_finite B) (blockSet_finite C)
  have hh (t : ℝ≥0) := average_eq D hD L y t (pairR L m) F
    (fun a c => ENNReal.sum_ne_top.mpr fun A _ => ENNReal.sum_ne_top.mpr fun B _ => hf a A B)
    (fun p => by
      rw [show cut D p.1 = extend (project p.1) from (extend_project D p.1).symm]
      exact total_pair D _ (late p) (hhK L m))
  have hV := average_eq D hD L y b (volR L m) V
    (fun a c => ENNReal.sum_ne_top.mpr fun A _ => ENNReal.sum_ne_top.mpr fun B _ =>
      ENNReal.sum_ne_top.mpr fun C _ => hv a A B C)
    (fun p => by
      rw [show cut D p.1 = extend (project p.1) from (extend_project D p.1).symm]
      exact total_three D _ (late p) (volK L m))
  have hS := average_eq D hD L y b (srcR L m) S
    (fun a c => ENNReal.sum_ne_top.mpr fun A _ => ENNReal.sum_ne_top.mpr fun B _ =>
      ENNReal.sum_ne_top.mpr fun C _ => hs a A B C)
    (fun p => by
      rw [show cut D p.1 = extend (project p.1) from (extend_project D p.1).symm]
      exact total_three D _ (late p) (sourceK L m))
  let g (a : Cfg D) := pairs (fun A B : Finset (↥D) => (hhK L m (extend a) (blockSet A) (blockSet B)).toReal)
  have hF (a c) : (F a c).toReal = g a (π a c) := pairScore_real _ (hf a) _
  have hd := ((mixed_deriv D J y b g).div_const (D.card : ℝ)).hasDerivWithinAt (s := Ici (y : ℝ))
  have he (t : ℝ) (ht : t ∈ Ici (y : ℝ)) :
      (boxAverageAt D L y t.toNNReal (pairR L m)).toReal =
        (∑ a, finiteWeight J y a * ∑ c, finiteWeight J (t-y) c * g a (π a c)) / (D.card : ℝ) := by
    rw [(hh t.toNNReal).2, NNReal.coe_sub (by simpa using Real.toNNReal_le_toNNReal ht),
      Real.coe_toNNReal _ (y.coe_nonneg.trans ht)]
    simp only [hF, J]
  have hdb := hd.congr (fun t ht => he t ht) (he b hyb)
  refine ⟨hdb.differentiableWithinAt,(hh b).1,hV.1,ENNReal.mul_lt_top (by norm_num) hS.1,?_⟩
  rw [hdb.derivWithin (uniqueDiffOn_Ici (y : ℝ) (b : ℝ) hyb),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, hV.2,hS.2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
  have hgen := generator_score_le L m hm (extend a) (unionCfg a c)
  have hweight := mul_nonneg (profile_prob D L y a) (profile_prob D L (b-y) c)
  calc
    _ ≤ (finiteWeight J y a * finiteWeight J (b-y : ℝ≥0) c) *
        (2 * (V a c).toReal + 6 * (S a c).toReal) := by
          rw [← NNReal.coe_sub hyb]
          rw [mul_assoc (finiteWeight J y a * finiteWeight J (b-y : ℝ≥0) c) (1/2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hgen hweight
    _ = _ := by ring

end
end Z6.Auxiliary887
