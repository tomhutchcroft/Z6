module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters

/-!
# Probability of prescribed clusters in a finite volume

The event is a cylinder event: the bonds inside each cluster are prescribed and the bonds leaving
the clusters inside the volume are closed.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary182

private abbrev Site := Fin 6 → ℤ

private lemma interaction_nonneg' (L : ℕ) (x : Site) : 0 ≤ interaction L x := by
  unfold interaction
  split_ifs <;> positivity

private lemma mergeRate_toReal (L : ℕ) (X Y : Finset Site) :
    (mergeRate L (X : Set Site) (Y : Set Site)).toReal =
      ∑ a ∈ X, ∑ b ∈ Y, interaction L (b - a) := by
  unfold mergeRate
  have h1 : ∀ (X : Finset Site) (f : Site → ℝ≥0∞), ∑' a : (X : Set Site), f a = ∑ a ∈ X, f a :=
    fun X f => Finset.tsum_subtype X f
  rw [h1 X (fun a => ∑' b : (Y : Set Site), ENNReal.ofReal (interaction L ((b : Site) - a))),
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 Y (fun b => ENNReal.ofReal (interaction L (b - a))), ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal (interaction_nonneg' L _)
    · intro b _; exact ENNReal.ofReal_ne_top
  · intro a _
    rw [h1 Y (fun b => ENNReal.ofReal (interaction L (b - a)))]
    exact ENNReal.sum_ne_top.2 fun b _ => ENNReal.ofReal_ne_top

/-- Bonds with both endpoints in `S`. -/
private def bset (S : Finset Site) : Finset Bond :=
  S.sym2.subtype (fun e => ¬ e.IsDiag)

private lemma mem_bset (S : Finset Site) (e : Bond) :
    e ∈ bset S ↔ ∀ x ∈ e.1, x ∈ S := by
  simp [bset, Finset.mem_sym2_iff]

/-- Bonds joining `X` to `Y`. -/
private def crossB (X Y : Finset Site) : Finset Bond :=
  ((X ×ˢ Y).image (fun p => s(p.1, p.2))).subtype (fun e => ¬ e.IsDiag)

private lemma mem_crossB (X Y : Finset Site) (e : Bond) :
    e ∈ crossB X Y ↔ ∃ a ∈ X, ∃ b ∈ Y, e.1 = s(a, b) := by
  simp only [crossB, Finset.mem_subtype, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h.symm⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h.symm⟩

private lemma cyl (L : ℕ) (β : ℝ≥0) : ∃ ν : Bond → Measure Bool,
    (∀ (S : Finset Bond) (τ : Bond → Bool),
      percolationMeasure L β (Set.pi (S : Set Bond) fun e => {τ e}) = ∏ e ∈ S, ν e {τ e}) ∧
    ∀ a b (h : ¬ (s(a, b) : Sym2 Site).IsDiag),
      ν ⟨s(a, b), h⟩ {false} = ENNReal.ofReal (Real.exp (-((β : ℝ) * interaction L (b - a)))) := by
  unfold percolationMeasure
  refine ⟨_, fun S τ => Measure.infinitePi_pi _ (fun e _ => MeasurableSet.of_discrete), ?_⟩
  intro a b h
  rw [ProbabilityTheory.bernoulliMeasure_apply _ MeasurableSet.of_discrete]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ite_false, ite_true, Sym2.lift_mk]
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [unitInterval.toNNReal, unitInterval.symm]
  rfl

private lemma prod_prod_exp (β : ℝ) (X Y : Finset Site) (g : Site → Site → ℝ) :
    ∏ a ∈ X, ∏ b ∈ Y, ENNReal.ofReal (Real.exp (-(β * g a b))) =
      ENNReal.ofReal (Real.exp (-(β * ∑ a ∈ X, ∑ b ∈ Y, g a b))) := by
  simp only [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  simp [Finset.mul_sum, Finset.sum_neg_distrib]

private lemma prod_crossB (L : ℕ) (β : ℝ≥0) (ν : Bond → Measure Bool)
    (hν : ∀ a b (h : ¬ (s(a, b) : Sym2 Site).IsDiag),
      ν ⟨s(a, b), h⟩ {false} = ENNReal.ofReal (Real.exp (-((β : ℝ) * interaction L (b - a)))))
    (X Y : Finset Site) (hXY : Disjoint X Y) :
    ∏ e ∈ crossB X Y, ν e {false} =
      ENNReal.ofReal (Real.exp (-((β : ℝ) * ∑ a ∈ X, ∑ b ∈ Y, interaction L (b - a)))) := by
  have hnd : ∀ p ∈ X ×ˢ Y, ¬ (s(p.1, p.2) : Sym2 Site).IsDiag := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [Sym2.mk_isDiag_iff]
    exact fun h => Finset.disjoint_left.1 hXY hp.1 (h ▸ hp.2)
  rw [← prod_prod_exp (β : ℝ) X Y (fun a b => interaction L (b - a)), ← Finset.prod_product']
  refine (Finset.prod_bij (fun p hp => (⟨s(p.1, p.2), hnd p hp⟩ : Bond)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_crossB]
    rw [Finset.mem_product] at hp
    exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · intro p hp q hq h
    have h' : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rw [Finset.mem_product] at hp hq
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hq.2) (Finset.disjoint_left.1 hXY hp.1)
  · intro e he
    rw [mem_crossB] at he
    obtain ⟨a, ha, b, hb, hab⟩ := he
    refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
    exact Subtype.ext hab.symm
  · intro p hp
    exact (hν p.1 p.2 (hnd p hp)).symm

private def insideB (S : Finset Site) (e : Bond) : Prop := ∀ x ∈ e.1, x ∈ S

private noncomputable def restr (S : Finset Site) (ω : Bond → Bool) (e : Bond) : Bool :=
  if insideB S e then ω e else false

private lemma cluster_step (ω : Bond → Bool) (x y z : Site) (e : Bond) (he : e.1 = s(y, z))
    (hω : ω e = true) (hy : y ∈ cluster ω x) : z ∈ cluster ω x := by
  have hne : y ≠ z := fun h => e.2 (by rw [he, h]; simp)
  have : (⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e := Subtype.ext he.symm
  exact Relation.ReflTransGen.tail hy ⟨hne, by rw [this]; exact hω⟩

private lemma insideB_mk (S : Finset Site) (e : Bond) (a b : Site) (he : e.1 = s(a, b))
    (ha : a ∈ S) (hb : b ∈ S) : insideB S e := by
  intro x hx
  rw [he] at hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption

private lemma cluster_iff (D A : Finset Site) (r : Site) (σ ω : Bond → Bool) (hr : r ∈ A)
    (hAD : A ⊆ D) (hcl : cluster (restr A σ) r = (A : Set Site))
    (hP : ∀ e, insideB A e → ω e = σ e) :
    cluster (restr D ω) r = (A : Set Site) ↔
      ∀ e : Bond, (∃ a ∈ A, ∃ b ∈ D, b ∉ A ∧ e.1 = s(a, b)) → ω e = false := by
  constructor
  · intro h e ⟨a, ha, b, hb, hbA, he⟩
    by_contra hω
    have hω' : ω e = true := by simpa using hω
    have hres : restr D ω e = true := by
      simp only [restr]
      simp [insideB_mk D e a b he (hAD ha) hb, hω']
    have ha' : a ∈ cluster (restr D ω) r := by rw [h]; exact ha
    have := cluster_step (restr D ω) r a b e he hres ha'
    rw [h] at this
    exact hbA this
  · intro hcl'
    ext y
    constructor
    · intro hy
      induction hy with
      | refl => exact hr
      | @tail b c _ hstep ih =>
        obtain ⟨hne, hc⟩ := hstep
        by_contra hcA
        simp only [restr] at hc
        split_ifs at hc with hin
        have hcD : c ∈ D := hin c (by simp)
        have := hcl' ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ ⟨b, ih, c, hcD, hcA, rfl⟩
        rw [this] at hc
        exact Bool.false_ne_true hc
    · intro hy
      rw [← hcl] at hy
      have key : ∀ a b, (∃ h : a ≠ b, restr A σ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) →
          ∃ h : a ≠ b, restr D ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
        intro a b ⟨hne, hab⟩
        refine ⟨hne, ?_⟩
        simp only [restr] at hab ⊢
        split_ifs at hab with hin
        have hD : insideB D ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
          fun x hx => hAD (hin x hx)
        simp [hD, hP _ hin, hab]
      exact Relation.ReflTransGen.mono key r y hy

private lemma exists_mem (e : Bond) : ∃ x, x ∈ e.1 :=
  Sym2.ind (f := fun z => ∃ x, x ∈ z) (fun x y => ⟨x, Sym2.mem_mk_left x y⟩) e.1

private lemma main_aux (L : ℕ) (β : ℝ≥0) (D : Finset Site) {m : ℕ} (A : Fin m → Finset Site)
    (r : Fin m → Site) (σ : Fin m → Bond → Bool) (hr : ∀ j, r j ∈ A j) (hD : ∀ j, A j ⊆ D)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcl : ∀ j, cluster (restr (A j) (σ j)) (r j) = (A j : Set Site)) :
    percolationMeasure L β {ω | ∀ j, cluster (restr D ω) (r j) = (A j : Set Site) ∧
        ω ∈ {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e}} =
      (∏ j, percolationMeasure L β {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e}) *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * ((∑ j, ∑ k ∈ Finset.Ioi j,
          (mergeRate L (A j : Set Site) (A k : Set Site)).toReal) +
          (mergeRate L ((Finset.univ.biUnion A : Finset Site) : Set Site)
            ((D : Set Site) \ ((Finset.univ.biUnion A : Finset Site) : Set Site))).toReal))) := by
  obtain ⟨ν, hν1, hν2⟩ := cyl L β
  obtain ⟨U, hU⟩ : ∃ U : Finset Site, U = Finset.univ.biUnion A := ⟨_, rfl⟩
  rw [← hU]
  have hA : ∀ {x i j}, x ∈ A i → x ∈ A j → i = j := by
    intro x i j hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (hd hne) hi hj
  have hAU : ∀ j, A j ⊆ U := fun j x hx => hU ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : Bond → Bool, ∀ e, τ e =
      if h : ∃ j, insideB (A j) e then σ (Classical.choose h) e else false := ⟨_, fun _ => rfl⟩
  have hτ : ∀ j e, insideB (A j) e → τ e = σ j e := by
    intro j e he
    rw [hτdef]
    split_ifs with h'
    · have hc := Classical.choose_spec h'
      obtain ⟨x, hx⟩ := exists_mem e
      rw [← hA (he x hx) (hc x hx)]
    · exact absurd ⟨j, he⟩ h'
  obtain ⟨PU, hPU⟩ : ∃ PU : Finset Bond, PU = Finset.univ.biUnion fun j => bset (A j) := ⟨_, rfl⟩
  obtain ⟨Cl1, hCl1⟩ : ∃ Cl1 : Finset Bond, Cl1 = (Finset.univ.sigma fun j : Fin m =>
      Finset.Ioi j).biUnion (fun p => crossB (A p.1) (A p.2)) := ⟨_, rfl⟩
  obtain ⟨Cl2, hCl2⟩ : ∃ Cl2 : Finset Bond, Cl2 = crossB U (D \ U) := ⟨_, rfl⟩
  have hmem1 : ∀ e, e ∈ Cl1 ↔ ∃ j k, j < k ∧ e ∈ crossB (A j) (A k) := by
    intro e
    rw [hCl1]
    constructor
    · intro h
      obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_sigma] at hp
      exact ⟨p.1, p.2, Finset.mem_Ioi.1 hp.2, he⟩
    · rintro ⟨j, k, hjk, he⟩
      exact Finset.mem_biUnion.2 ⟨⟨j, k⟩, Finset.mem_sigma.2
        ⟨Finset.mem_univ _, Finset.mem_Ioi.2 hjk⟩, he⟩
  have hnot : ∀ e, (e ∈ Cl1 ∨ e ∈ Cl2) → ∀ j, ¬ insideB (A j) e := by
    intro e he j hin
    rcases he with he | he
    · obtain ⟨i, k, hik, he⟩ := (hmem1 e).1 he
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 he
      have h1 := hin a (by rw [hab]; simp)
      have h2 := hin b (by rw [hab]; simp)
      have : i = k := (hA ha h1).trans (hA hb h2).symm
      rw [this] at hik
      exact lt_irrefl _ hik
    · rw [hCl2] at he
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 he
      have h2 := hin b (by rw [hab]; simp)
      exact (Finset.mem_sdiff.1 hb).2 (hAU j h2)
  have hτcl : ∀ e, (e ∈ Cl1 ∨ e ∈ Cl2) → τ e = false := by
    intro e he
    rw [hτdef]
    split_ifs with h'
    · obtain ⟨j, hj⟩ := h'
      exact absurd hj (hnot e he j)
    · rfl
  have hpres : ∀ j, {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e} =
      Set.pi (↑(bset (A j)) : Set Bond) (fun e => {τ e}) := by
    intro j
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, mem_bset, Set.mem_singleton_iff]
    constructor
    · intro h e he
      rw [hτ j e he]
      exact h e he
    · intro h e he
      rw [h e he, hτ j e he]
  have hμ1 : ∀ j, percolationMeasure L β {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e}
      = ∏ e ∈ bset (A j), ν e {τ e} := by
    intro j
    rw [hpres j, hν1]
  have hclosed : ∀ ω : Bond → Bool, (∀ j, ∀ e : Bond,
      (∃ a ∈ A j, ∃ b ∈ D, b ∉ A j ∧ e.1 = s(a, b)) → ω e = false) ↔
        ∀ e, (e ∈ Cl1 ∨ e ∈ Cl2) → ω e = false := by
    intro ω
    constructor
    · intro h e he
      rcases he with he | he
      · obtain ⟨i, k, hik, he⟩ := (hmem1 e).1 he
        obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 he
        refine h i e ⟨a, ha, b, hD k hb, ?_, hab⟩
        intro hbi
        have : k = i := hA hb hbi
        rw [this] at hik
        exact lt_irrefl _ hik
      · rw [hCl2] at he
        obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 he
        rw [hU] at ha
        obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.1 ha
        exact h j e ⟨a, haj, b, (Finset.mem_sdiff.1 hb).1,
          fun hbj => (Finset.mem_sdiff.1 hb).2 (hAU j hbj), hab⟩
    · rintro h j e ⟨a, ha, b, hb, hbj, hab⟩
      apply h e
      by_cases hbU : b ∈ U
      · rw [hU] at hbU
        obtain ⟨k, _, hbk⟩ := Finset.mem_biUnion.1 hbU
        have hkj : k ≠ j := fun hh => hbj (hh ▸ hbk)
        left
        rcases lt_or_gt_of_ne hkj with hlt | hlt
        · exact (hmem1 e).2 ⟨k, j, hlt, (mem_crossB _ _ _).2
            ⟨b, hbk, a, ha, by rw [hab]; exact Sym2.eq_swap⟩⟩
        · exact (hmem1 e).2 ⟨j, k, hlt, (mem_crossB _ _ _).2 ⟨a, ha, b, hbk, hab⟩⟩
      · right
        rw [hCl2]
        exact (mem_crossB _ _ _).2 ⟨a, hAU j ha, b, Finset.mem_sdiff.2 ⟨hb, hbU⟩, hab⟩
  have hEset : {ω : Bond → Bool | ∀ j, cluster (restr D ω) (r j) = (A j : Set Site) ∧
        ω ∈ {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e}} =
      Set.pi (↑(PU ∪ (Cl1 ∪ Cl2)) : Set Bond) (fun e => {τ e}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
      Set.mem_singleton_iff]
    constructor
    · intro h e he
      rcases he with he | he
      · rw [hPU] at he
        obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.1 he
        rw [mem_bset] at hej
        rw [hτ j e hej]
        exact (h j).2 e hej
      · rw [hτcl e he]
        refine (hclosed ω).1 (fun j e' hh => ?_) e he
        exact (cluster_iff D (A j) (r j) (σ j) ω (hr j) (hD j) (hcl j) (h j).2).1 (h j).1 e' hh
    · intro h
      have hP : ∀ j e, insideB (A j) e → ω e = σ j e := fun j e he => by
        rw [← hτ j e he]
        exact h e (Or.inl (hPU ▸ Finset.mem_biUnion.2
          ⟨j, Finset.mem_univ _, (mem_bset _ _).2 he⟩))
      have hC : ∀ e, (e ∈ Cl1 ∨ e ∈ Cl2) → ω e = false := fun e he => by
        rw [← hτcl e he]
        exact h e (Or.inr he)
      intro j
      exact ⟨(cluster_iff D (A j) (r j) (σ j) ω (hr j) (hD j) (hcl j) (hP j)).2
        ((hclosed ω).2 hC j), hP j⟩
  have hdisjPU : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => bset (A j)) := by
    intro j _ k _ hjk
    rw [Function.onFun, Finset.disjoint_left]
    intro e hj hk
    obtain ⟨x, hx⟩ := exists_mem e
    exact hjk (hA ((mem_bset _ _).1 hj x hx) ((mem_bset _ _).1 hk x hx))
  have hdisj1 : (↑(Finset.univ.sigma fun j : Fin m => Finset.Ioi j) :
      Set (Σ _ : Fin m, Fin m)).PairwiseDisjoint (fun p => crossB (A p.1) (A p.2)) := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 h1
    obtain ⟨a', ha', b', hb', hab'⟩ := (mem_crossB _ _ _).1 h2
    have hp' := Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hp)).2
    have hq' := Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hq)).2
    rw [hab] at hab'
    rcases Sym2.eq_iff.1 hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact hpq (Sigma.ext (hA ha ha') (heq_of_eq (hA hb hb')))
    · subst h1 h2
      have e1 : p.1 = q.2 := hA ha hb'
      have e2 : p.2 = q.1 := hA hb ha'
      have : p.1 < p.1 := by
        calc p.1 < p.2 := hp'
          _ = q.1 := e2
          _ < q.2 := hq'
          _ = p.1 := e1.symm
      exact lt_irrefl _ this
  have hPUCl : Disjoint PU (Cl1 ∪ Cl2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [hPU] at h1
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h1
    exact hnot e (Finset.mem_union.1 h2) j ((mem_bset _ _).1 hj)
  have hCl12 : Disjoint Cl1 Cl2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨j, k, hjk, h1⟩ := (hmem1 e).1 h1
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_crossB _ _ _).1 h1
    rw [hCl2] at h2
    obtain ⟨a', ha', b', hb', hab'⟩ := (mem_crossB _ _ _).1 h2
    rw [hab] at hab'
    rcases Sym2.eq_iff.1 hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      exact (Finset.mem_sdiff.1 hb').2 (hAU k hb)
    · subst h1
      exact (Finset.mem_sdiff.1 hb').2 (hAU j ha)
  rw [hEset, hν1, Finset.prod_union hPUCl, Finset.prod_union hCl12]
  have h1 : ∏ e ∈ PU, ν e {τ e} = ∏ j, percolationMeasure L β
      {ω : Bond → Bool | ∀ e, insideB (A j) e → ω e = σ j e} := by
    rw [hPU, Finset.prod_biUnion hdisjPU]
    exact Finset.prod_congr rfl (fun j _ => (hμ1 j).symm)
  have h2 : ∏ e ∈ Cl1, ν e {τ e} = ∏ j, ∏ k ∈ Finset.Ioi j,
      ENNReal.ofReal (Real.exp (-((β : ℝ) *
        (mergeRate L (A j : Set Site) (A k : Set Site)).toReal))) := by
    rw [hCl1, Finset.prod_biUnion hdisj1, Finset.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ioi.1 hk
    rw [Finset.prod_congr rfl (g := fun e => ν e {false}) (fun e he => by
      rw [hτcl e (Or.inl ((hmem1 e).2 ⟨j, k, hk', he⟩))]),
      prod_crossB L β ν hν2 _ _ (hd (ne_of_lt hk')), mergeRate_toReal]
  have h3 : ∏ e ∈ Cl2, ν e {τ e} = ENNReal.ofReal (Real.exp (-((β : ℝ) *
      (mergeRate L (U : Set Site) ((D : Set Site) \ (U : Set Site))).toReal))) := by
    rw [Finset.prod_congr rfl (g := fun e => ν e {false}) (fun e he => by
      rw [hτcl e (Or.inr he)])]
    rw [hCl2, prod_crossB L β ν hν2 _ _ Finset.disjoint_sdiff, ← Finset.coe_sdiff,
      mergeRate_toReal]
  rw [h1, h2, h3]
  congr 1
  simp only [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => Finset.prod_nonneg fun k _ =>
    (Real.exp_pos _).le)]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    (Real.exp_pos _).le)]
  congr 1
  simp only [← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end Auxiliary182

/-- The internal factor is the probability of the prescribed bond states inside each set. A cluster
event in the free volume uses only bonds in it. -/
theorem prescribed_clusters_probability_in_volume (L : ℕ) (β : ℝ≥0)
    (D : Finset (Fin 6 → ℤ)) {m : ℕ} (A : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (σ : Fin m → Bond → Bool)
    (hr : ∀ j, r j ∈ A j) (hD : ∀ j, A j ⊆ D) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    let inside := fun (S : Finset (Fin 6 → ℤ)) (e : Bond) => ∀ x ∈ e.1, x ∈ S
    let restrict := fun S (ω : Bond → Bool) e => if inside S e then ω e else false
    let prescribed := fun j => {ω : Bond → Bool | ∀ e, inside (A j) e → ω e = σ j e}
    let μ := percolationMeasure L β
    let U := Finset.univ.biUnion A
    (∀ j, cluster (restrict (A j) (σ j)) (r j) = (A j : Set (Fin 6 → ℤ))) →
      μ {ω | ∀ j, cluster (restrict D ω) (r j) = (A j : Set (Fin 6 → ℤ)) ∧ ω ∈ prescribed j} =
        (∏ j, μ (prescribed j)) * ENNReal.ofReal (Real.exp (-(β : ℝ) *
          ((∑ j, ∑ k ∈ Finset.Ioi j, (mergeRate L (A j) (A k)).toReal) +
            (mergeRate L U (D \ U)).toReal))) := by
  intro inside restrict prescribed μ U hcl
  exact Auxiliary182.main_aux L β D A r σ hr hD hd hcl

end Z6
