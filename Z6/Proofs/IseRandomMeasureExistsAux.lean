module

public import Mathlib
public import Z6.Combinatorics.ShapeCount

/-!
# Removing a leaf from the reduced-tree distribution

Graft a new leaf on an edge of a binary hierarchy. Integrating its pendant length and the position
of the split gives the reduced-tree formula on the old hierarchy after summing over the grafting
edge.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
universe u

namespace Z6
namespace Auxiliary82

open Finset ShapeCount
open scoped Classical Nat

noncomputable section

abbrev Shapes (ι : Type*) [Fintype ι] := ↥(hierSet (Finset.univ : Finset ι))

private theorem shape_lam {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Shapes ι) :
    Lam univ H.val := (mem_hierSet.1 H.property).1

theorem shape_card {ι : Type*} [Fintype ι] (H : Shapes ι) :
    H.val.card + 1 = 2 * Fintype.card ι :=
  (mem_hierSet.1 H.property).2.trans (by rw [card_univ])

private def raised {ι : Type*} (a b : Finset ι) : Finset (Option ι) :=
  if a ⊂ b then b.insertNone else b.map Function.Embedding.some

@[simp] private theorem eraseNone_raised {ι : Type*} (a b : Finset ι) :
    (raised a b).eraseNone = b := by
  unfold raised
  split <;> simp

@[simp] private theorem some_mem_raised {ι : Type*} (a b : Finset ι) (i : ι) :
    some i ∈ raised a b ↔ i ∈ b := by
  rw [← mem_eraseNone, eraseNone_raised]

@[simp] private theorem none_mem_raised {ι : Type*} (a b : Finset ι) :
    none ∈ raised a b ↔ a ⊂ b := by
  unfold raised
  split <;> simp_all

private theorem raised_mono {ι : Type*} {a b c : Finset ι} (h : b ⊆ c) :
    raised a b ⊆ raised a c := by
  intro i hi
  cases i with
  | none => exact (none_mem_raised _ _).2 (Finset.ssubset_of_ssubset_of_subset
      ((none_mem_raised _ _).1 hi) h)
  | some i => exact (some_mem_raised _ _ _).2 (h ((some_mem_raised _ _ _).1 hi))

private theorem raised_disjoint {ι : Type*} {a b c : Finset ι} (ha : a.Nonempty)
    (h : Disjoint b c) : Disjoint (raised a b) (raised a c) := by
  rw [Finset.disjoint_left] at h ⊢
  intro i hb hc
  cases i with
  | none =>
    obtain ⟨i, hi⟩ := ha
    exact h (((none_mem_raised _ _).1 hb).subset hi) (((none_mem_raised _ _).1 hc).subset hi)
  | some i => exact h ((some_mem_raised _ _ _).1 hb) ((some_mem_raised _ _ _).1 hc)

private theorem split_lam {ι : Type*} {a b : Finset ι}
    (h : a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) :
    a.insertNone ⊆ raised a b ∨ raised a b ⊆ a.insertNone ∨
      Disjoint a.insertNone (raised a b) := by
  by_cases hab : a ⊂ b
  · exact Or.inl (by simpa [raised, hab] using hab.subset)
  rw [raised, ite_eq_right hab]
  rcases h with h | h | h
  · have : a = b := (eq_or_ssubset_of_subset h).resolve_right hab
    subst b
    exact Or.inr (Or.inl (by intro i hi; cases i <;> simp_all))
  · exact Or.inr (Or.inl (by
      intro i hi
      cases i with
      | none => simp
      | some i => simp only [some_mem_insertNone]; apply h; simpa using hi))
  · refine Or.inr (Or.inr ?_)
    rw [Finset.disjoint_left] at h ⊢
    intro i hi hj
    cases i with
    | none => simp at hj
    | some i => exact h (by simpa using hi) (by simpa using hj)

private def graftEdge {ι : Type*} {H : Finset (Finset ι)} (a : H) :
    Option (Option H) → Finset (Option ι)
  | none => {none}
  | some none => a.val.insertNone
  | some (some b) => raised a.val b.val

private theorem graftEdge_injective {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val) :
    Function.Injective (graftEdge a) := by
  have hn (b : H.val) := (shape_lam H).ne b.val b.property
  intro x y h
  have he := congrArg (fun B : Finset (Option ι) => B.eraseNone) h
  rcases x with _ | (_ | b) <;> rcases y with _ | (_ | c)
  · rfl
  · exact (hn a).ne_empty (by simpa [graftEdge] using he.symm) |>.elim
  · exact (hn c).ne_empty (by simpa [graftEdge] using he.symm) |>.elim
  · exact (hn a).ne_empty (by simpa [graftEdge] using he) |>.elim
  · rfl
  · have : a.val = c.val := by simpa [graftEdge] using he
    have : c = a := Subtype.ext this.symm
    subst c
    have hm := congrArg (fun B : Finset (Option ι) => none ∈ B) h
    simp [graftEdge] at hm
  · exact (hn b).ne_empty (by simpa [graftEdge] using he) |>.elim
  · have : b.val = a.val := by simpa [graftEdge] using he
    have : b = a := Subtype.ext this
    subst b
    have hm := congrArg (fun B : Finset (Option ι) => none ∈ B) h
    simp [graftEdge] at hm
  · have : b.val = c.val := by simpa [graftEdge] using he
    exact congrArg (fun d : H.val => some (some d)) (Subtype.ext this)

private def graftSet {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val) :
    Finset (Finset (Option ι)) :=
  univ.map ⟨graftEdge a, graftEdge_injective a⟩

private theorem mem_graftSet {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val)
    (B : Finset (Option ι)) : B ∈ graftSet a ↔ ∃ e, graftEdge a e = B := by
  simp [graftSet]

private theorem graft_lam {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val) :
    Lam (univ : Finset (Option ι)) (graftSet a) where
  single i _ := by
    apply (mem_graftSet a _).2
    cases i with
    | none => exact ⟨none, rfl⟩
    | some i =>
      have ha := (shape_lam H).ne a.val a.property
      have hsub : ¬ a.val ⊂ ({i} : Finset ι) :=
        fun h => by simpa [card_singleton] using
          (card_lt_card h).not_ge (Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt (card_pos.2 ha)))
      exact ⟨some (some ⟨{i}, (shape_lam H).single i (mem_univ _)⟩),
        by simp [graftEdge, raised, hsub]⟩
  top := by
    apply (mem_graftSet a _).2
    by_cases ha : a.val = univ
    · exact ⟨some none, by ext i; cases i <;> simp [graftEdge, ha]⟩
    · have hsub : a.val ⊂ univ := ssubset_of_subset_of_ne (subset_univ _) ha
      exact ⟨some (some ⟨univ, (shape_lam H).top⟩),
        by ext i; cases i <;> simp [graftEdge, raised, hsub]⟩
  sub _ _ := subset_univ _
  ne B hB := by
    obtain ⟨e, rfl⟩ := (mem_graftSet a B).1 hB
    rcases e with _ | (_ | b)
    · exact singleton_nonempty _
    · exact insertNone_nonempty
    · obtain ⟨i, hi⟩ := (shape_lam H).ne b.val b.property
      exact ⟨some i, (some_mem_raised _ _ _).2 hi⟩
  lam B hB C hC := by
    obtain ⟨e, rfl⟩ := (mem_graftSet a B).1 hB
    obtain ⟨f, rfl⟩ := (mem_graftSet a C).1 hC
    have hs (D : Finset (Option ι)) : {none} ⊆ D ∨ Disjoint {none} D := by
      by_cases h : none ∈ D
      · exact Or.inl (singleton_subset_iff.2 h)
      · exact Or.inr (disjoint_singleton_left.2 h)
    rcases e with _ | (_ | b)
    · rcases hs (graftEdge a f) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases f with _ | (_ | c)
      · exact Or.inr (Or.inl (singleton_subset_iff.2 none_mem_insertNone))
      · exact Or.inl subset_rfl
      · exact split_lam ((shape_lam H).lam _ a.property _ c.property)
    · rcases f with _ | (_ | c)
      · rcases hs (raised a.val b.val) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
      · rcases split_lam ((shape_lam H).lam _ a.property _ b.property) with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · rcases (shape_lam H).lam _ b.property _ c.property with h | h | h
        · exact Or.inl (raised_mono h)
        · exact Or.inr (Or.inl (raised_mono h))
        · exact Or.inr (Or.inr (raised_disjoint ((shape_lam H).ne _ a.property) h))

private def graft {ι : Type*} [Fintype ι] (p : Σ H : Shapes ι, H.val) : Shapes (Option ι) :=
  ⟨graftSet p.2, mem_hierSet.2 ⟨graft_lam p.2, by
    have h := shape_card p.1
    simp only [graftSet, card_map, card_univ, Fintype.card_option, Fintype.card_coe]
    omega⟩⟩

private def graftEdgeEquiv {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val) :
    Option (Option H.val) ≃ (graft ⟨H, a⟩).val :=
  Equiv.ofBijective (fun e => ⟨graftEdge a e, (mem_graftSet a _).2 ⟨e, rfl⟩⟩)
    ⟨fun _ _ h => graftEdge_injective a (congrArg Subtype.val h),
      fun ⟨B, hB⟩ => by
        obtain ⟨e, rfl⟩ := (mem_graftSet a B).1 hB
        exact ⟨e, rfl⟩⟩

private theorem graft_recover {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val) :
    (graftSet a).image Finset.eraseNone = insert ∅ H.val := by
  ext B
  simp only [mem_image, mem_insert, mem_graftSet]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    rcases e with _ | (_ | b)
    · exact Or.inl (by simp [graftEdge])
    · exact Or.inr (by simp [graftEdge, a.property])
    · exact Or.inr (by simp [graftEdge, b.property])
  · rintro (rfl | hB)
    · exact ⟨_, ⟨none, rfl⟩, by simp [graftEdge]⟩
    · exact ⟨_, ⟨some (some ⟨B, hB⟩), rfl⟩, by simp [graftEdge]⟩

private theorem graft_recover_edge {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val)
    (B : Finset ι) (hB : B.Nonempty) :
    B.map Function.Embedding.some ∈ graftSet a ∧ B.insertNone ∈ graftSet a ↔ B = a.val := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨e, he⟩ := (mem_graftSet a _).1 h₁
    obtain ⟨f, hf⟩ := (mem_graftSet a _).1 h₂
    have he' := congrArg (fun C : Finset (Option ι) => C.eraseNone) he
    have hf' := congrArg (fun C : Finset (Option ι) => C.eraseNone) hf
    rcases e with _ | (_ | b)
    · exact (hB.ne_empty (by simpa [graftEdge] using he'.symm)).elim
    · exact (by simpa [graftEdge] using he'.symm)
    · rcases f with _ | (_ | c)
      · exact (hB.ne_empty (by simpa [graftEdge] using hf'.symm)).elim
      · simpa [graftEdge] using hf'.symm
      · have hb : b.val = B := by simpa [graftEdge] using he'
        have hc : c.val = B := by simpa [graftEdge] using hf'
        have h₃ := congrArg (fun C : Finset (Option ι) => none ∈ C) he
        have h₄ := congrArg (fun C : Finset (Option ι) => none ∈ C) hf
        simp [graftEdge, hb, hc] at h₃ h₄
        exact (h₃ h₄).elim
  · rintro rfl
    exact ⟨(mem_graftSet a _).2 ⟨some (some a), by simp [graftEdge, raised]⟩,
      (mem_graftSet a _).2 ⟨some none, rfl⟩⟩

private theorem graft_injective {ι : Type*} [Fintype ι] :
    Function.Injective (graft (ι := ι)) := by
  rintro ⟨H, a⟩ ⟨J, b⟩ h
  have he : graftSet a = graftSet b := congrArg Subtype.val h
  have hre := congrArg (fun G : Finset (Finset (Option ι)) => G.image Finset.eraseNone) he
  rw [graft_recover, graft_recover] at hre
  have hHJ : H = J := by
    apply Subtype.ext
    ext B
    by_cases hB : B = ∅
    · subst B
      exact iff_of_false (fun h => ((shape_lam H).ne _ h).ne_empty rfl)
        (fun h => ((shape_lam J).ne _ h).ne_empty rfl)
    · simpa [Finset.mem_insert, hB] using (Finset.ext_iff.1 hre B)
  subst J
  have han := (shape_lam H).ne _ a.property
  have hab := (graft_recover_edge a _ han).2 rfl
  rw [he] at hab
  have h : a = b := Subtype.ext ((graft_recover_edge b _ han).1 hab)
  subst b
  rfl

private def graftEquiv {ι : Type u} [Fintype ι] [Nonempty ι] :
    (Σ H : Shapes ι, H.val) ≃ Shapes (Option ι) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hCard {κ : Type u} [Fintype κ] [Nonempty κ] :
      Fintype.card (Shapes κ) = (2 * (Fintype.card κ - 1) - 1)‼ := by
    rw [Fintype.card_coe]
    exact card_hierSet (Fintype.card κ - 1) (by simp; have := Fintype.card_pos (α := κ); omega)
  refine Equiv.ofBijective graft ⟨graft_injective, ?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).2 ?_ |>.2
  refine ⟨graft_injective, ?_⟩
  rw [Fintype.card_sigma]
  have hH (H : Shapes ι) : Fintype.card H.val = 2 * Fintype.card ι - 1 := by
    rw [Fintype.card_coe]
    have := shape_card H
    omega
  simp_rw [hH]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hCard (κ := ι),
    hCard (κ := Option ι), Fintype.card_option]
  by_cases h : Fintype.card ι = 1
  · simp [h]
  · rw [show 2 * (Fintype.card ι + 1 - 1) - 1 = (2 * (Fintype.card ι - 1) - 1) + 2 by omega,
      Nat.doubleFactorial_add_two, mul_comm]
    congr 1
    omega

open Set

abbrev positive (E : Type*) := univ.pi (fun _ : E => Ioi (0 : ℝ))

abbrev lengthVolume (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  volume.restrict (positive E)

private abbrev posVolume : Measure ℝ := volume.restrict (Ioi 0)

private theorem measurableSet_positive (E : Type*) [Fintype E] :
    MeasurableSet (positive E) := MeasurableSet.univ_pi fun _ => measurableSet_Ioi

private theorem mem_positive {E : Type*} (l : E → ℝ) : l ∈ positive E ↔ ∀ i, 0 < l i := by
  simp [Set.mem_pi]

private theorem lengthVolume_eq_pi (E : Type*) [Fintype E] :
    lengthVolume E = Measure.pi (fun _ : E => posVolume) :=
  Measure.restrict_pi_pi _ _

private theorem lintegral_reindex {E E' : Type*} [Fintype E] [Fintype E']
    (e : E ≃ E') (f : (E' → ℝ) → ℝ≥0∞) :
    ∫⁻ t, f t ∂lengthVolume E' = ∫⁻ l, f (l ∘ e.symm) ∂lengthVolume E := by
  rw [lengthVolume_eq_pi, lengthVolume_eq_pi]
  refine ((measurePreserving_piCongrLeft (fun _ : E' => posVolume) e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : E' => ℝ) e).measurableEmbedding f).symm.trans ?_
  refine lintegral_congr fun l => congrArg f ?_
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp

private theorem lintegral_option {E : Type*} [Fintype E] (f : (Option E → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ v, f v ∂lengthVolume (Option E) =
      ∫⁻ l, ∫⁻ x, f (fun i => i.elim x l) ∂posVolume ∂lengthVolume E := by
  rw [lengthVolume_eq_pi, lengthVolume_eq_pi,
    ← Measure.pi_map_piOptionEquivProd (fun _ : Option E => posVolume)]
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option E => ℝ)
  rw [lintegral_map hf e.symm.measurable]
  have hm : Measurable (fun p : (E → ℝ) × ℝ => f (e.symm p)) := hf.comp e.symm.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun l => lintegral_congr fun x => congrArg f ?_
  apply e.injective
  rw [e.apply_symm_apply]
  rfl

def density (s : ℝ) : ℝ := s * Real.exp (-s ^ 2 / 2)

private theorem lintegral_density_tail {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ u, ENNReal.ofReal (density (s + u)) ∂posVolume =
      ENNReal.ofReal (Real.exp (-s ^ 2 / 2)) := by
  let G (u : ℝ) := -Real.exp (-(s + u) ^ 2 / 2)
  have hD (u : ℝ) : HasDerivAt G (density (s + u)) u := by
    have hd : HasDerivAt (fun x : ℝ => s + x) 1 u := (hasDerivAt_id u).const_add s
    convert (((hd.pow 2).neg.div_const 2).exp.neg) using 1
    change density (s + u) = -(Real.exp (-(s + u) ^ 2 / 2) *
      (-(2 * (s + u) ^ (2 - 1) * 1) / 2))
    simp only [density, Nat.reduceSub, pow_one, mul_one]
    ring
  have hN (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ density (s + u) :=
    mul_nonneg (add_nonneg hs hu.le) (Real.exp_pos _).le
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hshift : Tendsto (fun u : ℝ => s + u) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hp := (tendsto_const_mul_pow_atTop (c := (1 / 2 : ℝ)) (n := 2) (by decide)
      (by norm_num)).comp hshift
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).neg
    convert he using 1
    · ext u
      dsimp [G]
      congr 2
      ring
    · simp
  have hI := integrableOn_Ioi_deriv_of_nonneg' (fun u (_ : u ∈ Ici (0 : ℝ)) => hD u) hN hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem measurableSet_Ioi).mono hN),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun u (_ : u ∈ Ici (0 : ℝ)) => hD u) hN hlim]
  simp [G]

private def mergeLength {E : Type*} (a : E) (l : E → ℝ) (x : ℝ) : E → ℝ :=
  fun i => l i + if i = a then x else 0

private theorem measurable_mergeLength {E : Type*} (a : E) :
    Measurable (fun z : (E → ℝ) × ℝ => mergeLength a z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  have h₁ : Measurable (fun z : (E → ℝ) × ℝ => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  by_cases h : i = a
  · subst i
    simp only [mergeLength, ite_true]
    fun_prop
  · simpa [mergeLength, h] using h₁

private theorem sum_mergeLength {E : Type*} [Fintype E] (a : E) (l : E → ℝ) (x : ℝ) :
    ∑ i, mergeLength a l x i = (∑ i, l i) + x := by
  simp [mergeLength, Finset.sum_add_distrib]

private theorem lintegral_mergeLength {E : Type*} [Fintype E] (a : E)
    (F : (E → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ l, ∫⁻ x, F (mergeLength a l x) ∂posVolume ∂lengthVolume E) =
      ∫⁻ t, ENNReal.ofReal (t a) * F t ∂lengthVolume E := by
  let A (p : (E → ℝ) × ℝ) := (Set.Iio (p.1 a)).indicator (fun _ => F p.1) p.2
  have hA : Measurable A := by
    change Measurable (({p : (E → ℝ) × ℝ | p.2 < p.1 a}).indicator (F ∘ Prod.fst))
    exact (hF.comp measurable_fst).indicator
      (measurableSet_lt measurable_snd ((measurable_pi_apply a).comp measurable_fst))
  rw [lintegral_lintegral_swap (f := fun l x => F (mergeLength a l x))
    (hF.comp (measurable_mergeLength a)).aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ t, A (t, x) ∂lengthVolume E ∂posVolume := by
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
      let w : E → ℝ := fun i => if i = a then x else 0
      let U : Set (E → ℝ) := {t | x < t a} ∩ positive E
      have hU : MeasurableSet U :=
        (measurableSet_lt measurable_const (measurable_pi_apply a)).inter (measurableSet_positive E)
      have hpre : (fun l : E → ℝ => l + w) ⁻¹' U = positive E := by
        ext l
        simp only [Set.mem_preimage, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.add_apply,
          mem_positive, w, ite_true]
        have hxp : 0 < x := hx
        constructor
        · rintro ⟨ha, ht⟩ i
          by_cases hi : i = a
          · subst i; linarith
          · simpa [hi] using ht i
        · intro ht
          refine ⟨by linarith [ht a], fun i => add_pos_of_pos_of_nonneg (ht i) ?_⟩
          split <;> positivity
      have hM : MeasurePreserving (fun l : E → ℝ => l + w) volume volume :=
        measurePreserving_add_right volume w
      calc
        _ = ∫⁻ t in U, F t := by
          rw [← hM.setLIntegral_comp_preimage hU hF, hpre]
          rfl
        _ = ∫⁻ t, A (t, x) ∂lengthVolume E := by
          rw [← lintegral_indicator (measurableSet_positive E), ← lintegral_indicator hU]
          congr 1
          ext t
          by_cases ht : t ∈ positive E <;> by_cases ht' : x < t a <;> simp [U, A, ht, ht']
    _ = ∫⁻ t, ∫⁻ x, A (t, x) ∂posVolume ∂lengthVolume E :=
      lintegral_lintegral_swap (f := fun x t => A (t, x)) (hA.comp measurable_swap).aemeasurable
    _ = _ := by
      refine lintegral_congr fun t => ?_
      change (∫⁻ x, (Iio (t a)).indicator (fun _ => F t) x ∂posVolume) = _
      rw [lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Measure.restrict_apply measurableSet_Iio,
        show Iio (t a) ∩ Ioi 0 = Ioo 0 (t a) by ext; simp [and_comm],
        Real.volume_Ioo, sub_zero, mul_comm]

def lengthLaw (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  (lengthVolume E).withDensity fun l => ENNReal.ofReal (density (∑ i, l i))

private theorem lintegral_lengthLaw {E : Type*} [Fintype E] {F : (E → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ l, F l ∂lengthLaw E =
      ∫⁻ l, ENNReal.ofReal (density (∑ i, l i)) * F l ∂lengthVolume E := by
  have hm : Measurable (fun l : E → ℝ => ENNReal.ofReal (density (∑ i, l i))) := by
    unfold density
    fun_prop
  exact lintegral_withDensity_eq_lintegral_mul _ hm hF

private theorem lintegral_insert_length {E : Type*} [Fintype E] (a : E)
    (F : (E → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ l, F (mergeLength a (fun i => l (some (some i))) (l (some none)))
      ∂lengthLaw (Option (Option E))) =
      ∫⁻ t, ENNReal.ofReal (t a) * ENNReal.ofReal (Real.exp (-(∑ i, t i) ^ 2 / 2)) * F t
        ∂lengthVolume E := by
  have hp : Measurable (fun l : (Option (Option E) → ℝ) =>
      mergeLength a (fun i => l (some (some i))) (l (some none))) :=
    by
      let f (l : Option (Option E) → ℝ) : E → ℝ := fun i => l (some (some i))
      have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (some (some i))
      change Measurable ((fun z : (E → ℝ) × ℝ => mergeLength a z.1 z.2) ∘
        (fun l : Option (Option E) → ℝ => (f l, l (some none))))
      exact (measurable_mergeLength a).comp (hf.prodMk (measurable_pi_apply (some none)))
  have hm : Measurable density := by unfold density; fun_prop
  rw [lintegral_lengthLaw (F := fun l => F (mergeLength a (fun i => l (some (some i)))
    (l (some none)))) (hF.comp hp), lintegral_option _ (by fun_prop)]
  have hinner (l : Option E → ℝ) (hl : l ∈ positive (Option E)) :
      (∫⁻ x, ENNReal.ofReal (density (∑ i : Option (Option E), i.elim x l)) *
        F (mergeLength a (fun i => l (some i)) (l none)) ∂posVolume) =
      ENNReal.ofReal (Real.exp (-(∑ i, l i) ^ 2 / 2)) *
        F (mergeLength a (fun i => l (some i)) (l none)) := by
    have hl_sum (x : ℝ) : (∑ i : Option (Option E), i.elim x l) = (∑ i, l i) + x := by
      rw [Fintype.sum_option]
      exact add_comm _ _
    simp_rw [hl_sum]
    rw [lintegral_mul_const _ (by fun_prop),
      lintegral_density_tail (Finset.sum_nonneg fun i _ => ((mem_positive l).1 hl i).le)]
  have hm' : Measurable (fun l : Option E → ℝ =>
      mergeLength a (fun i => l (some i)) (l none)) := by
    have hp' : Measurable (fun l : Option E → ℝ => ((fun i => l (some i)), l none)) :=
      (Measurable.of_eval fun i => measurable_pi_apply (some i)).prodMk (measurable_pi_apply none)
    change Measurable ((fun z : (E → ℝ) × ℝ => mergeLength a z.1 z.2) ∘
      (fun l : Option E → ℝ => ((fun i => l (some i)), l none)))
    exact (measurable_mergeLength a).comp hp'
  have hm'' : Measurable (fun l : Option E → ℝ => ENNReal.ofReal (Real.exp (-(∑ i, l i) ^ 2 / 2))) :=
    by fun_prop
  simp only [Option.elim_some]
  rw [lintegral_congr_ae ((ae_restrict_mem (measurableSet_positive _)).mono hinner),
    lintegral_option (fun l : Option E → ℝ => ENNReal.ofReal (Real.exp (-(∑ i, l i) ^ 2 / 2)) *
      F (mergeLength a (fun i => l (some i)) (l none))) (hm''.mul (hF.comp hm'))]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
  simp_rw [add_comm _ (∑ _ : E, _), ← sum_mergeLength a]
  simpa only [mul_assoc] using lintegral_mergeLength a
    (fun t => ENNReal.ofReal (Real.exp (-(∑ i, t i) ^ 2 / 2)) * F t) (by fun_prop)

private theorem lintegral_length_reindex {E E' : Type*} [Fintype E] [Fintype E']
    (e : E ≃ E') (F : (E' → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ l, F l ∂lengthLaw E' = ∫⁻ l, F (l ∘ e.symm) ∂lengthLaw E := by
  have hm : Measurable density := by unfold density; fun_prop
  have he : Measurable (fun l : E → ℝ => l ∘ e.symm) :=
    Measurable.of_eval fun i => measurable_pi_apply (e.symm i)
  rw [lintegral_lengthLaw hF, lintegral_lengthLaw (F := fun l => F (l ∘ e.symm)) (hF.comp he),
    lintegral_reindex e _]
  refine lintegral_congr fun l => ?_
  simp only [Function.comp_apply]
  rw [e.symm.sum_comp]

private theorem integrable_density {E : Type*} [Fintype E] :
    Integrable (fun l : E → ℝ => density (∑ i, l i)) (lengthVolume E) := by
  have hP : Integrable (fun l : E → ℝ => ∏ i, Real.exp (-l i)) (lengthVolume E) := by
    rw [lengthVolume_eq_pi]
    exact Integrable.fintype_prod fun _ => integrableOn_exp_neg_Ioi 0
  refine (hP.const_mul (Real.exp 2)).mono' (by unfold density; fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_positive E)] with l hl
  let s := ∑ i, l i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => ((mem_positive l).1 hl i).le
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_add]
  change |density s| ≤ Real.exp (2 - s)
  unfold density
  rw [abs_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
  calc
    s * Real.exp (-s ^ 2 / 2) ≤ Real.exp s * Real.exp (-s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right ((Real.add_one_le_exp s).trans' (by linarith)) (Real.exp_pos _).le
    _ ≤ Real.exp (2 - s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (s - 2)])

instance {E : Type*} [Fintype E] : IsFiniteMeasure (lengthLaw E) := by
  constructor
  rw [lengthLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_density]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem (measurableSet_positive E)] with l hl
    exact mul_nonneg (Finset.sum_nonneg fun i _ => ((mem_positive l).1 hl i).le)
      (Real.exp_pos _).le

abbrev Space := EuclideanSpace ℝ (Fin 6)

def weight {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) (l : H → ℝ) : ℝ :=
  Real.exp (∑ B : H, -l B * ‖∑ i ∈ (B : Finset ι), k i‖ ^ 2 / 12)

theorem weight_eq_prod {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) (l : H → ℝ) :
    weight H k l = ∏ B : H, Real.exp (-l B * ‖∑ i ∈ (B : Finset ι), k i‖ ^ 2 / 12) :=
  Real.exp_sum _ _

private theorem measurable_weight {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) :
    Measurable (weight H k) := by unfold weight; fun_prop

private theorem sum_eraseNone {ι : Type*} (B : Finset (Option ι)) (k : ι → Space) :
    (∑ i ∈ B, i.elim (0 : Space) k) = ∑ i ∈ B.eraseNone, k i := by
  have h := Finset.sum_subset (erase_subset none B)
    (f := fun i => i.elim (0 : Space) k) (fun i hi hj => ?_)
  · rw [← map_some_eraseNone, Finset.sum_map] at h
    exact h.symm
  · have : i = none := by by_contra h; exact hj (mem_erase.2 ⟨h, hi⟩)
    simp [this]

private theorem weight_graft {ι : Type*} [Fintype ι] {H : Shapes ι} (a : H.val)
    (k : ι → Space) (l : Option (Option H.val) → ℝ) :
    weight (graft ⟨H, a⟩).val (fun i => i.elim 0 k) (l ∘ (graftEdgeEquiv a).symm) =
      weight H.val k (mergeLength a (fun i => l (some (some i))) (l (some none))) := by
  unfold weight
  congr 1
  rw [← (graftEdgeEquiv a).sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_option]
  change (-l none * ‖∑ i ∈ ({none} : Finset (Option ι)), i.elim (0 : Space) k‖ ^ 2 / 12 +
    (-l (some none) * ‖∑ i ∈ a.val.insertNone, i.elim (0 : Space) k‖ ^ 2 / 12 +
      ∑ b : H.val, -l (some (some b)) * ‖∑ i ∈ raised a.val b.val, i.elim (0 : Space) k‖ ^ 2 / 12)) =
    ∑ b : H.val, -mergeLength a (fun i => l (some (some i))) (l (some none)) b *
      ‖∑ i ∈ b.val, k i‖ ^ 2 / 12
  simp only [sum_eraseNone, eraseNone_none, sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div, zero_add, eraseNone_insertNone, eraseNone_raised]
  have h (b : H.val) :
      -mergeLength a (fun i => l (some (some i))) (l (some none)) b *
        ‖∑ i ∈ b.val, k i‖ ^ 2 / 12 =
        -l (some (some b)) * ‖∑ i ∈ b.val, k i‖ ^ 2 / 12 +
        (if b = a then -l (some none) * ‖∑ i ∈ a.val, k i‖ ^ 2 / 12 else 0) := by
    by_cases hb : b = a
    · subst b
      simp only [mergeLength, ite_true]
      ring
    · simp [mergeLength, hb]
  simp_rw [h, sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), add_comm]

def treeMoment {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) : ℝ≥0∞ :=
  ∫⁻ l, ENNReal.ofReal (weight H k l) ∂lengthLaw H

private theorem treeMoment_graft_sum {ι : Type*} [Fintype ι] (H : Shapes ι) (k : ι → Space) :
    (∑ a : H.val, treeMoment (graft ⟨H, a⟩).val (fun i => i.elim 0 k)) = treeMoment H.val k := by
  have h (a : H.val) :
      treeMoment (graft ⟨H, a⟩).val (fun i => i.elim 0 k) =
        ∫⁻ t, ENNReal.ofReal (t a) * ENNReal.ofReal (Real.exp (-(∑ i, t i) ^ 2 / 2)) *
          ENNReal.ofReal (weight H.val k t) ∂lengthVolume H.val := by
    unfold treeMoment
    rw [lintegral_length_reindex (graftEdgeEquiv a) _ (measurable_weight _ _).ennreal_ofReal]
    simp_rw [weight_graft]
    exact lintegral_insert_length a _ (measurable_weight _ _).ennreal_ofReal
  simp_rw [h, mul_assoc]
  rw [← lintegral_finsetSum _ (fun a _ => by
    exact (measurable_pi_apply a).ennreal_ofReal.mul
      ((by fun_prop : Measurable (fun t : H.val → ℝ => ENNReal.ofReal
        (Real.exp (-(∑ i, t i) ^ 2 / 2)))).mul (measurable_weight _ _).ennreal_ofReal))]
  rw [treeMoment, lintegral_lengthLaw (measurable_weight _ _).ennreal_ofReal]
  refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_positive _)).mono fun t ht => ?_)
  simp only [← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ((mem_positive t).1 ht i).le), ← mul_assoc,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => ((mem_positive t).1 ht i).le)]
  rfl

theorem treeMoment_option {ι : Type*} [Fintype ι] [Nonempty ι] (k : ι → Space) :
    (∑ H : Shapes (Option ι), treeMoment H.val (fun i => i.elim 0 k)) =
      ∑ H : Shapes ι, treeMoment H.val k := by
  rw [← graftEquiv.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun H _ => treeMoment_graft_sum H k)

theorem lengthLaw_one {E : Type*} [Fintype E] (h : Fintype.card E = 1) :
    lengthLaw E Set.univ = 1 := by
  let _ := (Fintype.card_eq_one_iff_nonempty_unique.1 h).some
  rw [lengthLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [Fintype.sum_unique]
  have hm : Measurable (fun t => ENNReal.ofReal (density t)) := by unfold density; fun_prop
  rw [lengthVolume_eq_pi]
  change (∫⁻ l, ENNReal.ofReal (density (l default)) ∂Measure.pi (fun _ : E => posVolume)) = 1
  have he := (measurePreserving_piUnique (fun _ : E => posVolume)).lintegral_comp hm
  change (∫⁻ l, ENNReal.ofReal (density (l default)) ∂Measure.pi (fun _ : E => posVolume)) =
    ∫⁻ x, ENNReal.ofReal (density x) ∂posVolume at he
  rw [he]
  simpa using lintegral_density_tail (s := 0) le_rfl

theorem relabel_mem {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (H : Finset (Finset ι)) (hH : H ∈ hierSet (univ : Finset ι)) :
    (e.finsetCongr.finsetCongr H) ∈ hierSet (univ : Finset κ) := by
  obtain ⟨hl, hc⟩ := mem_hierSet.1 hH
  apply mem_hierSet.2
  refine ⟨⟨?_, ?_, fun _ _ => Finset.subset_univ _, ?_, ?_⟩, ?_⟩
  · intro j _
    obtain ⟨i, rfl⟩ := e.surjective j
    exact mem_map.2 ⟨{i}, hl.single i (mem_univ _), by simp [Equiv.finsetCongr_apply]⟩
  · exact mem_map.2 ⟨univ, hl.top, map_univ_equiv e⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_map.1 hB
    exact (hl.ne A hA).map
  · intro B hB C hC
    obtain ⟨A, hA, rfl⟩ := mem_map.1 hB
    obtain ⟨D, hD, rfl⟩ := mem_map.1 hC
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, map_subset_map, Finset.disjoint_map]
    exact hl.lam A hA D hD
  · simpa only [Equiv.finsetCongr_apply, card_map, card_univ, Fintype.card_congr e] using hc

def relabelShape {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    Shapes ι ≃ Shapes κ :=
  e.finsetCongr.finsetCongr.subtypeEquiv fun H => ⟨relabel_mem e H, fun h => by
    have ht := relabel_mem e.symm (e.finsetCongr.finsetCongr H) h
    change e.finsetCongr.finsetCongr.symm (e.finsetCongr.finsetCongr H) ∈
      hierSet (univ : Finset ι) at ht
    rwa [Equiv.symm_apply_apply] at ht⟩

private def relabelEdge {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (H : Shapes ι) :
    H.val ≃ (relabelShape e H).val :=
  e.finsetCongr.subtypeEquiv fun B => by
    change B ∈ H.val ↔ e.finsetCongr B ∈ H.val.map e.finsetCongr.toEmbedding
    exact (Finset.mem_map' e.finsetCongr.toEmbedding).symm

theorem treeMoment_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (H : Shapes ι) (k : κ → Space) :
    treeMoment (relabelShape e H).val k = treeMoment H.val (k ∘ e) := by
  unfold treeMoment
  rw [lintegral_length_reindex (relabelEdge e H) _ (measurable_weight _ _).ennreal_ofReal]
  refine lintegral_congr fun l => congrArg ENNReal.ofReal ?_
  unfold weight
  congr 1
  rw [← (relabelEdge e H).sum_comp]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : (relabelEdge e H B).val = B.val.map e.toEmbedding := rfl
  rw [hB, Finset.sum_map]
  simp

theorem lengthLaw_pos {E : Type*} [Fintype E] : ∀ᵐ l ∂lengthLaw E, ∀ i, 0 < l i :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem (measurableSet_positive E)).mono fun l hl => (mem_positive l).1 hl)

private theorem weight_nonneg {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) (l : H → ℝ) :
    0 ≤ weight H k l := (Real.exp_pos _).le

private theorem weight_integrable {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) :
    Integrable (weight H k) (lengthLaw H) := by
  refine Integrable.of_bound (measurable_weight H k).aestronglyMeasurable 1
    (lengthLaw_pos.mono fun l hl => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg H k l), weight, ← Real.exp_zero]
  apply Real.exp_le_exp.2
  exact Finset.sum_nonpos fun B _ =>
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hl B).le)
      (sq_nonneg _)) (by positivity)

theorem treeMoment_ne_top {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) :
    treeMoment H k ≠ ⊤ := by
  rw [treeMoment, ← ofReal_integral_eq_lintegral_ofReal (weight_integrable H k)
    (Eventually.of_forall (weight_nonneg H k))]
  exact ENNReal.ofReal_ne_top

theorem treeMoment_toReal {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) :
    (treeMoment H k).toReal = ∫ l, weight H k l ∂lengthLaw H :=
  (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (weight_nonneg H k))
    (measurable_weight H k).aestronglyMeasurable).symm

theorem treeMoment_eq_integral {ι : Type*} (H : Finset (Finset ι)) (k : ι → Space) :
    (treeMoment H k).toReal =
      ∫ l in positive H, density (∑ i, l i) * weight H k l := by
  rw [treeMoment, lintegral_lengthLaw (measurable_weight H k).ennreal_ofReal]
  have hm : Measurable (fun l : H → ℝ => density (∑ i, l i)) := by unfold density; fun_prop
  have h : ∀ᵐ l ∂lengthVolume H, 0 ≤ density (∑ i, l i) :=
    (ae_restrict_mem (measurableSet_positive H)).mono fun l hl =>
    mul_nonneg (Finset.sum_nonneg fun i _ => ((mem_positive l).1 hl i).le)
      (Real.exp_pos (-(∑ i, l i) ^ 2 / 2)).le
  rw [integral_eq_lintegral_of_nonneg_ae (h.mono fun l hl => mul_nonneg hl (weight_nonneg _ _ _))
    (hm.mul (measurable_weight H k)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (h.mono fun l hl => ?_)
  exact (ENNReal.ofReal_mul hl).symm

end

end Auxiliary82
end Z6
