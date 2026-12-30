module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.GeneratorAux
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Model.Monotonicity
import Z6.Foundations.TreeGraphBounds
import Z6.External.BK

/-!
# The pivotal formula for the derivative of the two-point function: auxiliary results

The truncated two-point functions `P_b(x in the cluster of 0 in the free box)` are differentiated
by Russo's formula; the closed-pivotal series converge uniformly on compact subcritical intervals
(BK domination of the terms, exponential radius tails for the truncation error), so the derivative
passes to the limit.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary817

abbrev Site := Fin 6 → ℤ

/-- The bond has both endpoints in the box of radius `n`. -/
def InBox (n : ℕ) (e : Bond) : Prop := ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ)

open Classical in
/-- Bonds with an endpoint outside the box are closed. -/
noncomputable def tr (n : ℕ) (ω : Bond → Bool) : Bond → Bool :=
  fun e => if InBox n e then ω e else false

theorem tr_le (n : ℕ) (ω : Bond → Bool) : tr n ω ≤ ω := by
  classical
  intro e
  simp only [tr]
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

theorem tr_mono (n : ℕ) {ω ω' : Bond → Bool} (h : ω ≤ ω') : tr n ω ≤ tr n ω' := by
  classical
  intro e
  simp only [tr]
  split_ifs
  · exact h e
  · exact le_rfl

theorem tr_update_of_inBox (n : ℕ) (ω : Bond → Bool) {e : Bond} (he : InBox n e)
    (v : Bool) : tr n (Function.update ω e v) = Function.update (tr n ω) e v := by
  classical
  funext f
  by_cases hf : f = e
  · subst hf
    simp [tr, he]
  · simp [tr, Function.update_of_ne hf]

theorem tr_update_of_not_inBox (n : ℕ) (ω : Bond → Bool) {e : Bond} (he : ¬ InBox n e)
    (v : Bool) : tr n (Function.update ω e v) = tr n ω := by
  classical
  funext f
  by_cases hf : f = e
  · subst hf
    simp [tr, he]
  · simp [tr, Function.update_of_ne hf]

theorem cluster_sub_tr {n : ℕ} {ω : Bond → Bool} {u : Site}
    (h : ∀ z ∈ cluster ω u, ∀ i, |z i| ≤ (n : ℤ)) : cluster ω u ⊆ cluster (tr n ω) u := by
  classical
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hy' hyz ih =>
    obtain ⟨hne, hopen⟩ := hyz
    have hyb := h y hy'
    have hzb := h z (hy'.tail ⟨hne, hopen⟩)
    have hin : InBox n ⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      intro a ha i
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      exacts [hyb i, hzb i]
    refine ih.tail ⟨hne, ?_⟩
    simp only [tr, hin, ite_true]
    exact hopen

theorem pivotal_witness {x : Site} {ω : Bond → Bool} {e : Bond}
    (he : ω e = false) (h1 : x ∈ cluster (Function.update ω e true) 0) (h0 : x ∉ cluster ω 0) :
    ∃ (a b : Site) (hab : ¬ (s(a, b)).IsDiag), e = ⟨s(a, b), hab⟩ ∧
      a ∈ cluster ω 0 ∧ x ∈ cluster ω b := by
  classical
  have hforce : PercLib.Probability.FiniteProfile.force e true ω =
      Function.update ω e true := by
    funext f
    by_cases hf : f = e <;> simp [PercLib.Probability.FiniteProfile.force, hf, Function.update_of_ne]
  have hopen := (Auxiliary27.components_iff (Function.update ω e true) 0 x).2 h1
  rw [← hforce] at hopen
  rw [Auxiliary27.components_force] at hopen
  obtain ⟨e', hne⟩ := e
  induction e' using Sym2.ind with
  | _ a b =>
    rw [Auxiliary27.merge_iff] at hopen
    have hcluster (u v : Site) : Auxiliary27.components ω u v ↔ v ∈ cluster ω u :=
      Auxiliary27.components_iff ω u v
    simp only [hcluster] at hopen
    rcases hopen with hx' | ⟨ha | hb, hxa | hxb⟩
    · exact (h0 hx').elim
    · exact (h0 (cluster_eq_of_mem ha ▸ (mem_cluster_comm ω x a).1 hxa)).elim
    · exact ⟨a, b, hne, rfl, ha, (mem_cluster_comm ω x b).1 hxb⟩
    · refine ⟨b, a, by simpa only [Sym2.eq_swap] using hne, Subtype.ext Sym2.eq_swap, hb,
        (mem_cluster_comm ω x a).1 hxa⟩
    · exact (h0 (cluster_eq_of_mem hb ▸ (mem_cluster_comm ω x b).1 hxb)).elim

/-- Closed pivotal bonds for the lattice connection event. -/
abbrev Pv (x : Site) (e : Bond) : Set (Bond → Bool) :=
  PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false}

/-- Closed pivotal bonds for the box connection event. -/
abbrev Pn (n : ℕ) (x : Site) (e : Bond) : Set (Bond → Bool) :=
  PivotalEvent {ω | x ∈ cluster (tr n ω) 0} e ∩ {ω | ω e = false}

abbrev Bad0 (n : ℕ) : Set (Bond → Bool) :=
  {ω | ∃ y ∈ cluster ω 0, ∃ i, (n : ℤ) < |y i|}

abbrev Badx (n : ℕ) (x : Site) : Set (Bond → Bool) :=
  {ω | ∃ y ∈ cluster ω x, ∃ i, (n : ℤ) < |y i|}

theorem update_false_of_eq {ω : Bond → Bool} {e : Bond} (he : ω e = false) :
    Function.update ω e false = ω := by
  funext f
  by_cases hf : f = e <;> simp [hf, he]

theorem le_update_true (ω : Bond → Bool) (e : Bond) : ω ≤ Function.update ω e true := by
  intro f
  by_cases hf : f = e
  · subst hf
    simp
  · simp [Function.update_of_ne hf]

theorem pn_sub_pv (n : ℕ) (x : Site) (e : Bond) :
    Pn n x e ⊆ Pv x e ∪ Bad0 n := by
  rintro ω ⟨hp, he⟩
  change ω e = false at he
  by_cases hb : ω ∈ Bad0 n
  · exact Or.inr hb
  refine Or.inl ⟨⟨?_, ?_⟩, he⟩
  · exact cluster_mono (tr_le n _) 0 hp.1
  · have h2 := hp.2
    rw [update_false_of_eq he] at h2 ⊢
    intro hx
    refine h2 (cluster_sub_tr ?_ hx)
    intro z hz i
    by_contra hlt
    exact hb ⟨z, hz, i, not_le.mp hlt⟩

theorem pv_sub_pn (n : ℕ) (x : Site) (e : Bond) :
    Pv x e ⊆ Pn n x e ∪ Bad0 n ∪ Badx n x := by
  rintro ω ⟨hp, he⟩
  change ω e = false at he
  by_cases hb0 : ω ∈ Bad0 n
  · exact Or.inl (Or.inr hb0)
  by_cases hbx : ω ∈ Badx n x
  · exact Or.inr hbx
  refine Or.inl (Or.inl ⟨⟨?_, ?_⟩, he⟩)
  · have h1 := hp.1
    have h0 : x ∉ cluster ω 0 := by
      have h := hp.2
      rwa [update_false_of_eq he] at h
    obtain ⟨a, b, hab, rfl, ha, hxb⟩ := pivotal_witness he h1 h0
    have hK0 : cluster ω 0 ⊆ cluster (tr n ω) 0 := cluster_sub_tr (fun z hz i => by
      by_contra hlt
      exact hb0 ⟨z, hz, i, not_le.mp hlt⟩)
    have hceq : cluster ω b = cluster ω x := (cluster_eq_of_mem hxb).symm
    have hKb : cluster ω b ⊆ cluster (tr n ω) b := cluster_sub_tr (fun z hz i => by
      by_contra hlt
      rw [hceq] at hz
      exact hbx ⟨z, hz, i, not_le.mp hlt⟩)
    have hbK : b ∈ cluster ω x := hceq ▸ (Relation.ReflTransGen.refl : b ∈ cluster ω b)
    have hin : InBox n ⟨s(a, b), hab⟩ := by
      intro c hc i
      by_contra hlt
      rcases Sym2.mem_iff.mp hc with h | h
      · exact hb0 ⟨a, ha, i, h ▸ not_le.mp hlt⟩
      · exact hbx ⟨b, hbK, i, h ▸ not_le.mp hlt⟩
    show x ∈ cluster (tr n (Function.update ω _ true)) 0
    rw [tr_update_of_inBox n ω hin]
    have hle : tr n ω ≤ Function.update (tr n ω) ⟨s(a, b), hab⟩ true := le_update_true _ _
    have h3 := cluster_mono hle 0 (hK0 ha)
    have h4 := cluster_mono hle b (hKb hxb)
    have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hab
    exact (h3.tail ⟨hne, by simp⟩).trans h4
  · rw [update_false_of_eq he]
    intro hx
    exact hp.2 (by rw [update_false_of_eq he]; exact cluster_mono (tr_le n ω) 0 hx)

theorem pn_eq_empty (n : ℕ) (x : Site) {e : Bond} (he : ¬ InBox n e) :
    Pn n x e = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, -⟩
  apply h2
  change x ∈ cluster (tr n (Function.update ω e false)) 0
  change x ∈ cluster (tr n (Function.update ω e true)) 0 at h1
  rw [tr_update_of_not_inBox n ω he] at h1 ⊢
  exact h1

/-- A one-sided uniform-limit theorem: derivatives within `[0, ∞)` converging uniformly on
`[0, γ]` give the derivative of the limit at every `β ∈ [0, γ)`. -/
theorem hasDerivWithinAt_of_uniform (f g : ℕ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) {γ β : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ)
    (hd : ∀ n b, 0 ≤ b → HasDerivWithinAt (f n) (g n b) (Set.Ici 0) b)
    (hf : ∀ b, 0 ≤ b → Tendsto (fun n => f n b) atTop (𝓝 (f₀ b)))
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b, 0 ≤ b → b ≤ γ → |g n b - g₀ b| ≤ ε) :
    HasDerivWithinAt f₀ (g₀ β) (Set.Ici 0) β := by
  let F : ℕ → ℝ → ℝ := fun n b => f n (max b 0) + g n 0 * min b 0
  let G : ℕ → ℝ → ℝ := fun n b => g n (max b 0)
  let F₀ : ℝ → ℝ := fun b => f₀ (max b 0) + g₀ 0 * min b 0
  let G₀ : ℝ → ℝ := fun b => g₀ (max b 0)
  have hγ : 0 < γ := hβ.trans_lt hβγ
  have hneg (n : ℕ) : HasDerivWithinAt (F n) (g n 0) (Set.Iic 0) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => f n 0 + g n 0 * b) (g n 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (g n 0)).const_add (f n 0)
    refine h1.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · have : max y 0 = 0 := max_eq_right hy
      have h2 : min y 0 = y := min_eq_left hy
      simp [F, this, h2]
    · simp [F]
  have hFd : ∀ n b, HasDerivAt (F n) (G n b) b := by
    intro n b
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have h1 : HasDerivAt (fun b : ℝ => f n 0 + g n 0 * b) (g n 0) b := by
        simpa using ((hasDerivAt_id b).const_mul (g n 0)).const_add (f n 0)
      have h2 : G n b = g n 0 := by simp [G, max_eq_right hb.le]
      rw [h2]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hb] with y hy
      have : max y 0 = 0 := max_eq_right (le_of_lt hy)
      have h3 : min y 0 = y := min_eq_left (le_of_lt hy)
      simp [F, this, h3]
    · subst hb
      have h1 : HasDerivWithinAt (F n) (g n 0) (Set.Ici 0) 0 := by
        refine ((hd n 0 le_rfl).congr (fun y hy => ?_) ?_)
        · have : max y 0 = y := max_eq_left hy
          have h3 : min y 0 = 0 := min_eq_right hy
          simp [F, this, h3]
        · simp [F]
      have h2 := h1.union (hneg n)
      rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at h2
      simpa [G] using h2
    · have h1 : HasDerivAt (f n) (g n b) b := (hd n b hb.le).hasDerivAt (Ici_mem_nhds hb)
      have h2 : G n b = g n b := by simp [G, max_eq_left hb.le]
      rw [h2]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hb] with y hy
      have : max y 0 = y := max_eq_left (le_of_lt hy)
      have h3 : min y 0 = 0 := min_eq_right (le_of_lt hy)
      simp [F, this, h3]
  have hg0 : Tendsto (fun n => g n 0) atTop (𝓝 (g₀ 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hN n hn 0 le_rfl hγ.le).trans_lt (by linarith)
  have hunif : TendstoUniformlyOn G G₀ atTop (Set.Iio γ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn b hb
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn (max b 0) (le_max_right _ _) (max_le (le_of_lt hb) hγ.le)).trans_lt
      (by linarith)
  have hfg : ∀ b ∈ Set.Iio γ, Tendsto (fun n => F n b) atTop (𝓝 (F₀ b)) := by
    intro b _
    exact (hf (max b 0) (le_max_right _ _)).add (hg0.mul_const _)
  have h := hasDerivAt_of_tendstoUniformlyOn isOpen_Iio hunif
    (Eventually.of_forall fun n x _ => hFd n x) hfg (Set.mem_Iio.2 hβγ)
  refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_ |>.congr_deriv ?_
  · have : max y 0 = y := max_eq_left hy
    have h3 : min y 0 = 0 := min_eq_right hy
    simp [F₀, this, h3]
  · simp [F₀, max_eq_left hβ, min_eq_right hβ]
  · simp [G₀, max_eq_left hβ]

/-! ### BK domination -/

theorem connection_witness {ω : Bond → Bool} {u v : Site} (h : v ∈ cluster ω u) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ e ∈ F, ∀ z ∈ e.1, z ∈ cluster ω u) ∧
      (∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → v ∈ cluster η u) := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, by simp, fun _ _ => Relation.ReflTransGen.refl⟩
  | @tail a b hua hab ih =>
    obtain ⟨F, hopen, hend, hforce⟩ := ih
    obtain ⟨hne, hab⟩ := hab
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    refine ⟨insert e F, ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hab
      · exact hopen f hf
    · intro f hf z hz
      rcases Finset.mem_insert.mp hf with rfl | hf
      · change z ∈ s(a, b) at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hua
        · exact hua.tail ⟨hne, hab⟩
      · exact hend f hf z hz
    · intro η hη
      exact (hforce η fun f hf => hη f (Finset.mem_insert_of_mem hf)).tail
        ⟨hne, hη e (Finset.mem_insert_self e F)⟩

/-- Disjoint occurrence of `0 ↔ a` and `b ↔ x`. -/
abbrev D (x a b : Site) : Set (Bond → Bool) :=
  DisjointOccurrence {η | a ∈ cluster η 0} {η | x ∈ cluster η b}

theorem disjoint_connections {ω : Bond → Bool} {a b x : Site}
    (hx : x ∉ cluster ω 0) (ha : a ∈ cluster ω 0) (hb : x ∈ cluster ω b) :
    ω ∈ D x a b := by
  obtain ⟨F, hF, hFe, hFa⟩ := connection_witness ha
  obtain ⟨H, hH, hHe, hHx⟩ := connection_witness hb
  refine ⟨F, H, Finset.disjoint_left.mpr ?_, hF, hH, hFa, hHx⟩
  intro e heF heH
  let z := e.1.out.1
  have hz : z ∈ e.1 := Sym2.out_fst_mem e.1
  have heq := (cluster_eq_of_mem (hHe e heH z hz)).symm.trans
    (cluster_eq_of_mem (hFe e heF z hz))
  exact hx (heq ▸ hb)

theorem D_mono {x a b : Site} {η ω : Bond → Bool} (h : η ≤ ω) (hη : η ∈ D x a b) :
    ω ∈ D x a b := by
  obtain ⟨F, H, hd, hF, hH, hA, hB⟩ := hη
  exact ⟨F, H, hd, fun i hi => Bool.le_iff_imp.1 (h i) (hF i hi),
    fun i hi => Bool.le_iff_imp.1 (h i) (hH i hi), hA, hB⟩

theorem pv_sub_D (x a b : Site) (hab : ¬ (s(a, b)).IsDiag) :
    Pv x ⟨s(a, b), hab⟩ ⊆ D x a b ∪ D x b a := by
  rintro ω ⟨hp, he⟩
  change ω ⟨s(a, b), hab⟩ = false at he
  have h0 : x ∉ cluster ω 0 := by
    have h := hp.2
    rwa [update_false_of_eq he] at h
  obtain ⟨a', b', hab', heq, ha', hxb'⟩ := pivotal_witness he hp.1 h0
  have hs : s(a, b) = s(a', b') := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (disjoint_connections h0 ha' hxb')
  · exact Or.inr (disjoint_connections h0 ha' hxb')

theorem pn_sub_D (n : ℕ) (x a b : Site) (hab : ¬ (s(a, b)).IsDiag) :
    Pn n x ⟨s(a, b), hab⟩ ⊆ D x a b ∪ D x b a := by
  classical
  intro ω hω
  by_cases hin : InBox n ⟨s(a, b), hab⟩
  · obtain ⟨⟨h1, h2⟩, he⟩ := hω
    change ω ⟨s(a, b), hab⟩ = false at he
    have he' : tr n ω ⟨s(a, b), hab⟩ = false := by simp [tr, he]
    have hmem : tr n ω ∈ Pv x ⟨s(a, b), hab⟩ := by
      refine ⟨⟨?_, ?_⟩, he'⟩
      · change x ∈ cluster (tr n (Function.update ω _ true)) 0 at h1
        rwa [tr_update_of_inBox n ω hin] at h1
      · change x ∉ cluster (tr n (Function.update ω _ false)) 0 at h2
        rwa [tr_update_of_inBox n ω hin] at h2
    rcases pv_sub_D x a b hab hmem with h | h
    · exact Or.inl (D_mono (tr_le n ω) h)
    · exact Or.inr (D_mono (tr_le n ω) h)
  · rw [pn_eq_empty n x hin] at hω
    exact hω.elim

theorem twoPoint_mono_intensity (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x : Site) :
    twoPoint L β x ≤ twoPoint L γ x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem x)) ?_
  intro A B hAB
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [Set.indicator_apply, hx]

theorem measure_D_le (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x a b : Site) :
    percolationMeasure L β (D x a b) ≤ twoPoint L γ a * twoPoint L γ (x - b) := by
  calc percolationMeasure L β (D x a b)
      ≤ percolationMeasure L β {η | a ∈ cluster η 0} *
          percolationMeasure L β {η | x ∈ cluster η b} :=
        percolationMeasure_bk L β (isUpperSet_connection 0 a) (isUpperSet_connection b x)
    _ = twoPoint L β a * twoPoint L β (x - b) := by
        rw [Auxiliary13.percolationMeasure_mem_cluster L β b x]
        rfl
    _ ≤ _ := mul_le_mul' (twoPoint_mono_intensity L h a) (twoPoint_mono_intensity L h (x - b))

noncomputable def connectionProduct (L : ℕ) (γ : ℝ≥0) (x a b : Site) : ℝ≥0∞ :=
  Auxiliary2965.rate L a b * (twoPoint L γ a * twoPoint L γ (x - b))

noncomputable def derivativeBound (L : ℕ) (γ : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ∑' a, ∑' b, connectionProduct L γ x a b

theorem tsum_derivativeBound {L : ℕ} (hL : 1 ≤ L) (γ : ℝ≥0) :
    ∑' x, derivativeBound L γ x = susceptibility L γ * susceptibility L γ := by
  unfold derivativeBound
  rw [tsum_comm]
  have hrow (a b : Site) : ∑' x, connectionProduct L γ x a b =
      Auxiliary2965.rate L a b * (twoPoint L γ a * susceptibility L γ) := by
    have ht : ∑' x : Site, twoPoint L γ (x - b) = susceptibility L γ :=
      ((Equiv.subRight b).tsum_eq (twoPoint L γ)).trans (tsum_twoPoint L γ)
    unfold connectionProduct
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ht]
  calc
    _ = ∑' a : Site, ∑' b : Site, ∑' x : Site, connectionProduct L γ x a b :=
      tsum_congr fun a => tsum_comm
    _ = _ := by
      simp_rw [hrow, ENNReal.tsum_mul_right, Auxiliary2965.rate_row L _ hL, one_mul]
      rw [ENNReal.tsum_mul_right, tsum_twoPoint]

/-- The summable majorant of the closed-pivotal terms. -/
noncomputable def Mfun (L : ℕ) (γ : ℝ≥0) (x : Site) (e : Bond) : ℝ≥0∞ :=
  ENNReal.ofReal (bondRate L e) *
    Sym2.lift ⟨fun a b => twoPoint L γ a * twoPoint L γ (x - b) +
      twoPoint L γ b * twoPoint L γ (x - a), fun _ _ => add_comm _ _⟩ e.1

theorem Mfun_mk (L : ℕ) (γ : ℝ≥0) (x a b : Site) (hab : ¬ (s(a, b)).IsDiag) :
    Mfun L γ x ⟨s(a, b), hab⟩ = ENNReal.ofReal (interaction L (b - a)) *
      (twoPoint L γ a * twoPoint L γ (x - b) + twoPoint L γ b * twoPoint L γ (x - a)) := by
  unfold Mfun
  rw [bondRate_eq]
  simp only [Sym2.lift_mk]

theorem tsum_Mfun_le (L : ℕ) (γ : ℝ≥0) (x : Site) :
    ∑' e, Mfun L γ x e ≤ derivativeBound L γ x + derivativeBound L γ x := by
  let P := {p : Site × Site | ¬ (s(p.1, p.2)).IsDiag}
  let toBond (p : P) : Bond := ⟨s(p.1.1, p.1.2), p.2⟩
  have hsurj : Function.Surjective toBond := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩
  let f (p : Site × Site) := connectionProduct L γ x p.1 p.2 + connectionProduct L γ x p.2 p.1
  have hprod (p : P) : Mfun L γ x (toBond p) ≤ f p := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hr : interaction L (b - a) = interaction L (a - b) := by
      rw [← neg_sub b a, Bridge.interaction_neg]
    change Mfun L γ x ⟨s(a, b), hab⟩ ≤ connectionProduct L γ x a b + connectionProduct L γ x b a
    rw [Mfun_mk]
    unfold connectionProduct Auxiliary2965.rate
    rw [← hr, ← mul_add]
  calc
    (∑' e, Mfun L γ x e) ≤ ∑' p : P, Mfun L γ x (toBond p) :=
      tsum_le_tsum_comp_of_surjective hsurj _
    _ ≤ ∑' p : P, f p := tsum_le_tsum hprod
    _ ≤ ∑' p : Site × Site, f p := tsum_comp_le_tsum_of_injective Subtype.val_injective f
    _ = derivativeBound L γ x + derivativeBound L γ x := by
      have hswap : (∑' p : Site × Site, connectionProduct L γ x p.2 p.1) =
          ∑' p : Site × Site, connectionProduct L γ x p.1 p.2 :=
        (Equiv.prodComm Site Site).tsum_eq (fun p => connectionProduct L γ x p.1 p.2)
      unfold f derivativeBound
      rw [tsum_add, hswap, tsum_prod]

theorem Mfun_ne_top (L : ℕ) (γ : ℝ≥0) (x : Site) (e : Bond) : Mfun L γ x e ≠ ⊤ := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Mfun_mk]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (twoPoint_ne_top _ _ _) (twoPoint_ne_top _ _ _),
        ENNReal.mul_ne_top (twoPoint_ne_top _ _ _) (twoPoint_ne_top _ _ _)⟩)

theorem summable_Mfun {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    Summable (fun e => (Mfun L γ x e).toReal) := by
  have hU : (∑' x, derivativeBound L γ x) ≠ ⊤ := by
    rw [tsum_derivativeBound hL]
    exact ENNReal.mul_ne_top (susceptibility_lt_top hγ).ne (susceptibility_lt_top hγ).ne
  have hx : derivativeBound L γ x ≠ ⊤ := ne_top_of_le_ne_top hU (le_tsum _ x)
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hx⟩)
    (tsum_Mfun_le L γ x))

theorem bondRate_mk (L : ℕ) (a c : Site) (h : ¬ (s(a, c)).IsDiag) :
    bondRate L ⟨s(a, c), h⟩ = interaction L (c - a) := by
  rw [bondRate_eq]
  simp only [Sym2.lift_mk]

theorem bondRate_nonneg (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b => exact Bridge.interaction_nonneg _ _

/-- Domination of the closed-pivotal terms by the majorant. -/
theorem term_le (L : ℕ) {b γ : ℝ≥0} (h : b ≤ γ) (x : Site)
    (E : Bond → Set (Bond → Bool))
    (hE : ∀ a c (hac : ¬ (s(a, c)).IsDiag), E ⟨s(a, c), hac⟩ ⊆ D x a c ∪ D x c a) (e : Bond) :
    bondRate L e * (percolationMeasure L b (E e)).toReal ≤ (Mfun L γ x e).toReal := by
  have hfin := Mfun_ne_top L γ x e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a c =>
    have hmeas : percolationMeasure L b (E ⟨s(a, c), he⟩) ≤
        twoPoint L γ a * twoPoint L γ (x - c) + twoPoint L γ c * twoPoint L γ (x - a) :=
      calc _ ≤ percolationMeasure L b (D x a c ∪ D x c a) := measure_mono (hE a c he)
        _ ≤ percolationMeasure L b (D x a c) + percolationMeasure L b (D x c a) :=
            measure_union_le _ _
        _ ≤ _ := add_le_add (measure_D_le L h x a c) (measure_D_le L h x c a)
    have hr := bondRate_nonneg L ⟨s(a, c), he⟩
    rw [← ENNReal.toReal_ofReal hr, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono hfin ?_
    rw [Mfun_mk, bondRate_mk]
    exact mul_le_mul' le_rfl hmeas

/-! ### Truncated two-point functions -/

theorem inBox_finite (n : ℕ) : {e : Bond | InBox n e}.Finite := by
  have hS : (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-(n : ℤ)) n).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hT := (hS.prod hS).image (fun p : Site × Site => (s(p.1, p.2) : Sym2 Site))
  refine (hT.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨z, hz⟩ hin
  induction z using Sym2.ind with
  | _ a b =>
    refine ⟨(a, b), ⟨?_, ?_⟩, rfl⟩
    · intro i _
      exact abs_le.mp (hin a (Sym2.mem_mk_left a b) i)
    · intro i _
      exact abs_le.mp (hin b (Sym2.mem_mk_right a b) i)

theorem exists_nat_bound (y : Site) : ∃ N : ℕ, ∀ i, |y i| ≤ (N : ℤ) := by
  refine ⟨∑ i, (y i).natAbs, fun i => ?_⟩
  have h : (y i).natAbs ≤ ∑ j, (y j).natAbs :=
    Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem tr_mono_nat {n m : ℕ} (h : n ≤ m) (ω : Bond → Bool) : tr n ω ≤ tr m ω := by
  classical
  intro e
  simp only [tr]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun a ha i => (h1 a ha i).trans (by exact_mod_cast h)) h2
  · exact Bool.false_le _
  · exact le_rfl

theorem exists_tr_of_mem {ω : Bond → Bool} {x : Site} (h : x ∈ cluster ω 0) :
    ∃ n : ℕ, x ∈ cluster (tr n ω) 0 := by
  classical
  induction h with
  | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨hne, hopen⟩ := hyz
    obtain ⟨N1, h1⟩ := exists_nat_bound y
    obtain ⟨N2, h2⟩ := exists_nat_bound z
    have hin : InBox (max n (max N1 N2)) ⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      intro a ha i
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact (h1 i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
      · exact (h2 i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    refine ⟨max n (max N1 N2), ?_⟩
    refine (cluster_mono (tr_mono_nat (le_max_left _ _) ω) 0 hn).tail ⟨hne, ?_⟩
    simp only [tr, hin, ite_true]
    exact hopen

/-- The truncated connection probability. -/
noncomputable def fT (L : ℕ) (x : Site) (n : ℕ) (t : ℝ) : ℝ :=
  (percolationMeasure L t.toNNReal).real {ω | x ∈ cluster (tr n ω) 0}

/-- The closed-pivotal series of the truncated connection event. -/
noncomputable def gT (L : ℕ) (x : Site) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' e : Bond, bondRate L e * (percolationMeasure L t.toNNReal).real (Pn n x e)

/-- The closed-pivotal series of the lattice connection event. -/
noncomputable def gL (L : ℕ) (x : Site) (t : ℝ) : ℝ :=
  ∑' e : Bond, bondRate L e * (percolationMeasure L t.toNNReal).real (Pv x e)

theorem russo_trunc (L : ℕ) (x : Site) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    HasDerivWithinAt (fT L x n) (gT L x n b) (Set.Ici 0) b := by
  classical
  let F := (inBox_finite n).toFinset
  have hA : IsUpperSet {ω : Bond → Bool | x ∈ cluster (tr n ω) 0} :=
    fun ω η h hω => cluster_mono (tr_mono n h) 0 hω
  have hdep : ∀ ω η : Bond → Bool, (∀ i ∈ F, ω i = η i) →
      (ω ∈ {ω : Bond → Bool | x ∈ cluster (tr n ω) 0} ↔
        η ∈ {ω : Bond → Bool | x ∈ cluster (tr n ω) 0}) := by
    intro ω η h
    have : tr n ω = tr n η := by
      funext e
      by_cases he : InBox n e
      · simp only [tr, he, ite_true]
        exact h e ((inBox_finite n).mem_toFinset.2 he)
      · simp [tr, he]
    simp only [Set.mem_ofPred_eq, this]
  have h := percolationMeasure_russo L F hb hA hdep
  have h2 : gT L x n b = ∑ e ∈ F, bondRate L e *
      (percolationMeasure L b.toNNReal).real (Pn n x e) := by
    unfold gT
    refine tsum_eq_sum fun e he => ?_
    have : ¬ InBox n e := fun hin => he ((inBox_finite n).mem_toFinset.2 hin)
    rw [pn_eq_empty n x this]
    simp
  rw [h2]
  exact h

theorem tendsto_fT (L : ℕ) (x : Site) (N0 : ℕ) (b : ℝ) :
    Tendsto (fun m : ℕ => fT L x (m + N0) b) atTop
      (𝓝 ((twoPoint L b.toNNReal x).toReal)) := by
  classical
  let μ := percolationMeasure L b.toNNReal
  let s : ℕ → Set (Bond → Bool) := fun m => {ω | x ∈ cluster (tr (m + N0) ω) 0}
  have hs : Monotone s := fun m m' hm ω hω =>
    cluster_mono (tr_mono_nat (Nat.add_le_add_right hm N0) ω) 0 hω
  have hU : (⋃ m, s m) = {ω | x ∈ cluster ω 0} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s]
    constructor
    · rintro ⟨m, hm⟩
      exact cluster_mono (tr_le _ ω) 0 hm
    · intro hx
      obtain ⟨n, hn⟩ := exists_tr_of_mem hx
      exact ⟨n, cluster_mono (tr_mono_nat (Nat.le_add_right n N0) ω) 0 hn⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hs
  rw [hU] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  exact h2

/-! ### Uniform convergence of the closed-pivotal series -/

theorem real_bound_of_tail (L : ℕ) {γ : ℝ≥0} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h3 : ∀ β : ℝ≥0, β ≤ γ → ∀ n : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))
    (x : Site) (N0 : ℕ) (hN0 : ∀ i, |x i| ≤ (N0 : ℤ)) {β : ℝ≥0} (hβ : β ≤ γ) (m : ℕ) :
    (percolationMeasure L β).real (Bad0 (m + N0)) ≤ C * Real.exp (-(c * m)) ∧
    (percolationMeasure L β).real (Badx (m + N0) x) ≤ C * Real.exp (-(c * m)) := by
  have hρ : 0 ≤ C * Real.exp (-(c * m)) := mul_nonneg hC (Real.exp_pos _).le
  have hexp : ∀ k : ℕ, m ≤ k → Real.exp (-(c * k)) ≤ Real.exp (-(c * m)) := fun k hk =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hc.le))
  constructor
  · refine ENNReal.toReal_le_of_le_ofReal hρ ?_
    refine (measure_mono ?_).trans ((h3 β hβ (m + N0)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hexp _ (Nat.le_add_right m N0)) hC)))
    rintro ω ⟨y, hy, i, hlt⟩
    refine ⟨y, hy, ?_⟩
    have h1 : ((m + N0 : ℕ) : ℝ) ≤ |(y i : ℝ)| := by exact_mod_cast hlt.le
    have h2 : |(y i : ℝ)| = ‖y i‖ := (Int.norm_eq_abs _).symm
    exact h1.trans (h2 ▸ norm_le_pi_norm y i)
  · refine ENNReal.toReal_le_of_le_ofReal hρ ?_
    have hmp := (measurePreserving_shiftConfig L β (-x)).measure_preimage_equiv
      {ω : Bond → Bool | ∃ y ∈ cluster ω 0, (m : ℝ) ≤ ‖y‖}
    refine (measure_mono ?_).trans ((hmp.le).trans (h3 β hβ m))
    rintro ω ⟨y, hy, i, hlt⟩
    refine ⟨y + -x, ?_, ?_⟩
    · have := (add_mem_cluster_shiftConfig_iff (-x) ω x y).2 hy
      rwa [add_neg_cancel] at this
    · have h4 := abs_sub_abs_le_abs_sub (y i) (x i)
      have h5 := hN0 i
      have h6 : y i + -x i = y i - x i := by ring
      have h7 : (m : ℤ) ≤ |y i + -x i| := by
        rw [h6]
        push_cast at hlt
        linarith
      have h1 : (m : ℝ) ≤ |((y + -x) i : ℝ)| := by
        simp only [Pi.add_apply, Pi.neg_apply]
        exact_mod_cast h7
      have h2 : |(((y + -x) i : ℤ) : ℝ)| = ‖(y + -x) i‖ := (Int.norm_eq_abs _).symm
      exact h1.trans (h2 ▸ norm_le_pi_norm (y + -x) i)

theorem diff_le (μ : Measure (Bond → Bool)) [IsFiniteMeasure μ] (n : ℕ) (x : Site)
    (e : Bond) {ρ : ℝ} (h0 : μ.real (Bad0 n) ≤ ρ) (hx : μ.real (Badx n x) ≤ ρ) :
    |μ.real (Pn n x e) - μ.real (Pv x e)| ≤ 2 * ρ := by
  have h1 : μ.real (Pn n x e) ≤ μ.real (Pv x e) + μ.real (Bad0 n) :=
    (measureReal_mono (pn_sub_pv n x e)).trans (measureReal_union_le _ _)
  have h2 : μ.real (Pv x e) ≤ μ.real (Pn n x e) + μ.real (Bad0 n) + μ.real (Badx n x) := by
    have a := measureReal_mono (μ := μ) (pv_sub_pn n x e)
    have b := measureReal_union_le (μ := μ) (Pn n x e ∪ Bad0 n) (Badx n x)
    have c := measureReal_union_le (μ := μ) (Pn n x e) (Bad0 n)
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem uniform_g {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (x : Site) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h3 : ∀ β : ℝ≥0, β ≤ γ → ∀ n : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))
    (N0 : ℕ) (hN0 : ∀ i, |x i| ≤ (N0 : ℤ)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ b : ℝ, 0 ≤ b → b ≤ γ →
      |gT L x (m + N0) b - gL L x b| ≤ ε := by
  intro ε hε
  have hM := summable_Mfun hL hγ x
  set Mr : Bond → ℝ := fun e => (Mfun L γ x e).toReal with hMr
  have hev : ∀ᶠ s : Finset Bond in atTop, (∑' e, Mr e) - ε / 2 < ∑ e ∈ s, Mr e :=
    hM.hasSum.eventually (lt_mem_nhds (by linarith))
  obtain ⟨S, hS⟩ := hev.exists
  set Js : ℝ := ∑ e ∈ S, bondRate L e with hJs
  have hJs0 : 0 ≤ Js := Finset.sum_nonneg fun e _ => bondRate_nonneg L e
  have hρ0 : Tendsto (fun m : ℕ => C * Real.exp (-(c * m))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => c * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul C
  have hpos : 0 < ε / (4 * (Js + 1)) := by positivity
  obtain ⟨M, hM'⟩ := eventually_atTop.1 (hρ0.eventually (gt_mem_nhds hpos))
  refine ⟨M, fun m hm b hb0 hbγ => ?_⟩
  have hb' : b.toNNReal ≤ γ := Real.toNNReal_le_iff_le_coe.2 hbγ
  set μ := percolationMeasure L b.toNNReal with hμ
  set ρ : ℝ := C * Real.exp (-(c * m)) with hρ
  have hρlt : ρ < ε / (4 * (Js + 1)) := hM' m hm
  have hρ0' : 0 ≤ ρ := mul_nonneg hC (Real.exp_pos _).le
  obtain ⟨t0, tx⟩ := real_bound_of_tail L hc hC h3 x N0 hN0 hb' m
  have hQn (e : Bond) : 0 ≤ bondRate L e * μ.real (Pn (m + N0) x e) ∧
      bondRate L e * μ.real (Pn (m + N0) x e) ≤ Mr e :=
    ⟨mul_nonneg (bondRate_nonneg L e) ENNReal.toReal_nonneg,
      term_le L hb' x (Pn (m + N0) x) (fun a c hac => pn_sub_D (m + N0) x a c hac) e⟩
  have hQ (e : Bond) : 0 ≤ bondRate L e * μ.real (Pv x e) ∧
      bondRate L e * μ.real (Pv x e) ≤ Mr e :=
    ⟨mul_nonneg (bondRate_nonneg L e) ENNReal.toReal_nonneg,
      term_le L hb' x (Pv x) (fun a c hac => pv_sub_D x a c hac) e⟩
  have hsQn : Summable (fun e => bondRate L e * μ.real (Pn (m + N0) x e)) :=
    Summable.of_nonneg_of_le (fun e => (hQn e).1) (fun e => (hQn e).2) hM
  have hsQ : Summable (fun e => bondRate L e * μ.real (Pv x e)) :=
    Summable.of_nonneg_of_le (fun e => (hQ e).1) (fun e => (hQ e).2) hM
  have hdiff : gT L x (m + N0) b - gL L x b = ∑' e, (bondRate L e * μ.real (Pn (m + N0) x e) -
      bondRate L e * μ.real (Pv x e)) := by
    unfold gT gL
    rw [← hsQn.tsum_sub hsQ]
  set w : Bond → ℝ := fun e => if e ∈ S then bondRate L e * (2 * ρ) else Mr e with hw
  have hwS : Summable (fun e => w e - Mr e) :=
    summable_of_ne_finset_zero (s := S) (fun e he => by simp [hw, he])
  have hwsum : Summable w := (hwS.add hM).congr (fun e => sub_add_cancel _ _)
  have hwt : ∑' e, w e = (∑ e ∈ S, (w e - Mr e)) + ∑' e, Mr e := by
    have h1 : ∑' e, w e = ∑' e, ((w e - Mr e) + Mr e) := by simp
    rw [h1, hwS.tsum_add hM, tsum_eq_sum (s := S) (fun e he => by simp [hw, he])]
  have hwS2 : ∑ e ∈ S, (w e - Mr e) = 2 * ρ * Js - ∑ e ∈ S, Mr e := by
    rw [Finset.sum_sub_distrib, hJs, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    simp [hw, he]
    ring
  have hbound : ‖∑' e, (bondRate L e * μ.real (Pn (m + N0) x e) -
      bondRate L e * μ.real (Pv x e))‖ ≤ ∑' e, w e := by
    refine tsum_of_norm_bounded hwsum.hasSum fun e => ?_
    rw [Real.norm_eq_abs]
    by_cases he : e ∈ S
    · simp only [hw, he, ite_true]
      rw [← mul_sub, abs_mul, abs_of_nonneg (bondRate_nonneg L e)]
      exact mul_le_mul_of_nonneg_left (diff_le μ (m + N0) x e t0 tx) (bondRate_nonneg L e)
    · simp only [hw, he, ite_false]
      rw [abs_le]
      constructor <;> linarith [(hQn e).1, (hQn e).2, (hQ e).1, (hQ e).2]
  have hfin : 2 * ρ * Js ≤ ε / 2 := by
    have h1 : ρ * (4 * (Js + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hρlt
    nlinarith
  rw [hdiff, ← Real.norm_eq_abs]
  refine hbound.trans ?_
  rw [hwt, hwS2]
  linarith

end Auxiliary817
end Z6
