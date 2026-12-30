module

public import Z6.TwoPoint.Defs

/-!
# Closing one bond, and the largest origin component
Source: `tp:prefix`, and the orientation step of `tp:switch`.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

/-- One open bond joins its ends. -/
theorem step_mem {ω : Config} {e : Bond} (he : ω e = true) {x y z : Pt}
    (hxy : y ∈ cluster ω x) (h : e.1 = s(y, z)) : z ∈ cluster ω x := by
  have hne : y ≠ z := fun hh => e.2 (by rw [h]; exact Sym2.mk_isDiag_iff.2 hh)
  refine Relation.ReflTransGen.tail hxy ⟨hne, ?_⟩
  have : (⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e := Subtype.ext h.symm
  rw [this]; exact he

theorem cluster_update_subset (ω : Config) (e : Bond) (x : Pt) :
    cluster (Function.update ω e false) x ⊆ cluster ω x := by
  refine cluster_mono (fun f => ?_) x
  by_cases hf : f = e
  · subst hf; simp
  · simp [Function.update_of_ne hf]

/-- A connection either survives closing `{a, b}` or passes through it. -/
theorem cut_cases {ω : Config} {e : Bond} {a b x y : Pt} (hab : e.1 = s(a, b))
    (h : y ∈ cluster ω x) :
    y ∈ cluster (Function.update ω e false) x ∨
    (a ∈ cluster (Function.update ω e false) x ∧ y ∈ cluster (Function.update ω e false) b) ∨
    (b ∈ cluster (Function.update ω e false) x ∧ y ∈ cluster (Function.update ω e false) a) := by
  have h' : Relation.ReflTransGen (fun a b : Pt => ∃ h : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := h
  induction h' with
  | refl => exact Or.inl (mem_cluster_self _ _)
  | @tail y z hy hyz ih =>
    obtain ⟨hne, ho⟩ := hyz
    by_cases hf : (⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e
    · have hs : s(y, z) = s(a, b) := by rw [← hab, ← hf]
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih hy with h | h | h
        · exact Or.inr (Or.inl ⟨h, mem_cluster_self _ _⟩)
        · exact Or.inr (Or.inl ⟨h.1, mem_cluster_self _ _⟩)
        · exact Or.inl h.1
      · rcases ih hy with h | h | h
        · exact Or.inr (Or.inr ⟨h, mem_cluster_self _ _⟩)
        · exact Or.inl h.1
        · exact Or.inr (Or.inr ⟨h.1, mem_cluster_self _ _⟩)
    · have go : ∀ w : Pt, y ∈ cluster (Function.update ω e false) w →
          z ∈ cluster (Function.update ω e false) w := fun w hw =>
        Relation.ReflTransGen.tail hw ⟨hne, by rw [Function.update_of_ne hf]; exact ho⟩
      rcases ih hy with h | h | h
      · exact Or.inl (go _ h)
      · exact Or.inr (Or.inl ⟨h.1, go _ h.2⟩)
      · exact Or.inr (Or.inr ⟨h.1, go _ h.2⟩)

/-- Orientation of a separating bond. -/
theorem pivotal_ends {ω : Config} {e : Bond} {x y : Pt} (he : e ∈ pivotalBonds ω x y) :
    ∃ u v : Pt, e.1 = s(u, v) ∧ u ∈ cluster (Function.update ω e false) x ∧
      y ∈ cluster (Function.update ω e false) v := by
  obtain ⟨a, b, hab⟩ : ∃ a b, e.1 = s(a, b) := by
    induction h : e.1 using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  rcases cut_cases hab he.2.1 with h | h | h
  · exact absurd h he.2.2
  · exact ⟨a, b, hab, h.1, h.2⟩
  · exact ⟨b, a, by rw [hab, Sym2.eq_swap], h.1, h.2⟩

/-- Only one end lies on the origin side. -/
theorem pivotal_far {ω : Config} {e : Bond} {x y u v : Pt} (he : e ∈ pivotalBonds ω x y)
    (h : e.1 = s(u, v)) (hu : u ∈ cluster (Function.update ω e false) x) :
    v ∉ cluster (Function.update ω e false) x ∧
      y ∈ cluster (Function.update ω e false) v := by
  have hy : y ∈ cluster (Function.update ω e false) v := by
    rcases cut_cases h he.2.1 with h | h | h
    · exact absurd h he.2.2
    · exact h.2
    · exact absurd (cluster_eq_of_mem hu ▸ h.2) he.2.2
  exact ⟨fun hv => he.2.2 (cluster_eq_of_mem hv ▸ hy), hy⟩

/-- Closing a bond that misses the cluster changes nothing. -/
theorem cluster_update_of_not_touch {ω : Config} {f : Bond} {x : Pt}
    (h : ∀ y ∈ f.1, y ∉ cluster ω x) :
    cluster ω x ⊆ cluster (Function.update ω f false) x := by
  intro y hy
  have h' : Relation.ReflTransGen (fun a b : Pt => ∃ h : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := hy
  induction h' with
  | refl => exact mem_cluster_self _ _
  | @tail y z hy' hyz ih =>
    obtain ⟨hne, ho⟩ := hyz
    refine Relation.ReflTransGen.tail (ih hy') ⟨hne, ?_⟩
    rw [Function.update_of_ne]
    · exact ho
    · intro hh
      exact h y (by rw [← hh]; exact Sym2.mem_mk_left y z) hy'

theorem pivotal_ends_mem {ω : Config} {e : Bond} {x y w : Pt} (he : e ∈ pivotalBonds ω x y)
    (hw : w ∈ e.1) : w ∈ cluster ω x := by
  obtain ⟨u, v, huv, hu, -⟩ := pivotal_ends he
  have hu' := cluster_update_subset ω e x hu
  rw [huv] at hw
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · exact hu'
  · exact step_mem he.1 hu' huv

/-- Source: `tp:prefix`. -/
theorem maximalPrefix_proof (ω : Config) (hfin : (cluster ω 0).Finite) (x : Pt)
    (S : Finset Bond) (hS : ∀ f ∈ S, f ∈ pivotalBonds ω 0 x)
    (e : Bond) (he : e ∈ S)
    (hmax : ∀ f ∈ S, (originSide ω f).ncard ≤ (originSide ω e).ncard) :
    ∃ u : Pt, u ∈ e.1 ∧ u ∈ originSide ω e ∧
      (∀ f ∈ S, f ≠ e → f ∈ pivotalBonds (Function.update ω e false) 0 u) ∧
      S.card ≤ 1 + pivotalDist (Function.update ω e false) 0 u := by
  have hep := hS e he
  obtain ⟨u, v, huv, hu, hx⟩ := pivotal_ends hep
  have key : ∀ f ∈ S, f ≠ e → f ∈ pivotalBonds (Function.update ω e false) 0 u := by
    intro f hf hfe
    have hfp := hS f hf
    refine ⟨by rw [Function.update_of_ne hfe]; exact hfp.1, hu, fun hcon => ?_⟩
    have hcomm : Function.update (Function.update ω e false) f false =
        Function.update (Function.update ω f false) e false :=
      Function.update_comm (Ne.symm hfe) _ _ _
    have hsub : ∀ z, cluster (Function.update (Function.update ω e false) f false) z ⊆
        cluster (Function.update ω f false) z := fun z => by
      rw [hcomm]; exact cluster_update_subset _ _ _
    have hvf : v ∈ cluster (Function.update ω f false) 0 :=
      step_mem (e := e) (by rw [Function.update_of_ne (Ne.symm hfe)]; exact hep.1)
        (hsub 0 hcon) huv
    have hxv : x ∉ cluster (Function.update (Function.update ω e false) f false) v :=
      fun h => hfp.2.2 (cluster_eq_of_mem hvf ▸ hsub v h)
    have hfv : f ∈ pivotalBonds (Function.update ω e false) v x :=
      ⟨by rw [Function.update_of_ne hfe]; exact hfp.1, hx, hxv⟩
    have hmiss : ∀ y ∈ f.1, y ∉ cluster (Function.update ω e false) 0 := by
      intro y hy hy0
      have h1 := cluster_eq_of_mem (pivotal_ends_mem hfv hy)
      have h2 := cluster_eq_of_mem hy0
      exact hep.2.2 (by rw [← h2, h1]; exact hx)
    have hlt : originSide ω e ⊂ originSide ω f := by
      refine ⟨fun y hy => hsub 0 (cluster_update_of_not_touch hmiss hy), fun h => ?_⟩
      exact (pivotal_far hep huv hu).1 (h hvf)
    exact absurd (hmax f hf) (not_le.2 (Set.ncard_lt_ncard hlt
      (hfin.subset (cluster_update_subset ω f 0))))
  refine ⟨u, by rw [huv]; exact Sym2.mem_mk_left u v, hu, key, ?_⟩
  have h1 : (S.erase e).card ≤ pivotalDist (Function.update ω e false) 0 u := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun f hf => by
      have := Finset.mem_erase.1 (Finset.mem_coe.1 hf)
      exact key f this.2 this.1) (pivotalBonds_finite hu)
  rw [Finset.card_erase_of_mem he] at h1
  omega

end Z6.TwoPoint.Switching
end
