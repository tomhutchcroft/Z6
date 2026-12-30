module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting

/-! The bonds meeting a finite set and the bonds avoiding it carry independent configurations; the
cluster event of the set is determined by the former, the exterior clusters by the latter. -/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary538

/-- Bonds with an endpoint in `F`. -/
@[expose] def meets (F : Finset (Fin 6 → ℤ)) (e : Bond) : Prop := ∃ a ∈ F, a ∈ e.1

/-- The configuration restricted to the bonds meeting `F`; every other bond closed. -/
@[expose] noncomputable def openAt (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : Bond → Bool :=
  open Classical in fun e => if meets F e then ω e else false

theorem closeAt_apply (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) :
    closeAt F ω e = (open Classical in if meets F e then false else ω e) := by
  simp only [closeAt, meets]
  congr

theorem cluster_eq_of_agree {F : Finset (Fin 6 → ℤ)} {ω ω' : Bond → Bool} {x : Fin 6 → ℤ}
    (hagree : ∀ e, meets F e → ω e = ω' e) (h : cluster ω x = (F : Set (Fin 6 → ℤ))) :
    cluster ω' x = (F : Set (Fin 6 → ℤ)) := by
  have hx : x ∈ (F : Set (Fin 6 → ℤ)) := h ▸ mem_cluster_self ω x
  have h1 : ∀ y, Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
      ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y → y ∈ (F : Set (Fin 6 → ℤ)) := by
    intro y hy
    induction hy with
    | refl => exact hx
    | @tail u w _ hbc ih =>
      obtain ⟨hne, hb⟩ := hbc
      have hu : u ∈ cluster ω x := h ▸ ih
      have hm : meets F ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
        ⟨u, by simpa using ih, Sym2.mem_mk_left u w⟩
      have hb' := hagree _ hm
      have hw : w ∈ cluster ω x :=
        Relation.ReflTransGen.tail hu ⟨hne, by rw [hb', hb]⟩
      exact h ▸ hw
  have h2 : ∀ y, Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y → Relation.ReflTransGen
      (fun a b => ∃ h : a ≠ b, ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w hab hbc ih =>
      obtain ⟨hne, hb⟩ := hbc
      have hu : u ∈ (F : Set (Fin 6 → ℤ)) := by
        rw [← h]
        exact hab
      have hm : meets F ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
        ⟨u, by simpa using hu, Sym2.mem_mk_left u w⟩
      have hb' := hagree _ hm
      exact Relation.ReflTransGen.tail ih ⟨hne, by rw [← hb', hb]⟩
  ext y
  refine ⟨fun hy => h1 y hy, fun hy => ?_⟩
  have hy' : y ∈ cluster ω x := h ▸ hy
  exact h2 y hy'

theorem cluster_closeAt_eq {F : Finset (Fin 6 → ℤ)} {ω : Bond → Bool} {x : Fin 6 → ℤ}
    (h : ∀ y ∈ cluster ω x, y ∉ F) : cluster (closeAt F ω) x = cluster ω x := by
  classical
  ext y
  constructor
  · intro hy
    have hy0 : Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
        closeAt F ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := hy
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hy0
    obtain ⟨hne, hb⟩ := hab
    refine ⟨hne, ?_⟩
    rw [closeAt_apply] at hb
    by_cases hm : meets F ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    · simp only [hm, ite_true] at hb
      exact absurd hb (by simp)
    · simpa only [hm, ite_false] using hb
  · intro hy
    have hy' : Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
        ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := hy
    induction hy' with
    | refl => exact mem_cluster_self _ x
    | @tail u w hab hbc ih =>
      obtain ⟨hne, hb⟩ := hbc
      have hu : u ∉ F := h u hab
      have hw : w ∉ F := h w (Relation.ReflTransGen.tail hab ⟨hne, hb⟩)
      have hm : ¬ meets F ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
        rintro ⟨a, haF, ha⟩
        rcases Sym2.mem_iff.1 ha with rfl | rfl
        · exact hu haF
        · exact hw haF
      refine Relation.ReflTransGen.tail (ih hab) ⟨hne, ?_⟩
      rw [closeAt_apply]
      simpa only [hm, ite_false] using hb

theorem avoids_of_not_mem {F : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (h : cluster ω 0 = (F : Set (Fin 6 → ℤ))) {x : Fin 6 → ℤ} (hx : x ∉ F) :
    ∀ y ∈ cluster ω x, y ∉ F := by
  intro y hy hyF
  have hy0 : y ∈ cluster ω 0 := h ▸ hyF
  have h1 := cluster_eq_of_mem hy
  have h2 := cluster_eq_of_mem hy0
  apply hx
  have : x ∈ cluster ω 0 := by
    rw [← h2, h1]
    exact mem_cluster_self ω x
  exact_mod_cast h ▸ this

theorem clusters_ne_eq_clustersOff {F : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (h : cluster ω 0 = (F : Set (Fin 6 → ℤ))) :
    {C | C ∈ clusters ω ∧ C ≠ (F : Set (Fin 6 → ℤ))} = clustersOff F ω := by
  ext C
  constructor
  · rintro ⟨⟨x, rfl⟩, hne⟩
    have hx : x ∉ F := by
      intro hxF
      apply hne
      rw [← h]
      exact cluster_eq_of_mem (h ▸ (by exact_mod_cast hxF))
    exact ⟨x, hx, (cluster_closeAt_eq (avoids_of_not_mem h hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [cluster_closeAt_eq (avoids_of_not_mem h hx)]
    refine ⟨⟨x, rfl⟩, fun heq => hx ?_⟩
    have : x ∈ cluster ω x := mem_cluster_self ω x
    rw [heq] at this
    exact_mod_cast this

theorem iIndep_percolation (L : ℕ) (β : ℝ≥0) :
    iIndep (fun e : Bond => MeasurableSpace.comap (fun ω : Bond → Bool => ω e) inferInstance)
      (percolationMeasure L β) := by
  unfold percolationMeasure
  exact (iIndepFun_iff_iIndep (fun _ : Bond => (inferInstance : MeasurableSpace Bool))
    (fun e (ω : Bond → Bool) => ω e) _).1
    (iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id))

theorem lintegral_mul_separated (L : ℕ) (β : ℝ≥0) (F : Finset (Fin 6 → ℤ))
    {f g : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfd : ∀ ω, f ω = f (openAt F ω)) (hgd : ∀ ω, g ω = g (closeAt F ω)) :
    ∫⁻ ω, f ω * g ω ∂percolationMeasure L β =
      (∫⁻ ω, f ω ∂percolationMeasure L β) * ∫⁻ ω, g ω ∂percolationMeasure L β := by
  classical
  let m : Bond → MeasurableSpace (Bond → Bool) := fun e =>
    MeasurableSpace.comap (fun ω : Bond → Bool => ω e) inferInstance
  let S : Set Bond := {e | meets F e}
  have hle : ∀ e, m e ≤ (inferInstance : MeasurableSpace (Bond → Bool)) :=
    fun e => (measurable_pi_apply e).comap_le
  have hind := indep_iSup_of_disjoint hle (iIndep_percolation L β) (S := S) (T := Sᶜ)
    disjoint_compl_right
  have hcoord : ∀ (T : Set Bond) (e : Bond), e ∈ T →
      Measurable[⨆ i ∈ T, m i, inferInstance] (fun ω : Bond → Bool => ω e) := fun T e he =>
    (comap_measurable (fun ω : Bond → Bool => ω e)).mono (le_iSup₂ (f := fun i (_ : i ∈ T) => m i) e he)
      le_rfl
  refine lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (iSup₂_le fun e _ => hle e) (iSup₂_le fun e _ => hle e) hind ?_ ?_
  · have hop : Measurable[⨆ i ∈ S, m i, inferInstance] (openAt F) := by
      refine @measurable_pi_iff _ _ _ (⨆ i ∈ S, m i) _ _ |>.2 fun e => ?_
      by_cases he : meets F e
      · simp only [openAt, he, ite_true]
        exact hcoord S e he
      · simp only [openAt, he, ite_false]
        exact measurable_const
    have : f = f ∘ openAt F := funext hfd
    rw [this]
    exact hf.comp hop
  · have hop : Measurable[⨆ i ∈ Sᶜ, m i, inferInstance] (closeAt F) := by
      refine @measurable_pi_iff _ _ _ (⨆ i ∈ Sᶜ, m i) _ _ |>.2 fun e => ?_
      by_cases he : meets F e
      · simp only [closeAt_apply, he, ite_true]
        exact measurable_const
      · simp only [closeAt_apply, he, ite_false]
        exact hcoord Sᶜ e he
    have : g = g ∘ closeAt F := funext hgd
    rw [this]
    exact hg.comp hop

end Z6.Auxiliary538

end
