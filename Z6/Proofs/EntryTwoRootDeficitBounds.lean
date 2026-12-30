module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.External.BK
import Z6.Evolution.DeficitPositivityAux
public import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Rerooting
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.TreeGraphBounds

/-!
# Exterior deficit bounds for the two-root deficits `q_11^U` and `q_12^U`

entry:positive-losses
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary474

abbrev Site := Fin 6 → ℤ

/-- One open step of a configuration. -/
def Adj (ω : Bond → Bool) (a b : Site) : Prop :=
  ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true

theorem adj_symm {ω : Bond → Bool} {a b : Site} (h : Adj ω a b) : Adj ω b a := by
  obtain ⟨hne, h⟩ := h
  refine ⟨hne.symm, ?_⟩
  have he : (⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ : Bond) =
      ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext Sym2.eq_swap
  rw [he]; exact h

theorem adj_closeAt {D : Finset Site} {ω : Bond → Bool} {a b : Site}
    (h : Adj (closeAt D ω) a b) : a ∉ D ∧ b ∉ D ∧ Adj ω a b := by
  classical
  obtain ⟨hne, hb⟩ := h
  by_cases ht : ∃ v ∈ D, v ∈ s(a, b)
  · exfalso
    have : closeAt D ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = false := by
      simp only [closeAt, ht, ↓reduceIte]
    rw [this] at hb
    exact Bool.false_ne_true hb
  · refine ⟨fun ha => ht ⟨a, ha, Sym2.mem_mk_left a b⟩,
      fun hb' => ht ⟨b, hb', Sym2.mem_mk_right a b⟩, hne, ?_⟩
    have : closeAt D ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
        ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      simp only [closeAt, ht, ↓reduceIte]
    rw [this] at hb
    exact hb

theorem adj_closeAt_of {D : Finset Site} {ω : Bond → Bool} {a b : Site}
    (ha : a ∉ D) (hb : b ∉ D) (h : Adj ω a b) : Adj (closeAt D ω) a b := by
  classical
  obtain ⟨hne, h⟩ := h
  refine ⟨hne, ?_⟩
  have ht : ¬ ∃ v ∈ D, v ∈ s(a, b) := by
    rintro ⟨v, hv, hmem⟩
    rcases Sym2.mem_iff.1 hmem with rfl | rfl
    · exact ha hv
    · exact hb hv
  have : closeAt D ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
    simp only [closeAt, ht, ↓reduceIte]
  rw [this]; exact h

/-- Steps inside a vertex set `Q`, open after closing `D`. -/
def Rq (D : Finset Site) (Q : Site → Prop) (ω : Bond → Bool) (x y : Site) : Prop :=
  Q x ∧ Q y ∧ Adj (closeAt D ω) x y

theorem rq_symm {D : Finset Site} {Q : Site → Prop} {ω : Bond → Bool} {x y : Site}
    (h : Rq D Q ω x y) : Rq D Q ω y x := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨hy, hx, ?_⟩
  obtain ⟨ha, hb, h'⟩ := adj_closeAt h
  exact adj_closeAt_of hb ha (adj_symm h')

theorem rtg_rq_symm {D : Finset Site} {Q : Site → Prop} {ω : Bond → Bool} {x y : Site}
    (h : Relation.ReflTransGen (Rq D Q ω) x y) : Relation.ReflTransGen (Rq D Q ω) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact Relation.ReflTransGen.head (rq_symm hcd) ih

theorem exists_mem_bond (e : Bond) : ∃ z, z ∈ e.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

theorem witness_restricted (D : Finset Site) (Q : Site → Prop) (ω : Bond → Bool) {a b : Site}
    (h : Relation.ReflTransGen (Rq D Q ω) a b) :
    ∃ H : Finset Bond, (∀ e ∈ H, ω e = true) ∧
      (∀ e ∈ H, ∀ z ∈ e.1, Q z ∧ Relation.ReflTransGen (Rq D Q ω) a z) ∧
      (∀ η : Bond → Bool, (∀ e ∈ H, η e = true) → b ∈ cluster (closeAt D η) a) := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, by simp, fun η _ => Relation.ReflTransGen.refl⟩
  | @tail c d hac hcd ih =>
    obtain ⟨H, hHω, hHreach, hHforce⟩ := ih
    obtain ⟨hQc, hQd, hadj⟩ := hcd
    obtain ⟨hcD, hdD, hω⟩ := adj_closeAt hadj
    obtain ⟨hne, hωe⟩ := hω
    let e : Bond := ⟨s(c, d), Sym2.mk_isDiag_iff.not.mpr hne⟩
    refine ⟨insert e H, ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hωe
      · exact hHω f hf
    · intro f hf z hz
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact ⟨hQc, hac⟩
        · exact ⟨hQd, hac.tail ⟨hQc, hQd, hadj⟩⟩
      · exact hHreach f hf z hz
    · intro η hη
      have heη : η e = true := hη e (Finset.mem_insert_self _ _)
      exact (hHforce η fun f hf => hη f (Finset.mem_insert_of_mem hf)).tail
        (adj_closeAt_of hcD hdD ⟨hne, heη⟩)

/-- The exit lemma: a point of the cluster off `U` that is lost after also deleting `C`
is reached from the cluster off `U ∪ C` through a bond into `C` and then outside it. -/
theorem exit_lemma {U C : Finset Site} {ω : Bond → Bool} {v x : Site} (hv : v ∉ U ∪ C)
    (hx : x ∈ cluster (closeAt U ω) v) (hxS : x ∉ cluster (closeAt (U ∪ C) ω) v) :
    ∃ s w, s ∈ cluster (closeAt (U ∪ C) ω) v ∧ w ∈ C ∧ Adj ω s w ∧
      Relation.ReflTransGen (Rq U (· ∉ cluster (closeAt (U ∪ C) ω) v) ω) w x := by
  set S := cluster (closeAt (U ∪ C) ω) v with hS
  have key : ∀ y, y ∈ cluster (closeAt U ω) v → y ∈ S ∨ (y ∉ S ∧ ∃ s w, s ∈ S ∧ w ∉ S ∧
      Adj (closeAt U ω) s w ∧ Relation.ReflTransGen (Rq U (· ∉ S) ω) w y) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      by_cases hbS : b ∈ S
      · exact Or.inl hbS
      · right
        rcases ih with ha | ⟨haS, s, w, hs, hw, hsw, hR⟩
        · exact ⟨hbS, a, b, ha, hbS, hab, Relation.ReflTransGen.refl⟩
        · exact ⟨hbS, s, w, hs, hw, hsw, hR.tail ⟨haS, hbS, hab⟩⟩
  have hnot : ∀ s, s ∈ S → s ∉ U ∪ C := by
    intro s hs
    induction hs with
    | refl => exact hv
    | @tail a b _ hab _ => exact (adj_closeAt hab).2.1
  rcases key x hx with h | ⟨_, s, w, hs, hw, hsw, hR⟩
  · exact absurd h hxS
  · refine ⟨s, w, hs, ?_, (adj_closeAt hsw).2.2, hR⟩
    by_contra hwC
    obtain ⟨hsU, hwU, hω⟩ := adj_closeAt hsw
    apply hw
    exact hs.tail (adj_closeAt_of (hnot s hs) (by simp [hwU, hwC]) hω)

theorem inS_witness {D : Finset Site} {ω : Bond → Bool} {v z : Site}
    (hz : z ∈ cluster (closeAt D ω) v) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ e ∈ F, ∃ z', z' ∈ e.1 ∧ z' ∈ cluster (closeAt D ω) v) ∧
      ∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → z ∈ cluster η v := by
  obtain ⟨F, hFω, hFforce, hFcl⟩ := Auxiliary47.connection_witness hz
  refine ⟨F, hFω, fun e he => ?_, fun η hη => Auxiliary13.mem_cluster_of_closeAt (hFforce η hη)⟩
  obtain ⟨z', hz'⟩ := exists_mem_bond e
  exact ⟨z', hz', hFcl e he z' hz'⟩

theorem connect_data {D : Finset Site} {ω : Bond → Bool} {v s w : Site}
    (hs : s ∈ cluster (closeAt D ω) v) (hsw : Adj ω s w) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ e ∈ F, ∃ z, z ∈ e.1 ∧ z ∈ cluster (closeAt D ω) v) ∧
      ∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → w ∈ cluster η v := by
  classical
  obtain ⟨Fs, hFω, hFt, hFf⟩ := inS_witness hs
  obtain ⟨hne, hωe⟩ := hsw
  let e0 : Bond := ⟨s(s, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
  refine ⟨insert e0 Fs, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hωe
    · exact hFω e he
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨s, Sym2.mem_mk_left s w, hs⟩
    · exact hFt e he
  · intro η hη
    exact (hFf η fun e he => hη e (Finset.mem_insert_of_mem he)).tail
      ⟨hne, hη e0 (Finset.mem_insert_self _ _)⟩

theorem disjoint_of_touch {S : Set Site} {F H : Finset Bond}
    (hF : ∀ e ∈ F, ∃ z, z ∈ e.1 ∧ z ∈ S) (hH : ∀ e ∈ H, ∀ z ∈ e.1, z ∉ S) : Disjoint F H := by
  rw [Finset.disjoint_left]
  intro e heF heH
  obtain ⟨z, hz, hzS⟩ := hF e heF
  exact hH e heH z hz hzS

theorem lost_asym {U C : Finset Site} {ω : Bond → Bool} {v x y : Site} (hv : v ∉ U ∪ C)
    (hx : x ∈ cluster (closeAt U ω) v) (hy : y ∈ cluster (closeAt U ω) v)
    (hxS : x ∉ cluster (closeAt (U ∪ C) ω) v) :
    ∃ w ∈ C,
      ω ∈ DisjointOccurrence {η | w ∈ cluster η v} {η | x ∈ cluster η w ∧ y ∈ cluster η w} ∨
      ω ∈ DisjointOccurrence {η | w ∈ cluster η v ∧ y ∈ cluster η v} {η | x ∈ cluster η w} := by
  classical
  obtain ⟨s, w, hsS, hwC, hsw, hR⟩ := exit_lemma hv hx hxS
  set S := cluster (closeAt (U ∪ C) ω) v with hS
  obtain ⟨F0, hF0ω, hF0t, hF0f⟩ := connect_data hsS hsw
  obtain ⟨Hx, hHxω, hHxr, hHxf⟩ := witness_restricted U (· ∉ S) ω hR
  have hHxavoid : ∀ e ∈ Hx, ∀ z ∈ e.1, z ∉ S := fun e he z hz => (hHxr e he z hz).1
  have hHxf' : ∀ η : Bond → Bool, (∀ e ∈ Hx, η e = true) → x ∈ cluster η w :=
    fun η hη => Auxiliary13.mem_cluster_of_closeAt (hHxf η hη)
  refine ⟨w, hwC, ?_⟩
  by_cases hyS : y ∈ S
  · right
    obtain ⟨Fy, hFyω, hFyt, hFyf⟩ := inS_witness hyS
    refine ⟨F0 ∪ Fy, Hx, ?_, ?_, hHxω, ?_, hHxf'⟩
    · refine disjoint_of_touch (fun e he => ?_) hHxavoid
      rcases Finset.mem_union.1 he with he | he
      · exact hF0t e he
      · exact hFyt e he
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact hF0ω e he
      · exact hFyω e he
    · intro η hη
      exact ⟨hF0f η fun e he => hη e (Finset.mem_union_left _ he),
        hFyf η fun e he => hη e (Finset.mem_union_right _ he)⟩
  · by_cases hRy : Relation.ReflTransGen (Rq U (· ∉ S) ω) w y
    · left
      obtain ⟨Hy, hHyω, hHyr, hHyf⟩ := witness_restricted U (· ∉ S) ω hRy
      refine ⟨F0, Hx ∪ Hy, ?_, hF0ω, ?_, hF0f, ?_⟩
      · refine disjoint_of_touch hF0t (fun e he z hz => ?_)
        rcases Finset.mem_union.1 he with he | he
        · exact hHxavoid e he z hz
        · exact (hHyr e he z hz).1
      · intro e he
        rcases Finset.mem_union.1 he with he | he
        · exact hHxω e he
        · exact hHyω e he
      · intro η hη
        exact ⟨hHxf' η fun e he => hη e (Finset.mem_union_left _ he),
          Auxiliary13.mem_cluster_of_closeAt (hHyf η fun e he => hη e (Finset.mem_union_right _ he))⟩
    · right
      obtain ⟨s', w', hs'S, hw'C, hsw', hR'⟩ := exit_lemma hv hy hyS
      obtain ⟨F1, hF1ω, hF1t, hF1f⟩ := connect_data hs'S hsw'
      obtain ⟨Hy, hHyω, hHyr, hHyf⟩ := witness_restricted U (· ∉ S) ω hR'
      have hd3 : Disjoint Hy Hx := by
        rw [Finset.disjoint_left]
        intro e heY heX
        obtain ⟨z, hz⟩ := exists_mem_bond e
        apply hRy
        have h1 := (hHxr e heX z hz).2
        have h2 := (hHyr e heY z hz).2
        exact (h1.trans (rtg_rq_symm h2)).trans hR'
      refine ⟨F0 ∪ F1 ∪ Hy, Hx, ?_, ?_, hHxω, ?_, hHxf'⟩
      · refine Finset.disjoint_union_left.2 ⟨?_, hd3⟩
        exact disjoint_of_touch (fun e he => by
          rcases Finset.mem_union.1 he with he | he
          · exact hF0t e he
          · exact hF1t e he) hHxavoid
      · intro e he
        rcases Finset.mem_union.1 he with he | he
        · rcases Finset.mem_union.1 he with he | he
          · exact hF0ω e he
          · exact hF1ω e he
        · exact hHyω e he
      · intro η hη
        refine ⟨hF0f η fun e he => hη e (by simp [he]), ?_⟩
        have h1 := hF1f η fun e he => hη e (by simp [he])
        have h2 := Auxiliary13.mem_cluster_of_closeAt (hHyf η fun e he => hη e (by simp [he]))
        exact h1.trans h2

theorem lost_cover {U C : Finset Site} {ω : Bond → Bool} {v x y : Site} (hvU : v ∉ U)
    (hx : x ∈ clusterOff U ω v) (hy : y ∈ clusterOff U ω v)
    (hnot : ¬ (x ∈ clusterOff (U ∪ C) ω v ∧ y ∈ clusterOff (U ∪ C) ω v)) :
    ∃ w ∈ C,
      ω ∈ DisjointOccurrence {η | w ∈ cluster η v} {η | x ∈ cluster η w ∧ y ∈ cluster η w} ∨
      ω ∈ DisjointOccurrence {η | w ∈ cluster η v ∧ y ∈ cluster η v} {η | x ∈ cluster η w} ∨
      ω ∈ DisjointOccurrence {η | w ∈ cluster η v ∧ x ∈ cluster η v} {η | y ∈ cluster η w} := by
  classical
  by_cases hvC : v ∈ C
  · obtain ⟨Fx, hFxω, -, hFxf⟩ := inS_witness (D := U) (ω := ω) (v := v) hx.2
    obtain ⟨Fy, hFyω, -, hFyf⟩ := inS_witness (D := U) (ω := ω) (v := v) hy.2
    refine ⟨v, hvC, Or.inl ⟨∅, Fx ∪ Fy, Finset.disjoint_empty_left _, by simp, ?_, ?_, ?_⟩⟩
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact hFxω e he
      · exact hFyω e he
    · intro η _
      exact Relation.ReflTransGen.refl
    · intro η hη
      exact ⟨hFxf η fun e he => hη e (Finset.mem_union_left _ he),
        hFyf η fun e he => hη e (Finset.mem_union_right _ he)⟩
  · have hv : v ∉ U ∪ C := by simp [hvU, hvC]
    rw [clusterOff_of_notMem hvU] at hx hy
    rw [clusterOff_of_notMem hv] at hnot
    have hx' : x ∈ cluster (closeAt U ω) v := hx
    have hy' : y ∈ cluster (closeAt U ω) v := hy
    by_cases hxS : x ∈ cluster (closeAt (U ∪ C) ω) v
    · have hyS : y ∉ cluster (closeAt (U ∪ C) ω) v := fun h => hnot ⟨hxS, h⟩
      obtain ⟨w, hwC, h | h⟩ := lost_asym hv hy' hx' hyS
      · refine ⟨w, hwC, Or.inl ?_⟩
        have : ({η | y ∈ cluster η w ∧ x ∈ cluster η w} : Set (Bond → Bool)) =
            {η | x ∈ cluster η w ∧ y ∈ cluster η w} := Set.ext fun _ => and_comm
        rwa [this] at h
      · exact ⟨w, hwC, Or.inr (Or.inr h)⟩
    · obtain ⟨w, hwC, h | h⟩ := lost_asym hv hx' hy' hxS
      · exact ⟨w, hwC, Or.inl h⟩
      · exact ⟨w, hwC, Or.inr (Or.inl h)⟩
theorem lost_one {U C : Finset Site} {ω : Bond → Bool} {v x : Site} (hvU : v ∉ U)
    (hx : x ∈ clusterOff U ω v) (hnot : x ∉ clusterOff (U ∪ C) ω v) :
    ∃ w ∈ C, ω ∈ DisjointOccurrence {η | w ∈ cluster η v} {η | x ∈ cluster η w} := by
  classical
  by_cases hvC : v ∈ C
  · obtain ⟨Fx, hFxω, -, hFxf⟩ := inS_witness (D := U) (ω := ω) (v := v) hx.2
    exact ⟨v, hvC, ∅, Fx, Finset.disjoint_empty_left _, by simp, hFxω,
      fun η _ => Relation.ReflTransGen.refl, hFxf⟩
  · have hv : v ∉ U ∪ C := by simp [hvU, hvC]
    rw [clusterOff_of_notMem hvU] at hx
    rw [clusterOff_of_notMem hv] at hnot
    obtain ⟨s, w, hsS, hwC, hsw, hR⟩ := exit_lemma hv hx hnot
    set S := cluster (closeAt (U ∪ C) ω) v with hS
    obtain ⟨F0, hF0ω, hF0t, hF0f⟩ := connect_data hsS hsw
    obtain ⟨Hx, hHxω, hHxr, hHxf⟩ := witness_restricted U (· ∉ S) ω hR
    exact ⟨w, hwC, F0, Hx, disjoint_of_touch hF0t (fun e he z hz => (hHxr e he z hz).1),
      hF0ω, hHxω, hF0f, fun η hη => Auxiliary13.mem_cluster_of_closeAt (hHxf η hη)⟩

/-! ### Probability estimates -/

variable (L : ℕ) (β : ℝ≥0)
theorem measurableSet_mem_cluster_at (v y : Site) :
    MeasurableSet {η : Bond → Bool | y ∈ cluster η v} :=
  Bridge.measurable_cluster v (measurableSet_mem y)
theorem measurable_encard_at (v : Site) :
    Measurable fun η : Bond → Bool => ((cluster η v).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster v)
theorem mem_image_add_iff (K : Set Site) (v w : Site) : w ∈ (· + v) '' K ↔ w - v ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · intro h
    exact ⟨w - v, h, sub_add_cancel w v⟩
theorem measure_mem_cluster (v w : Site) :
    percolationMeasure L β {η | w ∈ cluster η v} = twoPoint L β (w - v) := by
  classical
  have h := lintegral_cluster_add L β 0 v ({A : Set Site | w ∈ A}.indicator 1)
  rw [zero_add] at h
  rw [twoPoint_eq_lintegral, ← lintegral_indicator_one (measurableSet_mem_cluster_at v w)]
  calc ∫⁻ η, {η | w ∈ cluster η v}.indicator 1 η ∂percolationMeasure L β
      = ∫⁻ η, {A : Set Site | w ∈ A}.indicator 1 (cluster η v) ∂percolationMeasure L β := by
        refine lintegral_congr fun η => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    _ = ∫⁻ η, {A : Set Site | w ∈ A}.indicator 1 ((· + v) '' cluster η 0)
          ∂percolationMeasure L β := h
    _ = _ := by
        refine lintegral_congr fun η => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mem_image_add_iff]
theorem lintegral_marked_at (v w : Site) :
    ∫⁻ η in {η | w ∈ cluster η v}, ((cluster η v).encard : ℝ≥0∞) ∂percolationMeasure L β =
      volumeMarkedTwoPoint L β (w - v) := by
  classical
  have h := lintegral_cluster_add L β 0 v
    ({A : Set Site | w ∈ A}.indicator fun A => (A.encard : ℝ≥0∞))
  rw [zero_add] at h
  rw [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster (w - v)),
    ← lintegral_indicator (measurableSet_mem_cluster_at v w)]
  calc ∫⁻ η, {η | w ∈ cluster η v}.indicator (fun η => ((cluster η v).encard : ℝ≥0∞)) η
        ∂percolationMeasure L β
      = ∫⁻ η, ({A : Set Site | w ∈ A}.indicator fun A => (A.encard : ℝ≥0∞)) (cluster η v)
          ∂percolationMeasure L β := by
        refine lintegral_congr fun η => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = ∫⁻ η, ({A : Set Site | w ∈ A}.indicator fun A => (A.encard : ℝ≥0∞))
          ((· + v) '' cluster η 0) ∂percolationMeasure L β := h
    _ = _ := by
        refine lintegral_congr fun η => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_image_add_iff,
          (add_left_injective v).encard_image]
theorem tsum_twoPoint_sub (w : Site) :
    ∑' x, twoPoint L β (x - w) = susceptibility L β := by
  exact ((Equiv.subRight w).tsum_eq (fun x => twoPoint L β x)).trans (tsum_twoPoint L β)
theorem tsum_pair_root (w v : Site) :
    ∑' y, percolationMeasure L β {η | v ∈ cluster η w ∧ y ∈ cluster η w} =
      volumeMarkedTwoPoint L β (v - w) := by
  classical
  rw [← lintegral_marked_at L β w v]
  have h1 : ∀ y, percolationMeasure L β {η | v ∈ cluster η w ∧ y ∈ cluster η w} =
      ∫⁻ η in {η | v ∈ cluster η w}, {η | y ∈ cluster η w}.indicator 1 η
        ∂percolationMeasure L β := by
    intro y
    rw [lintegral_indicator_one (measurableSet_mem_cluster_at w y), Measure.restrict_apply
      (measurableSet_mem_cluster_at w y)]
    congr 1
    ext η
    exact and_comm
  simp_rw [h1]
  rw [← lintegral_tsum fun y => ((measurable_one.indicator
    (measurableSet_mem_cluster_at w y)).aemeasurable)]
  refine lintegral_congr fun η => ?_
  rw [PercLib.Probability.encard_eq_tsum_indicator]
  refine tsum_congr fun y => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
theorem tsum_pair_all (w : Site) :
    ∑' p : Site × Site, percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w} =
      volumeMoment L β 2 := by
  rw [tsum_prod (f := fun x y => percolationMeasure L β
    {η | x ∈ cluster η w ∧ y ∈ cluster η w})]
  have h1 : ∀ x, ∑' y, percolationMeasure L β {η | x ∈ cluster η w ∧ y ∈ cluster η w} =
      volumeMarkedTwoPoint L β (x - w) := fun x => tsum_pair_root L β w x
  simp_rw [h1]
  exact ((Equiv.subRight w).tsum_eq (fun x => volumeMarkedTwoPoint L β x)).trans
    (Auxiliary75.volumeMarked_sum L β)
theorem set_swap (v w y : Site) :
    {η : Bond → Bool | w ∈ cluster η v ∧ y ∈ cluster η v} =
      {η | v ∈ cluster η w ∧ y ∈ cluster η w} := by
  ext η
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_cluster_comm η v w).1 h1, ?_⟩
    rw [cluster_eq_of_mem h1]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_cluster_comm η w v).1 h1, ?_⟩
    rw [cluster_eq_of_mem h1]; exact h2
theorem offMoment_two_eq (U : Finset Site) (v : Site) :
    offMoment L β U 2 v = ∑' p : Site × Site, percolationMeasure L β
      {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v} := by
  rw [Auxiliary47.offMoment_eq_tsum_tuples]
  refine Eq.trans ?_ ((piFinTwoEquiv (fun _ : Fin 2 => Site)).tsum_eq (fun p : Site × Site =>
      percolationMeasure L β {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v}))
  refine tsum_congr fun a => ?_
  congr 1
  ext η
  simp [Fin.forall_fin_two]
theorem upper_conj (v a b : Site) :
    IsUpperSet {η : Bond → Bool | a ∈ cluster η v ∧ b ∈ cluster η v} :=
  (isUpperSet_connection v a).inter (isUpperSet_connection v b)
theorem bk_root (v w x y : Site) :
    percolationMeasure L β (DisjointOccurrence {η | w ∈ cluster η v}
        {η | x ∈ cluster η w ∧ y ∈ cluster η w}) ≤
      twoPoint L β (w - v) *
        percolationMeasure L β {η | x ∈ cluster η w ∧ y ∈ cluster η w} := by
  refine (percolationMeasure_bk L β (isUpperSet_connection v w) (upper_conj w x y)).trans ?_
  rw [measure_mem_cluster]
theorem bk_arm (v w x y : Site) :
    percolationMeasure L β (DisjointOccurrence {η | w ∈ cluster η v ∧ y ∈ cluster η v}
        {η | x ∈ cluster η w}) ≤
      percolationMeasure L β {η | w ∈ cluster η v ∧ y ∈ cluster η v} * twoPoint L β (x - w) := by
  refine (percolationMeasure_bk L β (upper_conj v w y) (isUpperSet_connection w x)).trans ?_
  rw [measure_mem_cluster]

theorem pair_lost_le (U C : Finset Site) (v : Site) (hvU : v ∉ U) (p : Site × Site) :
    percolationMeasure L β {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v} ≤
      percolationMeasure L β
        {η | p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v} +
      ∑ w ∈ C, (twoPoint L β (w - v) *
          percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w} +
        percolationMeasure L β {η | w ∈ cluster η v ∧ p.2 ∈ cluster η v} * twoPoint L β (p.1 - w) +
        percolationMeasure L β {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} *
          twoPoint L β (p.2 - w)) := by
  classical
  set μ := percolationMeasure L β with hμ
  let a (w : Site) : Set (Bond → Bool) := DisjointOccurrence {η | w ∈ cluster η v}
    {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w}
  let b (w : Site) : Set (Bond → Bool) := DisjointOccurrence
    {η | w ∈ cluster η v ∧ p.2 ∈ cluster η v} {η | p.1 ∈ cluster η w}
  let c (w : Site) : Set (Bond → Bool) := DisjointOccurrence
    {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} {η | p.2 ∈ cluster η w}
  have hsub : {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v} ⊆
      {η | p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v} ∪
        ⋃ w ∈ C, (a w ∪ b w ∪ c w) := by
    intro η hη
    by_cases h' : p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v
    · exact Or.inl h'
    · obtain ⟨w, hwC, h | h | h⟩ := lost_cover hvU hη.1 hη.2 h'
      · exact Or.inr (Set.mem_biUnion hwC (Or.inl (Or.inl h)))
      · exact Or.inr (Set.mem_biUnion hwC (Or.inl (Or.inr h)))
      · exact Or.inr (Set.mem_biUnion hwC (Or.inr h))
  calc μ {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v}
      ≤ μ ({η | p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v} ∪
        ⋃ w ∈ C, (a w ∪ b w ∪ c w)) := measure_mono hsub
    _ ≤ μ {η | p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v} +
        μ (⋃ w ∈ C, (a w ∪ b w ∪ c w)) := measure_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (measure_biUnion_finset_le C _).trans (Finset.sum_le_sum fun w _ => ?_)
        refine (measure_union_le _ _).trans ?_
        refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
        · exact bk_root L β v w p.1 p.2
        · exact bk_arm L β v w p.1 p.2
        · exact bk_arm L β v w p.2 p.1

theorem sum_arms (v w : Site) :
    ∑' p : Site × Site, (twoPoint L β (w - v) *
          percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w} +
        percolationMeasure L β {η | w ∈ cluster η v ∧ p.2 ∈ cluster η v} * twoPoint L β (p.1 - w) +
        percolationMeasure L β {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} *
          twoPoint L β (p.2 - w)) =
      twoPoint L β (w - v) * volumeMoment L β 2 +
        2 * (susceptibility L β * volumeMarkedTwoPoint L β (v - w)) := by
  have hA : ∑' p : Site × Site, twoPoint L β (w - v) *
      percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w} =
      twoPoint L β (w - v) * volumeMoment L β 2 := by
    rw [ENNReal.tsum_mul_left, tsum_pair_all]
  have hB : ∑' p : Site × Site,
      percolationMeasure L β {η | w ∈ cluster η v ∧ p.2 ∈ cluster η v} * twoPoint L β (p.1 - w) =
      susceptibility L β * volumeMarkedTwoPoint L β (v - w) := by
    have := Auxiliary47.tsum_pair_mul (fun x => twoPoint L β (x - w))
      (fun y => percolationMeasure L β {η | v ∈ cluster η w ∧ y ∈ cluster η w})
    rw [tsum_twoPoint_sub, tsum_pair_root] at this
    rw [← this]
    refine tsum_congr fun p => ?_
    rw [set_swap, mul_comm]
  have hC : ∑' p : Site × Site,
      percolationMeasure L β {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} * twoPoint L β (p.2 - w) =
      volumeMarkedTwoPoint L β (v - w) * susceptibility L β := by
    have := Auxiliary47.tsum_pair_mul
      (fun x => percolationMeasure L β {η | v ∈ cluster η w ∧ x ∈ cluster η w})
      (fun y => twoPoint L β (y - w))
    rw [tsum_twoPoint_sub, tsum_pair_root] at this
    rw [← this]
    refine tsum_congr fun p => ?_
    rw [set_swap]
  rw [tsum_add, tsum_add, hA, hB, hC]
  ring

theorem moment_two_step (U C : Finset Site) (v : Site) :
    offMoment L β U 2 v ≤ offMoment L β (U ∪ C) 2 v +
      ∑ w ∈ C, (twoPoint L β (w - v) * volumeMoment L β 2 +
        2 * (susceptibility L β * volumeMarkedTwoPoint L β (v - w))) := by
  by_cases hvU : v ∈ U
  · rw [offMoment_of_mem L β hvU (by norm_num)]
    exact bot_le
  · rw [offMoment_two_eq, offMoment_two_eq]
    calc _ ≤ ∑' p : Site × Site, (percolationMeasure L β
          {η | p.1 ∈ clusterOff (U ∪ C) η v ∧ p.2 ∈ clusterOff (U ∪ C) η v} +
          ∑ w ∈ C, (twoPoint L β (w - v) *
            percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w} +
          percolationMeasure L β {η | w ∈ cluster η v ∧ p.2 ∈ cluster η v} *
            twoPoint L β (p.1 - w) +
          percolationMeasure L β {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} *
            twoPoint L β (p.2 - w))) := tsum_le_tsum fun p => pair_lost_le L β U C v hvU p
      _ = _ := by
        rw [tsum_add, Summable.tsum_finsetSum (fun w _ => CompleteLattice.summable)]
        simp_rw [sum_arms]

theorem single_lost_le (U C : Finset Site) (v : Site) (hvU : v ∉ U) (x : Site) :
    twoPointOff L β U v x ≤ twoPointOff L β (U ∪ C) v x +
      ∑ w ∈ C, twoPoint L β (w - v) * twoPoint L β (x - w) := by
  classical
  set μ := percolationMeasure L β with hμ
  let a (w : Site) : Set (Bond → Bool) := DisjointOccurrence {η | w ∈ cluster η v}
    {η | x ∈ cluster η w}
  have hsub : {η | x ∈ clusterOff U η v} ⊆
      {η | x ∈ clusterOff (U ∪ C) η v} ∪ ⋃ w ∈ C, a w := by
    intro η hη
    by_cases h' : x ∈ clusterOff (U ∪ C) η v
    · exact Or.inl h'
    · obtain ⟨w, hwC, h⟩ := lost_one hvU hη h'
      exact Or.inr (Set.mem_biUnion hwC h)
  unfold twoPointOff
  calc μ {η | x ∈ clusterOff U η v}
      ≤ μ ({η | x ∈ clusterOff (U ∪ C) η v} ∪ ⋃ w ∈ C, a w) := measure_mono hsub
    _ ≤ μ {η | x ∈ clusterOff (U ∪ C) η v} + μ (⋃ w ∈ C, a w) := measure_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (measure_biUnion_finset_le C _).trans (Finset.sum_le_sum fun w _ => ?_)
        refine (percolationMeasure_bk L β (isUpperSet_connection v w)
          (isUpperSet_connection w x)).trans ?_
        rw [measure_mem_cluster, measure_mem_cluster]

theorem moment_one_step (U C : Finset Site) (v : Site) :
    offMoment L β U 1 v ≤ offMoment L β (U ∪ C) 1 v +
      ∑ w ∈ C, twoPoint L β (w - v) * susceptibility L β := by
  by_cases hvU : v ∈ U
  · rw [offMoment_of_mem L β hvU (by norm_num)]
    exact bot_le
  · rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
    calc _ ≤ ∑' x, (twoPointOff L β (U ∪ C) v x +
          ∑ w ∈ C, twoPoint L β (w - v) * twoPoint L β (x - w)) :=
          tsum_le_tsum fun x => single_lost_le L β U C v hvU x
      _ = _ := by
        rw [tsum_add, Summable.tsum_finsetSum (fun w _ => CompleteLattice.summable)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ENNReal.tsum_mul_left, tsum_twoPoint_sub]

/-- The cluster functional whose expectation dominates the restored deficit. -/
noncomputable def fK (g : Site → ℝ≥0∞) (K : Set Site) : ℝ≥0∞ :=
  (K.encard : ℝ≥0∞) * ∑' w, K.indicator g w

theorem fK_mono (g : Site → ℝ≥0∞) {K K' : Set Site} (h : K ⊆ K') : fK g K ≤ fK g K' := by
  unfold fK
  gcongr

theorem lintegral_fK (g : Site → ℝ≥0∞) (u : Site) :
    ∫⁻ η, fK g (cluster η u) ∂percolationMeasure L β =
      ∑' w, g w * volumeMarkedTwoPoint L β (w - u) := by
  classical
  have h1 : ∀ η : Bond → Bool, fK g (cluster η u) = ∑' w,
      {η' : Bond → Bool | w ∈ cluster η' u}.indicator
        (fun η' => ((cluster η' u).encard : ℝ≥0∞) * g w) η := by
    intro η
    unfold fK
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    by_cases h : w ∈ cluster η u <;> simp [h]
  simp_rw [h1]
  rw [lintegral_tsum fun w => ((measurable_encard_at u).mul_const (g w)).indicator
    (measurableSet_mem_cluster_at u w) |>.aemeasurable]
  refine tsum_congr fun w => ?_
  rw [lintegral_indicator (measurableSet_mem_cluster_at u w),
    lintegral_mul_const _ (measurable_encard_at u), lintegral_marked_at, mul_comm]

theorem prb_mem {U : Finset Site} {u : Site} {C : Auxiliary270.ExteriorSet U}
    (h : Auxiliary270.prb L β U u C ≠ 0) : u ∈ C.val := by
  by_contra hu
  apply h
  unfold Auxiliary270.prb
  have : Auxiliary270.clusterEvent U u C.val = ∅ := by
    ext η
    simp only [Auxiliary270.clusterEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have := mem_cluster_self (closeAt U η) u
    rw [heq] at this
    exact hu this
  rw [this, measure_empty]

theorem Dis_zero_of_mem (D : Finset Site) (p : ℕ) (u v : Site) (hu : u ∈ D) :
    Auxiliary271.Dis L β D 1 p u v = 0 := by
  simp [Auxiliary271.Dis, Auxiliary271.Phi, clusterOff_of_mem hu]

theorem main_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (hu : u ∉ U) (p : ℕ) (hp : p ≠ 0) (g : Site → ℝ≥0∞)
    (hstep : ∀ C : Finset Site,
      offMoment L β U p v ≤ offMoment L β (U ∪ C) p v + ∑ w ∈ C, g w) :
    offMoment L β U 1 u * offMoment L β U p v ≤ Auxiliary271.Dis L β U 1 p u v +
      ∑' w, g w * volumeMarkedTwoPoint L β (w - u) := by
  classical
  have hci : Auxiliary270.CondInd L β := fun C x E hE => cluster_conditioning_indep L β C x hE
  let w0 : {x : Site // x ∉ U} := ⟨u, hu⟩
  have hD := Auxiliary271.Dis_decomp hβ hci U w0 1 p one_ne_zero hp u v
  have hM := Auxiliary271.moment_decomp hβ hci U w0 1 one_ne_zero u
  have hD' : Auxiliary271.Dis L β U 1 p u v = ∑' C : Auxiliary270.ExteriorSet U, Auxiliary270.prb L β U u C *
      (Auxiliary270.restoredVolume 1 C.val u * offMoment L β (U ∪ C.val) p v) := by
    rw [hD]
    refine tsum_congr fun C => ?_
    show Auxiliary270.prb L β U u C * _ = _
    by_cases h0 : Auxiliary270.prb L β U u C = 0
    · simp [h0]
    · have huC := prb_mem L β h0
      rw [Dis_zero_of_mem L β _ p u v (Finset.mem_union_right _ huC),
        offMoment_of_mem L β (Finset.mem_union_right _ huC) one_ne_zero]
      simp
  have hM' : offMoment L β U 1 u = ∑' C : Auxiliary270.ExteriorSet U,
      Auxiliary270.prb L β U u C * Auxiliary270.restoredVolume 1 C.val u := by
    rw [hM]
    refine tsum_congr fun C => ?_
    show Auxiliary270.prb L β U u C * _ = _
    by_cases h0 : Auxiliary270.prb L β U u C = 0
    · simp [h0]
    · have huC := prb_mem L β h0
      rw [offMoment_of_mem L β (Finset.mem_union_right _ huC) one_ne_zero]
      simp
  have hR : ∑' C : Auxiliary270.ExteriorSet U, Auxiliary270.prb L β U u C * Auxiliary270.restoredVolume 1 C.val u *
      ∑ w ∈ C.val, g w = ∫⁻ η, fK g (cluster (closeAt U η) u) ∂percolationMeasure L β := by
    rw [Auxiliary270.lintegral_f_cluster hβ U w0]
    unfold Auxiliary270.Fm
    refine tsum_congr fun C => ?_
    by_cases h0 : Auxiliary270.prb L β U u C = 0
    · have h0' : Auxiliary270.prb L β U w0 C = 0 := h0
      simp [h0, h0']
    · have huC := prb_mem L β h0
      have hs : ∑' w, ((C.val : Finset Site) : Set Site).indicator g w = ∑ w ∈ C.val, g w := by
        rw [tsum_eq_sum (s := C.val)]
        · exact Finset.sum_congr rfl fun w hw => Set.indicator_of_mem (by simpa using hw) _
        · intro w hw
          exact Set.indicator_of_notMem (by simpa using hw) _
      simp only [Auxiliary270.restoredVolume, huC, ite_true, pow_one, fK, hs]
      exact mul_assoc _ _ _
  calc offMoment L β U 1 u * offMoment L β U p v
      = ∑' C : Auxiliary270.ExteriorSet U, Auxiliary270.prb L β U u C * Auxiliary270.restoredVolume 1 C.val u *
          offMoment L β U p v := by
        rw [hM', ENNReal.tsum_mul_right]
    _ ≤ ∑' C : Auxiliary270.ExteriorSet U, (Auxiliary270.prb L β U u C * (Auxiliary270.restoredVolume 1 C.val u *
          offMoment L β (U ∪ C.val) p v) + Auxiliary270.prb L β U u C * Auxiliary270.restoredVolume 1 C.val u *
            ∑ w ∈ C.val, g w) := by
        refine tsum_le_tsum fun C => ?_
        calc _ ≤ Auxiliary270.prb L β U u C * Auxiliary270.restoredVolume 1 C.val u *
              (offMoment L β (U ∪ C.val) p v + ∑ w ∈ C.val, g w) := by gcongr; exact hstep _
          _ = _ := by ring
    _ ≤ _ := by
        rw [tsum_add, ← hD', hR]
        gcongr
        refine (lintegral_mono fun η => ?_).trans_eq (lintegral_fK L β g u)
        exact fK_mono g (fun y hy => Auxiliary13.mem_cluster_of_closeAt hy)

theorem deficit_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (p : ℕ) (hp : p ≠ 0) (g : Site → ℝ≥0∞)
    (hstep : ∀ C : Finset Site,
      offMoment L β U p v ≤ offMoment L β (U ∪ C) p v + ∑ w ∈ C, g w)
    (b : ℝ≥0∞) (hb : b < ⊤)
    (hR : ∑' w, g w * volumeMarkedTwoPoint L β (w - u) ≤ b) :
    offDeficit L β U 1 p u v ≤ b.toReal := by
  rw [Auxiliary271.offDeficit_eq]
  by_cases hu : u ∈ U
  · rw [offMoment_of_mem L β hu one_ne_zero, Dis_zero_of_mem L β U p u v hu]
    simp
  · have h1 := main_bound hβ U u v hu p hp g hstep
    have hDis : Auxiliary271.Dis L β U 1 p u v < ⊤ := Auxiliary271.Dis_lt_top hβ U 1 p le_rfl (Nat.pos_of_ne_zero hp) u v
    have h2 : offMoment L β U 1 u * offMoment L β U p v ≤ Auxiliary271.Dis L β U 1 p u v + b :=
      h1.trans (by gcongr)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hDis.ne, hb.ne⟩) h2
    rw [ENNReal.toReal_add hDis.ne hb.ne, ENNReal.toReal_mul] at h3
    linarith

theorem addConv_eq_tsum (f g : Site → ℝ≥0∞) (z : Site) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : Site ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem marked_le_chi (x : Site) : volumeMarkedTwoPoint L β x ≤ susceptibility L β := by
  unfold volumeMarkedTwoPoint susceptibility
  exact setLIntegral_le_lintegral _ _

end Auxiliary474

/-- The deleted sets and zero values at deleted roots are those of offDeficit. The dominating kernels
are full-space convolutions and are finite below criticality. -/
theorem entry_two_root_deficit_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    let χ := susceptibility L β
    let h := volumeMarkedTwoPoint L β
    let hτ := h ⋆ᵣ₊ twoPoint L β
    let b₁ := χ * hτ (v - u)
    let b₂ := 2 * χ * (h ⋆ᵣ₊ h) (v - u) + volumeMoment L β 2 * hτ (v - u)
    b₁ < ⊤ ∧ b₂ < ⊤ ∧
    offDeficit L β U 1 1 u v ≤ b₁.toReal ∧ offDeficit L β U 1 2 u v ≤ b₂.toReal := by
  intro χ h hτ b₁ b₂
  have hχ : χ < ⊤ := susceptibility_lt_top hβ
  have hm2 : volumeMoment L β 2 < ⊤ := volumeMoment_lt_top hβ 2
  have hsum : ∑' x, h x = volumeMoment L β 2 := Auxiliary75.volumeMarked_sum L β
  have e1 : hτ (v - u) = ∑' y, h y * twoPoint L β (v - u - y) := Auxiliary474.addConv_eq_tsum _ _ _
  have e2 : (h ⋆ᵣ₊ h) (v - u) = ∑' y, h y * h (v - u - y) := Auxiliary474.addConv_eq_tsum _ _ _
  have hτle : hτ (v - u) ≤ volumeMoment L β 2 := by
    rw [e1, ← hsum]
    exact tsum_le_tsum fun y => by
      calc h y * twoPoint L β (v - u - y) ≤ h y * 1 := by gcongr; exact twoPoint_le_one L β _
        _ = h y := mul_one _
  have hhle : (h ⋆ᵣ₊ h) (v - u) ≤ volumeMoment L β 2 * χ := by
    rw [e2, ← hsum, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun y => by gcongr; exact Auxiliary474.marked_le_chi L β _
  have hb₁ : b₁ < ⊤ := ENNReal.mul_lt_top hχ ((hτle.trans_lt hm2))
  have hb₂ : b₂ < ⊤ := by
    refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top hm2 (hτle.trans_lt hm2)⟩
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hχ)
      (hhle.trans_lt (ENNReal.mul_lt_top hm2 hχ))
  have hsub : ∀ y : Fin 6 → ℤ, v - (y + u) = v - u - y := fun y => by abel
  refine ⟨hb₁, hb₂, ?_, ?_⟩
  · refine Auxiliary474.deficit_le hβ U u v 1 one_ne_zero (fun w => twoPoint L β (w - v) * χ)
      (fun C => Auxiliary474.moment_one_step L β U C v) b₁ hb₁ ?_
    have : b₁ = ∑' w, (twoPoint L β (w - v) * χ) * volumeMarkedTwoPoint L β (w - u) := by
      rw [← (Equiv.addRight u).tsum_eq]
      simp only [b₁, e1, Equiv.coe_addRight, add_sub_cancel_right, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [Auxiliary13.twoPoint_sub_comm L β (y + u) v, hsub]
      ring
    exact this.ge
  · refine Auxiliary474.deficit_le hβ U u v 2 two_ne_zero
      (fun w => twoPoint L β (w - v) * volumeMoment L β 2 + 2 * (χ * h (v - w)))
      (fun C => Auxiliary474.moment_two_step L β U C v) b₂ hb₂ ?_
    have : b₂ = ∑' w, (twoPoint L β (w - v) * volumeMoment L β 2 + 2 * (χ * h (v - w))) *
        volumeMarkedTwoPoint L β (w - u) := by
      rw [← (Equiv.addRight u).tsum_eq]
      simp only [b₂, e1, e2, Equiv.coe_addRight, add_sub_cancel_right, ← ENNReal.tsum_mul_left,
        ← tsum_add]
      refine tsum_congr fun y => ?_
      rw [Auxiliary13.twoPoint_sub_comm L β (y + u) v, hsub]
      ring
    exact this.ge

end Z6
end
