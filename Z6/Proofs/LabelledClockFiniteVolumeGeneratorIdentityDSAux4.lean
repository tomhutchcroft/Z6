module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux2

/-!
# Box clusters and the uniform-root average

In a box configuration every cluster of a box site is a finite subset of the box, and the
uniform-root average `∑_r F(K_r)/|K_r|` is the sum of `F` over the box clusters.
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)

/-- An open bond of a box configuration is a box bond. -/
theorem mem_boxBonds_of_ext {box : Finset Site} {η : boxBonds box → Bool} {e : Bond}
    (h : ext box η e = true) : e ∈ boxBonds box := by
  by_contra h'
  simp [ext, h'] at h

/-- The clusters of box sites stay in the box. -/
theorem cluster_ext_subset {box : Finset Site} (η : boxBonds box → Bool) {r : Site}
    (hr : r ∈ box) : cluster (ext box η) r ⊆ box := by
  intro y hy
  change Relation.ReflTransGen _ r y at hy
  induction hy with
  | refl => exact hr
  | @tail a b _ hab _ =>
    obtain ⟨hne, hopen⟩ := hab
    exact mem_boxBonds.1 (mem_boxBonds_of_ext hopen) b (Sym2.mem_mk_right a b)

open Classical in
/-- The cluster of a box site as a finset of box sites. -/
def boxCl (box : Finset Site) (ω : Bond → Bool) (r : Site) : Finset Site :=
  box.filter fun y => y ∈ cluster ω r

theorem coe_boxCl {box : Finset Site} (η : boxBonds box → Bool) {r : Site} (hr : r ∈ box) :
    (boxCl box (ext box η) r : Set Site) = cluster (ext box η) r := by
  ext y
  simp only [boxCl, Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨cluster_ext_subset η hr h, h⟩⟩

theorem mem_boxCl_self {box : Finset Site} (ω : Bond → Bool) {r : Site} (hr : r ∈ box) :
    r ∈ boxCl box ω r := by
  simp [boxCl, hr, mem_cluster_self]

theorem boxCl_eq_iff {box : Finset Site} (ω : Bond → Bool) {r c : Site} (hr : r ∈ box) :
    boxCl box ω r = boxCl box ω c ↔ r ∈ boxCl box ω c := by
  constructor
  · intro h
    rw [← h]
    exact mem_boxCl_self ω hr
  · intro h
    have h' : r ∈ cluster ω c := by
      classical
      unfold boxCl at h
      exact (Finset.mem_filter.1 h).2
    unfold boxCl
    rw [cluster_eq_of_mem h']

open Classical in
/-- The box clusters of a box configuration. -/
def boxClusters (box : Finset Site) (ω : Bond → Bool) : Finset (Finset Site) :=
  box.image (boxCl box ω)

/-- The uniform-root average is the sum over box clusters. -/
theorem sum_rootObs (box : Finset Site) (η : boxBonds box → Bool)
    (Ψ : (Bond → Bool) → Finset Site → ℂ) :
    ∑ r ∈ box, rootObs Ψ r (ext box η) =
      ∑ K ∈ boxClusters box (ext box η), Ψ (ext box η) K := by
  classical
  set ω := ext box η
  have h1 : ∀ r ∈ box, rootObs Ψ r ω = Ψ ω (boxCl box ω r) / ((boxCl box ω r).card : ℂ) := by
    intro r hr
    rw [rootObs, ← coe_boxCl η hr, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    simp [ω]
  rw [Finset.sum_congr rfl h1, boxClusters,
    ← Finset.sum_fiberwise_of_maps_to (g := boxCl box ω) (t := box.image (boxCl box ω))
      (fun r hr => Finset.mem_image_of_mem _ hr)]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hK
  have hfib : box.filter (fun r => boxCl box ω r = boxCl box ω c) = boxCl box ω c := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, h⟩
      exact (boxCl_eq_iff ω hr).1 h
    · intro h
      have hr : r ∈ box := (Finset.mem_filter.1 h).1
      exact ⟨hr, (boxCl_eq_iff ω hr).2 h⟩
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2]), hfib,
    Finset.sum_const, nsmul_eq_mul]
  have hpos : ((boxCl box ω c).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨c, mem_boxCl_self ω hc⟩).ne'
  field_simp

/-- Opening a box bond in the box state opens it in the extended configuration. -/
theorem ext_force_true (box : Finset Site) (η : boxBonds box → Bool) (e : boxBonds box) :
    ext box (PercLib.Probability.FiniteProfile.force e true η) =
      Function.update (ext box η) e.1 true := by
  classical
  funext e'
  by_cases h : e' = e.1
  · subst h
    simp [ext, PercLib.Probability.FiniteProfile.force, e.2]
  · rw [Function.update_of_ne h]
    by_cases h' : e' ∈ boxBonds box
    · have hne : (⟨e', h'⟩ : boxBonds box) ≠ e := fun h'' => h (congrArg Subtype.val h'')
      simp [ext, PercLib.Probability.FiniteProfile.force, h', Function.update, hne]
    · simp [ext, h']

/-- Opening a bond inside one cluster changes no cluster. -/
theorem cluster_update_of_mem {ω : Bond → Bool} {e : Bond} {r : Site}
    (he : ∀ u ∈ e.1, u ∈ cluster ω r) (x : Site) :
    cluster (Function.update ω e true) x = cluster ω x := by
  classical
  refine le_antisymm ?_ (cluster_mono (fun e' => ?_) x)
  · intro y hy
    change Relation.ReflTransGen _ x y at hy
    induction hy with
    | refl => exact mem_cluster_self ω x
    | @tail a b _ hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      by_cases hb : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e
      · have ha : a ∈ cluster ω r := he a (by rw [← hb]; exact Sym2.mem_mk_left a b)
        have hb' : b ∈ cluster ω r := he b (by rw [← hb]; exact Sym2.mem_mk_right a b)
        have hxr : cluster ω x = cluster ω r :=
          (cluster_eq_of_mem ih).symm.trans (cluster_eq_of_mem ha)
        rw [hxr]
        exact hb'
      · rw [Function.update_of_ne hb] at hopen
        exact Relation.ReflTransGen.tail ih ⟨hne, hopen⟩
  · by_cases h : e' = e
    · subst h; simp
    · simp [Function.update_of_ne h]

end Auxiliary2576
end Z6
