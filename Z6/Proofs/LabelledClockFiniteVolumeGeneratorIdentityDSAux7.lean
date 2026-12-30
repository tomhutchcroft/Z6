module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux5
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.FiniteExteriorDeficitIntensityDerivativeAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3

/-!
# Box clusters off a deleted set: Markov property and opening sums

In the free box the cluster `K_x^V` of a root off `V` is a finset of box sites. The event `K_x^V =
A` depends only on the bonds meeting `A`, so it is independent of the configuration off `V ∪ A`
(spatial Markov property). Opening one closed box bond changes `K_x^V` only when the bond joins it
to another cluster `K_z^V`, and then appends that cluster; summing the bond rates gives the
attachment weights.
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

/-- Independence for a real and a complex observable on complementary coordinates. -/
theorem p3_sum_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (q : ι → ℝ) (F : (ι → Bool) → ℝ) (G : (ι → Bool) → ℂ)
    (hF : ∀ ω ω', (∀ e, p e → ω e = ω' e) → F ω = F ω')
    (hG : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → G ω = G ω') :
    ∑ ω, (weight q ω : ℂ) * ((F ω : ℂ) * G ω) =
      (∑ ω, (weight q ω : ℂ) * F ω) * ∑ ω, (weight q ω : ℂ) * G ω := by
  have h1 := Auxiliary553.sum_indep p q F (fun ω => (G ω).re) hF fun ω ω' h => by rw [hG ω ω' h]
  have h2 := Auxiliary553.sum_indep p q F (fun ω => (G ω).im) hF fun ω ω' h => by rw [hG ω ω' h]
  have e1 : (∑ ω, (weight q ω : ℂ) * F ω) = ((∑ ω, weight q ω * F ω : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
    have a1 : ∀ ω, ((weight q ω : ℂ) * ((F ω : ℂ) * G ω)).re = weight q ω * (F ω * (G ω).re) :=
      fun ω => by simp [Complex.mul_re]
    have a2 : ∀ ω, ((weight q ω : ℂ) * G ω).re = weight q ω * (G ω).re :=
      fun ω => by simp [Complex.mul_re]
    simp only [a1, a2]
    exact h1
  · rw [Complex.im_ofReal_mul, Complex.im_sum, Complex.im_sum]
    have a1 : ∀ ω, ((weight q ω : ℂ) * ((F ω : ℂ) * G ω)).im = weight q ω * (F ω * (G ω).im) :=
      fun ω => by simp [Complex.mul_im]
    have a2 : ∀ ω, ((weight q ω : ℂ) * G ω).im = weight q ω * (G ω).im :=
      fun ω => by simp [Complex.mul_im]
    simp only [a1, a2]
    exact h2

theorem p3_closeAt_le (V : Finset Site) (ω : Bond → Bool) : closeAt V ω ≤ ω := by
  intro e
  unfold closeAt
  split_ifs <;> simp

theorem p3_closeAt_anti {V W : Finset Site} (h : V ⊆ W) (ω : Bond → Bool) :
    closeAt W ω ≤ closeAt V ω := by
  intro e
  unfold closeAt
  by_cases h1 : ∃ a ∈ W, a ∈ e.1
  · simp [h1]
  · have h2 : ¬ ∃ a ∈ V, a ∈ e.1 := fun ⟨a, ha, hae⟩ => h1 ⟨a, h ha, hae⟩
    simp [h1, h2]

theorem p3_closeAt_union_eq {V A : Finset Site} {ω : Bond → Bool} {e : Bond}
    (h : ∀ u ∈ e.1, u ∉ A) : closeAt (V ∪ A) ω e = closeAt V ω e := by
  have hiff : (∃ c ∈ V ∪ A, c ∈ e.1) ↔ (∃ c ∈ V, c ∈ e.1) := by
    constructor
    · rintro ⟨c, hc, hce⟩
      rcases Finset.mem_union.1 hc with hc | hc
      · exact ⟨c, hc, hce⟩
      · exact absurd hc (h c hce)
    · rintro ⟨c, hc, hce⟩
      exact ⟨c, Finset.mem_union_left _ hc, hce⟩
  unfold closeAt
  simp only [hiff]

/-- Clusters depend only on the bonds meeting a set containing them. -/
theorem p3_cluster_agree {ω ω' : Bond → Bool} {S : Set Site} {x : Site}
    (hag : ∀ e : Bond, (∃ a ∈ S, a ∈ e.1) → ω e = ω' e) (hS : cluster ω x ⊆ S) :
    cluster ω' x = cluster ω x := by
  have h1 : cluster ω' x ⊆ cluster ω x := by
    intro y hy
    induction hy with
    | refl => exact mem_cluster_self ω x
    | @tail a b _ hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      have h := hag ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ ⟨a, hS ih, Sym2.mem_mk_left a b⟩
      exact Relation.ReflTransGen.tail ih ⟨hne, h.trans hopen⟩
  refine le_antisymm h1 ?_
  intro y hy
  induction hy with
  | refl => exact mem_cluster_self ω' x
  | @tail a b hxa hab ih =>
    obtain ⟨hne, hopen⟩ := hab
    have h := hag ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ ⟨a, hS hxa, Sym2.mem_mk_left a b⟩
    exact Relation.ReflTransGen.tail ih ⟨hne, h.symm.trans hopen⟩

theorem p3_clusterOff_of_not_mem {V : Finset Site} {x : Site} (hxV : x ∉ V)
    (ω : Bond → Bool) : clusterOff V ω x = cluster (closeAt V ω) x := by
  ext y
  simp [clusterOff, hxV]

theorem p3_clusterOff_of_mem {V : Finset Site} {x : Site} (hxV : x ∈ V)
    (ω : Bond → Bool) : clusterOff V ω x = ∅ := by
  ext y
  simp [clusterOff, hxV]

open Classical in
/-- The cluster `K_x^V` as a finset of box sites. -/
def p3_cl (box V : Finset Site) (ω : Bond → Bool) (x : Site) : Finset Site :=
  box.filter fun y => y ∈ clusterOff V ω x

theorem p3_cl_subset (box V : Finset Site) (ω : Bond → Bool) (x : Site) :
    p3_cl box V ω x ⊆ box := by
  classical
  unfold p3_cl
  exact Finset.filter_subset _ _

theorem p3_mem_cl {box V : Finset Site} {ω : Bond → Bool} {x y : Site} :
    y ∈ p3_cl box V ω x ↔ y ∈ box ∧ y ∈ clusterOff V ω x := by
  classical
  unfold p3_cl
  rw [Finset.mem_filter]

theorem p3_coe_cl {box V : Finset Site} (η : boxBonds box → Bool) {x : Site} (hx : x ∈ box) :
    (p3_cl box V (ext box η) x : Set Site) = clusterOff V (ext box η) x := by
  ext y
  rw [Finset.mem_coe, p3_mem_cl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact cluster_ext_subset η hx (cluster_mono (p3_closeAt_le V _) x h.2)

open Classical in
/-- Spatial Markov property in the box: the event `K_x^V = A` is independent of the
configuration off `V ∪ A`. -/
theorem p3_markov (L : ℕ) (box : Finset Site) (s : ℝ) (V A : Finset Site) (x : Site)
    (h : (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => (if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) *
        h (closeAt (V ∪ A) ω)) =
      Ex L box s (fun ω => if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) *
        Ex L box s (fun ω => h (closeAt (V ∪ A) ω)) := by
  unfold Ex
  have hF : ∀ η η' : boxBonds box → Bool,
      (∀ e, (∃ a ∈ A, a ∈ (e : boxBonds box).1.1) → η e = η' e) →
      (if clusterOff V (ext box η) x = (A : Set Site) then (1 : ℝ) else 0) =
        if clusterOff V (ext box η') x = (A : Set Site) then (1 : ℝ) else 0 := by
    intro η η' hag
    have hag' : ∀ e : Bond, (∃ a ∈ (A : Set Site), a ∈ e.1) →
        closeAt V (ext box η) e = closeAt V (ext box η') e := by
      rintro e ⟨a, ha, hae⟩
      unfold closeAt ext
      by_cases he : e ∈ boxBonds box
      · simp only [he, dite_true, hag ⟨e, he⟩ ⟨a, ha, hae⟩]
      · simp [he]
    have hag'' : ∀ e : Bond, (∃ a ∈ (A : Set Site), a ∈ e.1) →
        closeAt V (ext box η') e = closeAt V (ext box η) e := fun e he => (hag' e he).symm
    suffices clusterOff V (ext box η) x = (A : Set Site) ↔
        clusterOff V (ext box η') x = (A : Set Site) by
      by_cases h1 : clusterOff V (ext box η) x = (A : Set Site)
      · simp only [h1, this.1 h1]
      · have h2 : ¬ clusterOff V (ext box η') x = (A : Set Site) := fun h2 => h1 (this.2 h2)
        simp only [h1, h2]
    by_cases hxV : x ∈ V
    · simp only [p3_clusterOff_of_mem hxV]
    · rw [p3_clusterOff_of_not_mem hxV, p3_clusterOff_of_not_mem hxV]
      constructor
      · intro h
        rw [p3_cluster_agree hag' h.le, h]
      · intro h
        rw [p3_cluster_agree hag'' h.le, h]
  have hG : ∀ η η' : boxBonds box → Bool,
      (∀ e, ¬ (∃ a ∈ A, a ∈ (e : boxBonds box).1.1) → η e = η' e) →
      h (closeAt (V ∪ A) (ext box η)) = h (closeAt (V ∪ A) (ext box η')) := by
    intro η η' hag
    congr 1
    funext e
    unfold closeAt
    split_ifs with h1
    · rfl
    · unfold ext
      by_cases he : e ∈ boxBonds box
      · simp only [he, dite_true]
        exact hag ⟨e, he⟩ fun ⟨a, ha, hae⟩ => h1 ⟨a, Finset.mem_union_right _ ha, hae⟩
      · simp [he]
  have key := p3_sum_indep (fun e : boxBonds box => ∃ a ∈ A, a ∈ e.1.1) (prof L box s)
    (fun η => if clusterOff V (ext box η) x = (A : Set Site) then (1 : ℝ) else 0)
    (fun η => h (closeAt (V ∪ A) (ext box η))) hF hG
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero] at key
  convert key using 3

open Classical in
/-- Decomposition along the value of the cluster `K_x^V`. -/
theorem p3_cond (L : ℕ) (box : Finset Site) (s : ℝ) (V : Finset Site) {x : Site}
    (hx : x ∈ box) (H : Finset Site → (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => H (p3_cl box V ω x) ω) =
      ∑ A ∈ box.powerset, Ex L box s (fun ω =>
        (if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) * H A ω) := by
  unfold Ex
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hiff : ∀ A : Finset Site, clusterOff V (ext box η) x = (A : Set Site) ↔
      p3_cl box V (ext box η) x = A := by
    intro A
    rw [← p3_coe_cl η hx, Finset.coe_inj]
  simp_rw [hiff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left_iff.2 fun h => absurd (Finset.mem_powerset.2 (p3_cl_subset _ _ _ _)) h]

open Classical in
/-- Conditioning on `K_x^V`: an observable that, on `K_x^V = A`, is a function of the
configuration off `V ∪ A`, averages to the `A`-sum of the probabilities times the averages
off `V ∪ A`. -/
theorem p3_condE (L : ℕ) (box : Finset Site) (s : ℝ) (V : Finset Site) {x : Site}
    (hx : x ∈ box) (H : Finset Site → (Bond → Bool) → ℂ)
    (H' : Finset Site → (Bond → Bool) → ℂ)
    (hH : ∀ (η : boxBonds box → Bool) (A : Finset Site),
      clusterOff V (ext box η) x = (A : Set Site) →
        H A (ext box η) = H' A (closeAt (V ∪ A) (ext box η))) :
    Ex L box s (fun ω => H (p3_cl box V ω x) ω) =
      ∑ A ∈ box.powerset,
        Ex L box s (fun ω => if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) *
          Ex L box s (fun ω => H' A (closeAt (V ∪ A) ω)) := by
  rw [p3_cond L box s V hx H]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← p3_markov]
  unfold Ex
  refine Finset.sum_congr rfl fun η _ => ?_
  dsimp only
  by_cases h : clusterOff V (ext box η) x = (A : Set Site)
  · simp only [h, ite_true, hH η A h]
  · simp only [h, ite_false, zero_mul, mul_zero]

/-- Off an enlarged set: removing a cluster `A = K_x^V` does not change the clusters of the
roots outside `A`. -/
theorem p3_clusterOff_union {V A : Finset Site} {ω : Bond → Bool} {x y : Site}
    (hA : clusterOff V ω x = (A : Set Site)) (hyA : y ∉ A) :
    clusterOff (V ∪ A) ω y = clusterOff V ω y := by
  by_cases hxV : x ∈ V
  · rw [p3_clusterOff_of_mem hxV] at hA
    have hA0 : A = ∅ := by exact_mod_cast hA.symm
    subst hA0
    rw [Finset.union_empty]
  by_cases hyV : y ∈ V
  · rw [p3_clusterOff_of_mem hyV, p3_clusterOff_of_mem (Finset.mem_union_left _ hyV)]
  have hyVA : y ∉ V ∪ A := by simp [hyV, hyA]
  rw [p3_clusterOff_of_not_mem hyVA, p3_clusterOff_of_not_mem hyV]
  rw [p3_clusterOff_of_not_mem hxV] at hA
  refine le_antisymm (cluster_mono (p3_closeAt_anti Finset.subset_union_left ω) y) ?_
  have hnot : ∀ a, a ∈ cluster (closeAt V ω) y → a ∉ A := by
    intro a ha haA
    rw [← Finset.mem_coe, ← hA] at haA
    have h1 : cluster (closeAt V ω) a = cluster (closeAt V ω) y := cluster_eq_of_mem ha
    have h2 : cluster (closeAt V ω) a = cluster (closeAt V ω) x := cluster_eq_of_mem haA
    apply hyA
    rw [← Finset.mem_coe, ← hA, ← h2, h1]
    exact mem_cluster_self _ y
  intro z hz
  induction hz with
  | refl => exact mem_cluster_self _ y
  | @tail a b hya hab ih =>
    obtain ⟨hne, hopen⟩ := hab
    have hb : b ∈ cluster (closeAt V ω) y := Relation.ReflTransGen.tail hya ⟨hne, hopen⟩
    refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
    have haA := hnot a hya
    have hbA := hnot b hb
    rw [p3_closeAt_union_eq fun u hu => by
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact haA
      · exact hbA]
    exact hopen

theorem p3_clusterOff_union_of_mem {V A : Finset Site} {ω : Bond → Bool} {y : Site}
    (hyA : y ∈ A) : clusterOff (V ∪ A) ω y = ∅ :=
  p3_clusterOff_of_mem (Finset.mem_union_right _ hyA) ω

/-- A cluster off `V` with a root off `V` avoids `V`. -/
theorem p3_not_mem_of_cluster {V : Finset Site} {ω : Bond → Bool} {x a : Site} (hxV : x ∉ V)
    (ha : a ∈ cluster (closeAt V ω) x) : a ∉ V := by
  induction ha with
  | refl => exact hxV
  | @tail a b _ hab _ =>
    obtain ⟨hne, hopen⟩ := hab
    intro hb
    unfold closeAt at hopen
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨b, hb, Sym2.mem_mk_right a b⟩)] at hopen
    exact Bool.false_ne_true hopen

theorem p3_closeAt_update_of_not_meet {V : Finset Site} {ω : Bond → Bool} {e : Bond}
    (he : ¬ ∃ c ∈ V, c ∈ e.1) :
    closeAt V (Function.update ω e true) = Function.update (closeAt V ω) e true := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [closeAt, he]
  · simp only [closeAt, Function.update_of_ne h]

theorem p3_closeAt_update_of_meet {V : Finset Site} {ω : Bond → Bool} {e : Bond}
    (he : ∃ c ∈ V, c ∈ e.1) :
    closeAt V (Function.update ω e true) = closeAt V ω := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [closeAt, he]
  · simp only [closeAt, Function.update_of_ne h]

open Classical in
/-- Opening sum of a function of the cluster `K_x^V`: only the bonds from `K_x^V` to another
cluster `K_z^V` count, and they append it; their rates sum to the attachment weight. -/
theorem p3_russo_cl (L : ℕ) (box V : Finset Site) {x : Site} (hxV : x ∉ V)
    (H : Finset Site → ℂ) (η : boxBonds box → Bool) :
    ∑ e : boxBonds box, (bondRate L e.1 : ℂ) *
        (H (p3_cl box V (ext box (force e true η)) x) - H (p3_cl box V (ext box η) x)) =
      ∑ z ∈ (box \ V) \ p3_cl box V (ext box η) x,
        (attachWeight L (p3_cl box V (ext box η) x) z : ℂ) *
          (H (p3_cl box V (ext box η) x ∪ p3_cl box V (ext box η) z) -
            H (p3_cl box V (ext box η) x)) := by
  set ω := ext box η with hω
  set K := p3_cl box V ω x with hK
  set Z := (box \ V) \ K with hZ
  set ω0 := closeAt V ω with hω0
  have hKmem : ∀ {a}, a ∈ K ↔ a ∈ box ∧ a ∈ cluster ω0 x := by
    intro a
    rw [hK, p3_mem_cl, p3_clusterOff_of_not_mem hxV]
  have hZmem : ∀ {z}, z ∈ Z ↔ z ∈ box ∧ z ∉ V ∧ z ∉ cluster ω0 x := by
    intro z
    simp only [hZ, Finset.mem_sdiff, hKmem]
    tauto
  have hclz : ∀ ω' : Bond → Bool, ∀ z, z ∉ V →
      p3_cl box V ω' z = box.filter fun y => y ∈ cluster (closeAt V ω') z := by
    intro ω' z hz
    ext y
    rw [p3_mem_cl, Finset.mem_filter, p3_clusterOff_of_not_mem hz]
  -- the crossing bonds
  let cr : boxBonds box → Prop := fun e => ∃ a ∈ K, ∃ z ∈ Z, e.1.1 = s(a, z)
  have hnotcr : ∀ e : boxBonds box, ¬ cr e →
      p3_cl box V (ext box (force e true η)) x = K := by
    intro e hcr
    rw [ext_force_true, hclz _ x hxV, hK, hclz _ x hxV]
    congr 1
    funext y
    congr 1
    by_cases hm : ∃ c ∈ V, c ∈ e.1.1
    · rw [p3_closeAt_update_of_meet hm]
    rw [p3_closeAt_update_of_not_meet hm]
    apply le_antisymm
    · refine Auxiliary631.cluster_update_true_subset ?_
      by_contra hc
      simp only [not_or, not_forall, not_not, exists_prop] at hc
      obtain ⟨⟨v, hv, hvK⟩, ⟨u, hu, huK⟩⟩ := hc
      have hbox := mem_boxBonds.1 e.2
      have hne : u ≠ v := fun h => hvK (h ▸ huK)
      refine hcr ⟨u, hKmem.2 ⟨hbox u hu, huK⟩, v,
        hZmem.2 ⟨hbox v hv, fun hvV => hm ⟨v, hvV, hv⟩, hvK⟩, ?_⟩
      exact Sym2.eq_of_ne_mem hne hu hv (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) |>.trans rfl
    · exact cluster_mono (Auxiliary631.le_update_true _ _) x
  have hcr : ∀ (a z : Site) (ha : a ∈ K) (hz : z ∈ Z) (e : boxBonds box), e.1.1 = s(a, z) →
      p3_cl box V (ext box (force e true η)) x = K ∪ p3_cl box V ω z := by
    intro a z ha hz e he
    have haV : a ∉ V := p3_not_mem_of_cluster hxV (hKmem.1 ha).2
    have hzV : z ∉ V := (hZmem.1 hz).2.1
    have hm : ¬ ∃ c ∈ V, c ∈ e.1.1 := by
      rintro ⟨c, hc, hce⟩
      rw [he] at hce
      rcases Sym2.mem_iff.1 hce with rfl | rfl
      · exact haV hc
      · exact hzV hc
    rw [ext_force_true, hclz _ x hxV, p3_closeAt_update_of_not_meet hm,
      Auxiliary631.cluster_update_true_merge he (hKmem.1 ha).2 (mem_cluster_self _ z), hK,
      hclz _ x hxV, hclz _ z hzV]
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
    tauto
  have hne : ∀ a ∈ K, ∀ z ∈ Z, a ≠ z := by
    intro a ha z hz h
    exact (hZmem.1 hz).2.2 (h ▸ (hKmem.1 ha).2)
  calc _ = ∑ e ∈ Finset.univ.filter cr, (bondRate L e.1 : ℂ) *
        (H (p3_cl box V (ext box (force e true η)) x) - H K) := by
        refine (Finset.sum_filter_of_ne fun e _ h => ?_).symm
        by_contra hc
        exact h (by rw [hnotcr e hc, sub_self, mul_zero])
    _ = ∑ p ∈ K ×ˢ Z, (interaction L (p.2 - p.1) : ℂ) * (H (K ∪ p3_cl box V ω p.2) - H K) := by
        symm
        refine Finset.sum_bij (fun p hp => ⟨⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr
          (hne _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2)⟩,
          mem_boxBonds.2 fun u hu => by
            rcases Sym2.mem_iff.1 hu with rfl | rfl
            · exact (hKmem.1 (Finset.mem_product.1 hp).1).1
            · exact (hZmem.1 (Finset.mem_product.1 hp).2).1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1, (Finset.mem_product.1 hp).1, p.2,
            (Finset.mem_product.1 hp).2, rfl⟩
        · intro p hp p' hp' h
          have h' : s(p.1, p.2) = s(p'.1, p'.2) := congrArg (fun e : boxBonds box => e.1.1) h
          rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exfalso
            have hz' := (hZmem.1 (Finset.mem_product.1 hp').2).2.2
            exact hz' (h1 ▸ (hKmem.1 (Finset.mem_product.1 hp).1).2)
        · intro e he
          obtain ⟨-, a, ha, z, hz, hez⟩ := Finset.mem_filter.1 he
          exact ⟨(a, z), Finset.mem_product.2 ⟨ha, hz⟩, Subtype.ext (Subtype.ext hez.symm)⟩
        · intro p hp
          rw [hcr p.1 p.2 (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hp).2 _ rfl]
          rfl
    _ = _ := by
        rw [Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [attachWeight]
        push_cast
        rw [Finset.sum_mul]

/-!
### Order of the pivotal bonds

The pivotal bonds before a given one are those before it on any simple open path from `c` to `a`, so
the clock values run once through `0, …, N(a,c) - 1`.
-/

theorem p3_reach {ω : Bond → Bool} {u v : Site} :
    (TreeWitnesses.openGraph ω).Reachable u v ↔ v ∈ cluster ω u :=
  SimpleGraph.reachable_iff_reflTransGen u v

theorem p3_rank {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] (s : Finset α)
    (κ : α → ℕ) (hκ : Set.InjOn κ s) (G : ℕ → M) :
    ∑ e ∈ s, G (s.filter fun d => κ d < κ e).card = ∑ j ∈ Finset.range s.card, G j := by
  have hlt : ∀ e ∈ s, (s.filter fun d => κ d < κ e).card < s.card := fun e he =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨e, he, lt_irrefl _⟩)
  have key : ∀ e ∈ s, ∀ e' ∈ s, κ e < κ e' →
      (s.filter fun d => κ d < κ e).card < (s.filter fun d => κ d < κ e').card := by
    intro e he e' _ h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e, Finset.mem_filter.2 ⟨he, h⟩, fun h' => lt_irrefl _ (Finset.mem_filter.1 h').2⟩
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.trans h⟩
  have hinj : Set.InjOn (fun e => (s.filter fun d => κ d < κ e).card) s := by
    intro e he e' he' h
    by_contra hne
    have hk : κ e ≠ κ e' := fun hk => hne (hκ he he' hk)
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact (key e he e' he' h1).ne h
    · exact (key e' he' e he h1).ne h.symm
  rw [← Finset.sum_image (g := fun e => (s.filter fun d => κ d < κ e).card)
    (fun e he e' he' h => hinj he he' h)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (hlt e he)
  · rw [Finset.card_range, Finset.card_image_of_injOn hinj]

theorem p3_mem_of_open {ω : Bond → Bool} {d : Bond} {u v x : Site} (huv : d.1 = s(u, v))
    (hd : ω d = true) (hu : u ∈ cluster ω x) : v ∈ cluster ω x := by
  have h := ne_of_bond huv
  change Relation.ReflTransGen _ x u at hu
  refine Relation.ReflTransGen.tail hu ⟨h, ?_⟩
  rw [bond_eq_of_mk huv h]
  exact hd

theorem p3_trans {ω : Bond → Bool} {x y z : Site} (hy : y ∈ cluster ω x)
    (hz : z ∈ cluster ω y) : z ∈ cluster ω x :=
  Relation.ReflTransGen.trans hy hz

theorem p3_cluster_update_false {ω : Bond → Bool} {d : Bond} {u v x : Site}
    (huv : d.1 = s(u, v)) (hu : u ∉ cluster ω x) (hv : v ∉ cluster ω x) :
    cluster (Function.update ω d false) x = cluster ω x := by
  apply Set.Subset.antisymm (cluster_mono (update_false_le ω d) x)
  have h1 := cluster_update_true_of_not (ω := Function.update ω d false) (x := x) huv
    (fun h => hu (cluster_mono (update_false_le ω d) x h))
    (fun h => hv (cluster_mono (update_false_le ω d) x h))
  rw [Function.update_idem] at h1
  rw [← h1]
  exact cluster_mono (le_update_true ω d) x

theorem p3_piv_comm (ω : Bond → Bool) (u v : Site) :
    pivotalBonds ω u v = pivotalBonds ω v u := by
  ext e
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [mem_cluster_comm ω u v, mem_cluster_comm (Function.update ω e false) u v]

theorem p3_pivDist_comm (ω : Bond → Bool) (u v : Site) :
    pivotalDist ω u v = pivotalDist ω v u := by
  unfold pivotalDist
  rw [p3_piv_comm]

/-- The separating condition: `b x` is an open bond whose closing leaves `c` with `b` and `a`
with `x`. -/
def p3_sep (ω : Bond → Bool) (a c b x : Site) : Prop :=
  ∃ h : b ≠ x, ω ⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧
    x ∉ cluster (Function.update ω ⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr h⟩ false) b ∧
    c ∈ cluster (Function.update ω ⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr h⟩ false) b ∧
    a ∈ cluster (Function.update ω ⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr h⟩ false) x

section Claim

variable {ω : Bond → Bool} {e : Bond} {a b c x : Site} (heq : e.1 = s(b, x)) (he : ω e = true)
  (hxb : x ∉ cluster (Function.update ω e false) b)
  (hcb : c ∈ cluster (Function.update ω e false) b)
  (hax : a ∈ cluster (Function.update ω e false) x)
include heq he hxb hcb hax

omit heq he in
theorem p3_sep_not : a ∉ cluster (Function.update ω e false) c := by
  intro h
  apply hxb
  have h1 : a ∈ cluster (Function.update ω e false) b := p3_trans hcb h
  exact p3_trans h1 ((mem_cluster_comm _ x a).1 hax)

theorem p3_sep_piv : e ∈ pivotalBonds ω c a := by
  refine ⟨he, ?_, p3_sep_not hxb hcb hax⟩
  have hx : x ∈ cluster ω b := p3_mem_of_open heq he (mem_cluster_self ω b)
  have ha : a ∈ cluster ω b :=
    p3_trans hx (cluster_mono (update_false_le ω e) x hax)
  exact p3_trans ((mem_cluster_comm ω b c).1 (cluster_mono (update_false_le ω e) b hcb)) ha

/-- The pivotal bonds from `c` to the `c`-side end `b` are the pivotal bonds of `c` and `a`
before `b x` on a simple open path from `c` to `a`. -/
theorem p3_piv_iff (p : (TreeWitnesses.openGraph ω).Walk c a) (hp : p.IsPath) (d : Bond) :
    d ∈ pivotalBonds ω c b ↔
      d ∈ pivotalBonds ω c a ∧ p.edges.idxOf d.1 < p.edges.idxOf e.1 := by
  have hbc : b ∈ cluster (Function.update ω e false) c := (mem_cluster_comm _ b c).1 hcb
  have haN := p3_sep_not hxb hcb hax
  have kE := Auxiliary21.key ω e p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl c)
    (fun h => haN (p3_reach.1 h))
  constructor
  · rintro ⟨hdo, -, hnb⟩
    have hde : d ≠ e := by
      rintro rfl
      exact hnb hbc
    obtain ⟨u, v, huv⟩ := exists_mk d
    have hdo' : Function.update ω e false d = true := by
      rw [Function.update_of_ne hde]
      exact hdo
    have hle : Function.update (Function.update ω e false) d false ≤ Function.update ω d false :=
      update_false_le_update_false (update_false_le ω e) d
    have hin : u ∈ cluster (Function.update ω e false) c ∧
        v ∈ cluster (Function.update ω e false) c := by
      by_contra hno
      have hu : u ∉ cluster (Function.update ω e false) c := fun hu =>
        hno ⟨hu, p3_mem_of_open huv hdo' hu⟩
      have hv : v ∉ cluster (Function.update ω e false) c := fun hv =>
        hu (p3_mem_of_open (huv.trans Sym2.eq_swap) hdo' hv)
      have h1 := p3_cluster_update_false huv hu hv
      apply hnb
      exact cluster_mono hle c (h1 ▸ hbc)
    have hxs : ∀ w, w ∈ cluster (Function.update ω e false) c →
        w ∉ cluster (Function.update ω e false) x := by
      intro w hw hwx
      apply hxb
      exact p3_trans hcb (p3_trans hw ((mem_cluster_comm _ x w).1 hwx))
    have hdP : d ∈ pivotalBonds ω c a := by
      refine ⟨hdo, (p3_sep_piv heq he hxb hcb hax).2.1, fun hac => hnb ?_⟩
      have hclx := p3_cluster_update_false huv (hxs u hin.1) (hxs v hin.2)
      have hax' : a ∈ cluster (Function.update ω d false) x :=
        cluster_mono hle x (hclx ▸ hax)
      have hed : Function.update ω d false e = true := by
        rw [Function.update_of_ne hde.symm]
        exact he
      have hbx : b ∈ cluster (Function.update ω d false) x :=
        p3_mem_of_open (heq.trans Sym2.eq_swap) hed (mem_cluster_self _ x)
      exact p3_trans (p3_trans hac ((mem_cluster_comm _ x a).1 hax')) hbx
    refine ⟨hdP, ?_⟩
    have hdE : d.1 ∈ p.edges := Auxiliary21.mem_edges p hdP
    have hne : d.1 ≠ e.1 := fun h => hde (Subtype.ext h)
    rcases lt_trichotomy (p.edges.idxOf d.1) (p.edges.idxOf e.1) with h | h | h
    · exact h
    · exact absurd ((List.idxOf_inj hdE).1 h) hne
    · exact absurd (p3_reach.2 hin.1)
        ((kE.2 d.1 hdE hne).2 h u (huv ▸ Sym2.mem_mk_left u v))
  · rintro ⟨hdP, hlt⟩
    have kD := Auxiliary21.key ω d p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl c)
      (Auxiliary21.not_reach hdP)
    have hne : e.1 ≠ d.1 := fun h => lt_irrefl _ (h ▸ hlt)
    have hnb := (kD.2 e.1 kE.1 hne).2 hlt b (heq ▸ Sym2.mem_mk_left b x)
    exact ⟨hdP.1, cluster_mono (update_false_le ω e) c hbc, fun h => hnb (p3_reach.2 h)⟩

end Claim

theorem p3_sep_conn {ω : Bond → Bool} {a c b x : Site} (h : p3_sep ω a c b x) :
    c ∈ cluster ω a := by
  obtain ⟨hne, he, hxb, hcb, hax⟩ := h
  exact (mem_cluster_comm ω a c).2 (p3_sep_piv rfl he hxb hcb hax).2.1

open Classical in
/-- The clock values seen from the `c`-side ends of the separating bonds run once through
`0, …, N(a,c) - 1`. -/
theorem p3_sum_sep (box : Finset Site) {ω : Bond → Bool}
    (hω : ∀ e, ω e = true → e ∈ boxBonds box) (a c : Site) {M : Type*} [AddCommMonoid M]
    (G : ℕ → M) :
    ∑ b ∈ box, ∑ x ∈ box, (if p3_sep ω a c b x then G (pivotalDist ω b c) else 0) =
      if c ∈ cluster ω a then ∑ j ∈ Finset.range (pivotalDist ω a c), G j else 0 := by
  by_cases hca : c ∈ cluster ω a
  swap
  · rw [itF hca]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ =>
      itF (fun h => hca (p3_sep_conn h)) _ _
  rw [itT hca]
  have hac : a ∈ cluster ω c := (mem_cluster_comm ω a c).1 hca
  obtain ⟨p, hp⟩ := (p3_reach.2 hac).exists_isPath
  set P : Finset Bond := (boxBonds box).filter (· ∈ pivotalBonds ω c a) with hPdef
  have hmP : ∀ d, d ∈ P ↔ d ∈ pivotalBonds ω c a := fun d => by
    rw [hPdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hω d h.1, h⟩⟩
  set κ : Bond → ℕ := fun d => p.edges.idxOf d.1 with hκ
  have hinj : Set.InjOn κ P := by
    intro d hd d' _ h
    exact Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p ((hmP d).1 hd))).1 h)
  have hN : pivotalDist ω a c = P.card := by
    rw [p3_pivDist_comm]
    unfold pivotalDist
    rw [show pivotalBonds ω c a = (P : Set Bond) from Set.ext fun d => by
      rw [Finset.mem_coe, hmP], Set.ncard_coe_finset]
  rw [hN, ← p3_rank P κ hinj G, ← Finset.sum_product',
    ← Finset.sum_filter (p := fun q : Site × Site => p3_sep ω a c q.1 q.2)
      (f := fun q => G (pivotalDist ω q.1 c))]
  refine Finset.sum_bij (fun q hq => (⟨s(q.1, q.2), Sym2.mk_isDiag_iff.not.mpr
    (Finset.mem_filter.1 hq).2.fst⟩ : Bond)) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨_, he, hxb, hcb, hax⟩ := (Finset.mem_filter.1 hq).2
    exact (hmP _).2 (p3_sep_piv rfl he hxb hcb hax)
  · intro q hq q' hq' h
    have hs : s(q.1, q.2) = s(q'.1, q'.2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      obtain ⟨_, _, hxb, hcb, _⟩ := (Finset.mem_filter.1 hq).2
      obtain ⟨_, _, _, hcb', _⟩ := (Finset.mem_filter.1 hq').2
      rw [← h, ← h2] at hcb'
      exact hxb (p3_trans hcb ((mem_cluster_comm _ q.2 c).1 hcb'))
  · intro d hd
    have hdP := (hmP d).1 hd
    obtain ⟨u, v, huv⟩ := exists_mk d
    have hbox := mem_boxBonds.1 (hω d hdP.1)
    have hcl : cluster (Function.update (Function.update ω d false) d true) c = cluster ω c := by
      rw [Function.update_idem, Function.update_eq_self_iff.2 hdP.1.symm]
    have found : ∀ b x, d.1 = s(b, x) → b ∈ cluster (Function.update ω d false) c →
        ∃ q, ∃ hq : q ∈ (box ×ˢ box).filter (fun q : Site × Site => p3_sep ω a c q.1 q.2),
          (⟨s(q.1, q.2), Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.1 hq).2.fst⟩ : Bond) =
            d := by
      intro b x hbx hb
      have hne := ne_of_bond hbx
      have hd' : (⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = d := bond_eq_of_mk hbx hne
      have h1 := cluster_update_true hbx hb
      rw [hcl] at h1
      have hax : a ∈ cluster (Function.update ω d false) x := by
        have h2 : a ∈ cluster ω c := hdP.2.1
        rw [h1] at h2
        exact h2.resolve_left hdP.2.2
      have hsep : p3_sep ω a c b x := by
        refine ⟨hne, ?_⟩
        rw [hd']
        refine ⟨hdP.1, fun hx => hdP.2.2 (p3_trans (p3_trans hb hx) hax),
          (mem_cluster_comm _ b c).2 hb, hax⟩
      refine ⟨(b, x), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨hbox b (hbx ▸ Sym2.mem_mk_left b x), hbox x (hbx ▸ Sym2.mem_mk_right b x)⟩, hsep⟩,
        Subtype.ext hbx.symm⟩
    by_cases hu' : u ∈ cluster (Function.update ω d false) c
    · exact found u v huv hu'
    · by_cases hv' : v ∈ cluster (Function.update ω d false) c
      · exact found v u (huv.trans Sym2.eq_swap) hv'
      · exfalso
        have h1 := cluster_update_true_of_not (x := c) huv hu' hv'
        rw [hcl] at h1
        exact hdP.2.2 (h1 ▸ hdP.2.1)
  · intro q hq
    obtain ⟨_, he, hxb, hcb, hax⟩ := (Finset.mem_filter.1 hq).2
    show G (pivotalDist ω q.1 c) = G _
    congr 1
    unfold pivotalDist
    rw [p3_piv_comm, ← Set.ncard_coe_finset]
    congr 1
    ext d
    rw [Finset.mem_coe, Finset.mem_filter, hmP]
    exact p3_piv_iff rfl he hxb hcb hax p hp d

end Auxiliary2576
end Z6
