module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FiniteExteriorDeficitIntensityDerivativeAux
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux4

/-!
# Clusters and pivotal bonds under one opening

Opening a closed bond either stays inside a cluster (only the clock changes) or merges two
clusters; a bridge between two clusters does not change the pivotal bonds between two vertices of
the same side. A cluster and its pivotal bonds depend only on the bonds touching it, and the
clusters off a cluster `K` of `ω` are the clusters of `ω` outside `K`. The uniform-root average of
a vertex-pair observable is the sum over connected ordered pairs.
-/

open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

theorem le_update_true (ω : Bond → Bool) (e : Bond) : ω ≤ Function.update ω e true := by
  intro e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem update_false_le (ω : Bond → Bool) (e : Bond) : Function.update ω e false ≤ ω := by
  intro e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- A set containing `x` and closed under open steps contains the cluster of `x`. -/
theorem cluster_subset_of_closed {ω : Bond → Bool} {x : Site} {S : Set Site} (hx : x ∈ S)
    (hS : ∀ a b (h : a ≠ b), a ∈ S →
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b ∈ S) :
    cluster ω x ⊆ S := by
  intro y hy
  change Relation.ReflTransGen _ x y at hy
  induction hy with
  | refl => exact hx
  | tail _ hab ih =>
    obtain ⟨h, ho⟩ := hab
    exact hS _ _ h ih ho

theorem ne_of_bond {e : Bond} {u v : Site} (huv : e.1 = s(u, v)) : u ≠ v := by
  intro h
  subst h
  have := e.2
  rw [huv] at this
  exact this (Sym2.mk_isDiag_iff.2 rfl)

theorem bond_eq_of_mk {e : Bond} {u v : Site} (huv : e.1 = s(u, v)) (h : u ≠ v) :
    (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond) = e :=
  Subtype.ext huv.symm

theorem mem_cluster_update_of_mem {ω : Bond → Bool} {e : Bond} {u v x : Site}
    (huv : e.1 = s(u, v)) (hu : u ∈ cluster ω x) :
    v ∈ cluster (Function.update ω e true) x := by
  have h := ne_of_bond huv
  have hu' : u ∈ cluster (Function.update ω e true) x := cluster_mono (le_update_true ω e) x hu
  change Relation.ReflTransGen _ x u at hu'
  refine Relation.ReflTransGen.tail hu' ⟨h, ?_⟩
  rw [bond_eq_of_mk huv h]
  simp

/-- Opening a bond with an end in the cluster of `x` appends the cluster of the other end. -/
theorem cluster_update_true {ω : Bond → Bool} {e : Bond} {u v x : Site} (huv : e.1 = s(u, v))
    (hu : u ∈ cluster ω x) :
    cluster (Function.update ω e true) x = cluster ω x ∪ cluster ω v := by
  apply Set.Subset.antisymm
  · refine cluster_subset_of_closed (Set.mem_union_left _ (mem_cluster_self ω x)) ?_
    intro a b h ha ho
    by_cases hb : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond) = e
    · have hs : s(a, b) = s(u, v) := (congrArg Subtype.val hb).trans huv
      rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]
        exact Set.mem_union_right _ (mem_cluster_self ω v)
      · rw [h2]
        exact Set.mem_union_left _ hu
    · rw [Function.update_of_ne hb] at ho
      rcases (Set.mem_union _ _ _).1 ha with ha | ha
      · change Relation.ReflTransGen _ x a at ha
        exact Set.mem_union_left _ (Relation.ReflTransGen.tail ha ⟨h, ho⟩)
      · change Relation.ReflTransGen _ v a at ha
        exact Set.mem_union_right _ (Relation.ReflTransGen.tail ha ⟨h, ho⟩)
  · rintro y hy
    rcases (Set.mem_union _ _ _).1 hy with hy | hy
    · exact cluster_mono (le_update_true ω e) x hy
    · have hv := mem_cluster_update_of_mem huv hu
      rw [← cluster_eq_of_mem hv]
      exact cluster_mono (le_update_true ω e) v hy

/-- Opening a bond away from the cluster of `x` does not change it. -/
theorem cluster_update_true_of_not {ω : Bond → Bool} {e : Bond} {u v x : Site}
    (huv : e.1 = s(u, v)) (hu : u ∉ cluster ω x) (hv : v ∉ cluster ω x) :
    cluster (Function.update ω e true) x = cluster ω x := by
  apply Set.Subset.antisymm
  · refine cluster_subset_of_closed (mem_cluster_self ω x) ?_
    intro a b h ha ho
    by_cases hb : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond) = e
    · exfalso
      have hs : s(a, b) = s(u, v) := (congrArg Subtype.val hb).trans huv
      rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hu (h1 ▸ ha)
      · exact hv (h1 ▸ ha)
    · rw [Function.update_of_ne hb] at ho
      change Relation.ReflTransGen _ x a at ha
      exact Relation.ReflTransGen.tail ha ⟨h, ho⟩
  · exact cluster_mono (le_update_true ω e) x

theorem update_update_self_false {ω : Bond → Bool} {e : Bond} (he : ω e = false) :
    Function.update (Function.update ω e true) e false = ω := by
  rw [Function.update_idem]
  exact Function.update_eq_self_iff.2 he.symm

/-- A bond that is not internal to the cluster of `b` does not change the pivotal bonds from
`b` to a vertex of that cluster. -/
theorem pivotalBonds_update_eq {ω : Bond → Bool} {e : Bond} {u v b c : Site}
    (huv : e.1 = s(u, v)) (he : ω e = false) (hc : c ∈ cluster ω b)
    (hint : ¬ (u ∈ cluster ω b ∧ v ∈ cluster ω b)) :
    pivotalBonds (Function.update ω e true) b c = pivotalBonds ω b c := by
  ext f
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  by_cases hf : f = e
  · subst hf
    rw [update_update_self_false he]
    simp [he, hc]
  · rw [Function.update_of_ne hf, Function.update_comm (Ne.symm hf)]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, hc, fun h => h3 (cluster_mono (le_update_true _ e) b h)⟩
    · rintro ⟨h1, _, h3⟩
      refine ⟨h1, cluster_mono (le_update_true ω e) b hc, fun h => ?_⟩
      have hle : Function.update ω f false ≤ ω := update_false_le ω f
      have key : ∀ {u' v' : Site}, e.1 = s(u', v') → u' ∈ cluster (Function.update ω f false) b →
          c ∈ cluster (Function.update ω f false) v' → False := by
        intro u' v' huv' hu1 hcv
        have hu' : u' ∈ cluster ω b := cluster_mono hle b hu1
        have hv' : v' ∈ cluster ω b := by
          have hcv' : c ∈ cluster ω v' := cluster_mono hle v' hcv
          rw [← cluster_eq_of_mem hc]
          exact (mem_cluster_comm ω v' c).1 hcv'
        have hs : s(u', v') = s(u, v) := huv'.symm.trans huv
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hint ⟨h1 ▸ hu', h2 ▸ hv'⟩
        · exact hint ⟨h2 ▸ hv', h1 ▸ hu'⟩
      by_cases hu1 : u ∈ cluster (Function.update ω f false) b
      · rw [cluster_update_true huv hu1] at h
        rcases (Set.mem_union _ _ _).1 h with h | h
        · exact h3 h
        · exact key huv hu1 h
      · by_cases hv1 : v ∈ cluster (Function.update ω f false) b
        · have hvu : e.1 = s(v, u) := huv.trans Sym2.eq_swap
          rw [cluster_update_true hvu hv1] at h
          rcases (Set.mem_union _ _ _).1 h with h | h
          · exact h3 h
          · exact key hvu hv1 h
        · rw [cluster_update_true_of_not huv hu1 hv1] at h
          exact h3 h

/-! ### Locality -/

/-- A cluster inside `K` depends only on the bonds touching `K`. -/
theorem cluster_eq_of_agree {ω1 ω2 : Bond → Bool} {K : Set Site} {b : Site}
    (hag : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) → ω1 e = ω2 e) (hsub : cluster ω1 b ⊆ K) :
    cluster ω2 b = cluster ω1 b := by
  apply Set.Subset.antisymm
  · refine cluster_subset_of_closed (mem_cluster_self ω1 b) ?_
    intro a a' h ha ho
    have hK : ∃ z ∈ K, z ∈ (⟨s(a, a'), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond).1 :=
      ⟨a, hsub ha, Sym2.mem_mk_left a a'⟩
    rw [← hag _ hK] at ho
    change Relation.ReflTransGen _ b a at ha
    exact Relation.ReflTransGen.tail ha ⟨h, ho⟩
  · have : cluster ω1 b ⊆ cluster ω1 b ∩ cluster ω2 b := by
      refine cluster_subset_of_closed ⟨mem_cluster_self ω1 b, mem_cluster_self ω2 b⟩ ?_
      intro a a' h ha ho
      have hK : ∃ z ∈ K, z ∈ (⟨s(a, a'), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond).1 :=
        ⟨a, hsub ha.1, Sym2.mem_mk_left a a'⟩
      have ho2 := ho
      rw [hag _ hK] at ho2
      have h1 := ha.1
      have h2 := ha.2
      change Relation.ReflTransGen _ b a at h1
      change Relation.ReflTransGen _ b a at h2
      exact ⟨Relation.ReflTransGen.tail h1 ⟨h, ho⟩, Relation.ReflTransGen.tail h2 ⟨h, ho2⟩⟩
    exact fun y hy => (this hy).2

theorem pivotalBonds_subset_of_agree {ω1 ω2 : Bond → Bool} {K : Set Site} {b c : Site}
    (hag : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) → ω1 e = ω2 e) (hsub : cluster ω1 b ⊆ K) :
    pivotalBonds ω1 b c ⊆ pivotalBonds ω2 b c := by
  rintro f ⟨h1, h2, h3⟩
  have hcl := cluster_eq_of_agree hag hsub
  have htouch : ∃ a ∈ K, a ∈ f.1 := by
    by_contra hn
    apply h3
    have hag' : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) → ω1 e = Function.update ω1 f false e := by
      intro e he
      have hne : e ≠ f := fun h => hn (h ▸ he)
      rw [Function.update_of_ne hne]
    rw [cluster_eq_of_agree hag' hsub]
    exact h2
  have hag2 : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) →
      Function.update ω1 f false e = Function.update ω2 f false e := by
    intro e he
    by_cases h : e = f
    · subst h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne h, hag e he]
  have hsub2 : cluster (Function.update ω1 f false) b ⊆ K :=
    (cluster_mono (update_false_le ω1 f) b).trans hsub
  refine ⟨by rw [← hag f htouch]; exact h1, by rw [hcl]; exact h2, ?_⟩
  rw [cluster_eq_of_agree hag2 hsub2]
  exact h3

/-- The pivotal bonds inside a cluster `⊆ K` depend only on the bonds touching `K`. -/
theorem pivotalDist_eq_of_agree {ω1 ω2 : Bond → Bool} {K : Set Site} {b c : Site}
    (hag : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) → ω1 e = ω2 e) (hsub : cluster ω1 b ⊆ K) :
    pivotalDist ω2 b c = pivotalDist ω1 b c := by
  have hsub' : cluster ω2 b ⊆ K := (cluster_eq_of_agree hag hsub) ▸ hsub
  have hag' : ∀ e : Bond, (∃ a ∈ K, a ∈ e.1) → ω2 e = ω1 e := fun e he => (hag e he).symm
  unfold pivotalDist
  rw [Set.Subset.antisymm (pivotalBonds_subset_of_agree hag' hsub')
    (pivotalBonds_subset_of_agree hag hsub)]

/-! ### Percolation off a cluster -/

theorem closeAt_le (K : Finset Site) (ω : Bond → Bool) : closeAt K ω ≤ ω := by
  intro e
  unfold closeAt
  split_ifs <;> simp

theorem closeAt_of_not {K : Finset Site} {ω : Bond → Bool} {e : Bond}
    (h : ¬ ∃ a ∈ K, a ∈ e.1) : closeAt K ω e = ω e := by
  simp [closeAt, h]

theorem closeAt_of_touch {K : Finset Site} {ω : Bond → Bool} {e : Bond}
    (h : ∃ a ∈ K, a ∈ e.1) : closeAt K ω e = false := by
  simp [closeAt, h]

/-- Clusters off `K` avoid `K`. -/
theorem cluster_closeAt_subset {K : Finset Site} {ω : Bond → Bool} {x : Site} (hx : x ∉ K) :
    cluster (closeAt K ω) x ⊆ {y | y ∉ K} := by
  refine cluster_subset_of_closed hx ?_
  intro a a' h _ ho hK
  rw [closeAt_of_touch ⟨a', hK, Sym2.mem_mk_right a a'⟩] at ho
  exact Bool.false_ne_true ho

/-- Off a cluster `K` of `ω`, the clusters of the other vertices are unchanged. -/
theorem cluster_closeAt_eq {K : Finset Site} {ω : Bond → Bool} {b x : Site}
    (hK : cluster ω b = (K : Set Site)) (hx : x ∉ K) :
    cluster (closeAt K ω) x = cluster ω x := by
  have hout : ∀ y ∈ cluster ω x, y ∉ K := by
    intro y hy hyK
    have hyb : y ∈ cluster ω b := hK ▸ hyK
    have h1 := cluster_eq_of_mem hyb
    have h2 := cluster_eq_of_mem hy
    have : x ∈ cluster ω b := by
      rw [← h1, h2]
      exact mem_cluster_self ω x
    rw [hK] at this
    exact hx this
  apply Set.Subset.antisymm (cluster_mono (closeAt_le K ω) x)
  have : cluster ω x ⊆ cluster ω x ∩ cluster (closeAt K ω) x := by
    refine cluster_subset_of_closed ⟨mem_cluster_self ω x, mem_cluster_self _ x⟩ ?_
    intro a a' h ha ho
    have h1 := ha.1
    have h2 := ha.2
    change Relation.ReflTransGen _ x a at h1
    change Relation.ReflTransGen _ x a at h2
    have ha' : a' ∈ cluster ω x := Relation.ReflTransGen.tail h1 ⟨h, ho⟩
    have hnt : ¬ ∃ z ∈ K, z ∈ (⟨s(a, a'), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond).1 := by
      rintro ⟨z, hz, hz'⟩
      rcases Sym2.mem_iff.1 hz' with rfl | rfl
      · exact hout z ha.1 hz
      · exact hout z ha' hz
    refine ⟨ha', Relation.ReflTransGen.tail h2 ⟨h, ?_⟩⟩
    rw [closeAt_of_not hnt]
    exact ho
  exact fun y hy => (this hy).2

/-! ### Finsets of clusters -/

theorem coe_boxCl_of_subset {box : Finset Site} {ω : Bond → Bool} {r : Site}
    (h : cluster ω r ⊆ box) : (boxCl box ω r : Set Site) = cluster ω r := by
  ext y
  simp only [boxCl, Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h h', h'⟩⟩

theorem boxCl_fiber {box : Finset Site} (ω : Bond → Bool) (c : Site) :
    box.filter (fun r => boxCl box ω r = boxCl box ω c) = boxCl box ω c := by
  classical
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, h⟩
    exact (boxCl_eq_iff ω hr).1 h
  · intro h
    have hr : r ∈ box := by
      unfold boxCl at h
      exact (Finset.mem_filter.1 h).1
    exact ⟨hr, (boxCl_eq_iff ω hr).2 h⟩

open Classical in
/-- The uniform-root average of a vertex-pair observable is the sum over connected ordered
pairs of box vertices. -/
theorem sum_rootObs_pair (box : Finset Site) (η : boxBonds box → Bool)
    (X : (Bond → Bool) → Finset Site → Site → Site → ℂ) :
    ∑ r ∈ box, rootObs (fun ω F => ∑ b ∈ F, ∑ c ∈ F, X ω F b c) r (ext box η) =
      ∑ b ∈ box, ∑ c ∈ box, if c ∈ cluster (ext box η) b then
        X (ext box η) (boxCl box (ext box η) b) b c else 0 := by
  rw [sum_rootObs]
  set ω := ext box η
  have hin : ∀ b ∈ box, (∑ c ∈ box, if c ∈ cluster ω b then X ω (boxCl box ω b) b c else 0) =
      ∑ c ∈ boxCl box ω b, X ω (boxCl box ω b) b c := by
    intro b _
    rw [boxCl, Finset.sum_filter]
  rw [Finset.sum_congr rfl hin, boxClusters,
    ← Finset.sum_fiberwise_of_maps_to (g := boxCl box ω) (t := box.image (boxCl box ω))
      (fun r hr => Finset.mem_image_of_mem _ hr)]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hK
  rw [boxCl_fiber ω c]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrb : r ∈ box := by
    unfold boxCl at hr
    exact (Finset.mem_filter.1 hr).1
  rw [(boxCl_eq_iff ω hrb).2 hr]

/-! ### Product weights -/

/-- Independence for complex observables of complementary coordinates. -/
theorem sum_indepC {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (q : ι → ℝ) (F G : (ι → Bool) → ℂ)
    (hF : ∀ ω ω', (∀ e, p e → ω e = ω' e) → F ω = F ω')
    (hG : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → G ω = G ω') :
    ∑ ω, (weight q ω : ℂ) * (F ω * G ω) =
      (∑ ω, (weight q ω : ℂ) * F ω) * (∑ ω, (weight q ω : ℂ) * G ω) := by
  have hFr : ∀ ω ω', (∀ e, p e → ω e = ω' e) → (F ω).re = (F ω').re :=
    fun ω ω' h => by rw [hF ω ω' h]
  have hFi : ∀ ω ω', (∀ e, p e → ω e = ω' e) → (F ω).im = (F ω').im :=
    fun ω ω' h => by rw [hF ω ω' h]
  have hGr : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → (G ω).re = (G ω').re :=
    fun ω ω' h => by rw [hG ω ω' h]
  have hGi : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → (G ω).im = (G ω').im :=
    fun ω ω' h => by rw [hG ω ω' h]
  have h1 := Auxiliary553.sum_indep p q _ _ hFr hGr
  have h2 := Auxiliary553.sum_indep p q _ _ hFi hGi
  have h3 := Auxiliary553.sum_indep p q _ _ hFr hGi
  have h4 := Auxiliary553.sum_indep p q _ _ hFi hGr
  have hdec : ∀ Z : (ι → Bool) → ℂ, ∑ ω, (weight q ω : ℂ) * Z ω =
      ((∑ ω, weight q ω * (Z ω).re : ℝ) : ℂ) +
        ((∑ ω, weight q ω * (Z ω).im : ℝ) : ℂ) * Complex.I := by
    intro Z
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum]
  have hre : ∑ ω, weight q ω * (F ω * G ω).re =
      (∑ ω, weight q ω * (F ω).re) * (∑ ω, weight q ω * (G ω).re) -
        (∑ ω, weight q ω * (F ω).im) * (∑ ω, weight q ω * (G ω).im) := by
    rw [← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Complex.mul_re]
    ring
  have him : ∑ ω, weight q ω * (F ω * G ω).im =
      (∑ ω, weight q ω * (F ω).re) * (∑ ω, weight q ω * (G ω).im) +
        (∑ ω, weight q ω * (F ω).im) * (∑ ω, weight q ω * (G ω).re) := by
    rw [← h3, ← h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Complex.mul_im]
    ring
  rw [hdec, hdec F, hdec G, hre, him]
  push_cast
  linear_combination (-((∑ ω, (weight q ω : ℂ) * ((F ω).im : ℂ)) *
    (∑ ω, (weight q ω : ℂ) * ((G ω).im : ℂ)))) * Complex.I_sq

/-- The bond rate takes the two values `0` and `j = D_L⁻¹`. -/
theorem bondRate_cases (L : ℕ) (e : Bond) : bondRate L e = 0 ∨ bondRate L e = entryJ L := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    show interaction L (b - a) = 0 ∨ interaction L (b - a) = entryJ L
    unfold interaction
    split_ifs
    · right
      rfl
    · left
      rfl

/-- The switching relation `(1 - p_e) J_e = a_β p_e`. -/
theorem switch_rate (L : ℕ) {β : ℝ≥0} (hβ : 0 < β) (e : Bond) :
    Real.exp (-(β : ℝ) * bondRate L e) * bondRate L e =
      switchingFactor L β * (1 - Real.exp (-(β : ℝ) * bondRate L e)) := by
  unfold switchingFactor
  rcases bondRate_cases L e with h | h
  · rw [h]
    simp
  · rw [h]
    by_cases hj : entryJ L = 0
    · rw [hj]
      simp
    · have hx : (β : ℝ) * entryJ L ≠ 0 := mul_ne_zero (by exact_mod_cast hβ.ne') hj
      have hd : Real.exp ((β : ℝ) * entryJ L) - 1 ≠ 0 := by
        intro h0
        apply hx
        have := Real.exp_eq_one_iff ((β : ℝ) * entryJ L)
        exact this.1 (by linarith)
      rw [neg_mul, Real.exp_neg]
      field_simp

/-- Switching one coordinate: `∑_η P(η) J_e 1[η_e = 0] Z(η^e) = a_β ∑_η P(η) 1[η_e = 1] Z(η)`. -/
theorem switch_sum (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β) (e : boxBonds box)
    (Z : (boxBonds box → Bool) → ℂ) :
    ∑ η, (weight (prof L box β) η : ℂ) *
        ((bondRate L e.1 : ℂ) * if η e = false then Z (force e true η) else 0) =
      (switchingFactor L β : ℂ) *
        ∑ η, (weight (prof L box β) η : ℂ) * if η e = true then Z η else 0 := by
  classical
  rw [← (flipEquiv e).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  change (weight (prof L box β) (flip e η) : ℂ) *
      ((bondRate L e.1 : ℂ) * if flip e η e = false then Z (force e true (flip e η)) else 0) = _
  rw [flip_apply_self, force_flip]
  cases hη : η e
  · simp
  · have hf : force e true η = η := by
      funext x
      by_cases hx : x = e
      · subst hx
        simp [force, Function.update, hη]
      · simp [force, Function.update, hx]
    have hw : weight (prof L box β) (flip e η) * bondRate L e.1 =
        switchingFactor L β * weight (prof L box β) η := by
      rw [weight_split _ e (flip e η), weight_split _ e η, deletedWeight_flip, flip_apply_self,
        hη]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, prof]
      have := switch_rate L hβ e.1
      rw [show (1 : ℝ) - (1 - Real.exp (-(β : ℝ) * bondRate L e.1)) =
        Real.exp (-(β : ℝ) * bondRate L e.1) by ring]
      linear_combination deletedWeight (prof L box β) e η * this
    simp only [Bool.not_true, ↓reduceIte, hf]
    have hw' : ((weight (prof L box β) (flip e η) : ℝ) : ℂ) * (bondRate L e.1 : ℂ) =
        (switchingFactor L β : ℂ) * (weight (prof L box β) η : ℂ) := by
      exact_mod_cast hw
    linear_combination Z η * hw'

open Classical in
/-- The pivotal distance counts the pivotal box bonds. -/
theorem pivotalDist_eq_sum (box : Finset Site) (η : boxBonds box → Bool) (b c : Site) :
    (pivotalDist (ext box η) b c : ℂ) =
      ∑ e : boxBonds box, if e.1 ∈ pivotalBonds (ext box η) b c then 1 else 0 := by
  classical
  have hset : pivotalBonds (ext box η) b c =
      (((boxBonds box).filter fun e => e ∈ pivotalBonds (ext box η) b c : Finset Bond) :
        Set Bond) := by
    ext e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨mem_boxBonds_of_ext h.1, h⟩, fun h => h.2⟩
  unfold pivotalDist
  rw [(congrArg Set.ncard hset).trans (Set.ncard_coe_finset _), Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_coe_sort (boxBonds box)]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-! ### Small helpers -/

theorem itT {α : Type*} {p : Prop} {_ : Decidable p} (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem itF {α : Type*} {p : Prop} {_ : Decidable p} (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

theorem ext_val (box : Finset Site) (η : boxBonds box → Bool) (e : boxBonds box) :
    ext box η e.1 = η e := by
  simp [ext, e.2]

theorem exists_mk (e : Bond) : ∃ u v : Site, e.1 = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

theorem boxCl_congr {box : Finset Site} {ω ω' : Bond → Bool} {b : Site}
    (h : cluster ω' b = cluster ω b) : boxCl box ω' b = boxCl box ω b := by
  unfold boxCl
  rw [h]

theorem boxCl_union {box : Finset Site} {ω ω' : Bond → Bool} {b a : Site}
    (h : cluster ω' b = cluster ω b ∪ cluster ω a) :
    boxCl box ω' b = boxCl box ω b ∪ boxCl box ω a := by
  classical
  ext y
  simp only [boxCl, Finset.mem_union, Finset.mem_filter, h, Set.mem_union]
  tauto

theorem interaction_nonneg' (L : ℕ) (x : Site) : 0 ≤ interaction L x := by
  unfold interaction
  split_ifs <;> positivity

/-- The merger rate of two finite sets is the finite sum of the bond rates. -/
theorem mergeRate_toReal (L : ℕ) (K C : Finset Site) :
    (mergeRate L (K : Set Site) (C : Set Site)).toReal =
      ∑ a ∈ K, ∑ a' ∈ C, interaction L (a' - a) := by
  unfold mergeRate
  rw [Finset.tsum_subtype' K (fun a => ∑' b : (C : Set Site),
    ENNReal.ofReal (interaction L ((b : Site) - a)))]
  rw [Finset.sum_congr rfl fun a _ =>
    Finset.tsum_subtype' C (fun b => ENNReal.ofReal (interaction L (b - a)))]
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun a' _ => ENNReal.toReal_ofReal (interaction_nonneg' L _)

end Auxiliary2576
end Z6
